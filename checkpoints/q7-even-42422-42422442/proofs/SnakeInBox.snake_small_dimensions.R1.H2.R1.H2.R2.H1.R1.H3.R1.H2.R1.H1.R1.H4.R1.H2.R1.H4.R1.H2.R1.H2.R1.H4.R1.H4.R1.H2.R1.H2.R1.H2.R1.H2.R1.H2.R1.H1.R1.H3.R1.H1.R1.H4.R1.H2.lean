import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s21739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135012667535679552) (lf 57349) (lf 57349)) (node (lf 7046766631) (lf 7084360467899201519662) (lf 7046766631) (lf 7046766631)) (node (lf 1098999269451923604) (lf 8559928836122088685576) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3522833)) (node (node (lf 79790579942186610048679940) (lf 98961147199504) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154485289) (lf 1130512367248523272) (lf 3154485289) (lf 3154485289)) (node (lf 1826911) (lf 1153055654958497812) (lf 1826911) (lf 1826911)) (lf 3391835)) (node (node (lf 29139004465157) (lf 9297915703657241051164) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056381) (lf 1071941933398343700) (lf 2056381) (lf 2056381)) (node (lf 16040911047) (lf 9002758795676143108132) (lf 16040911047) (lf 16040911047)) (lf 10939531280)) (node (node (lf 10478164998020038606868) (lf 9298023791147809767454) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11953940559313576148996) (lf 140754334040102) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16443662517) (lf 878297596391964716))) (node (node (node (lf 7158066364012550996100) (lf 783709901133381648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 1135002771931103278) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311441649815) (lf 8560036922513145774088) (lf 119311441649815) (lf 119311441649815)) (lf 3195173)) (node (node (lf 13624254603) (lf 702645109854011416) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 1130493675819008012) (lf 16308936883) (lf 16308936883)) (node (lf 843811) (lf 129753513033766) (lf 843811) (lf 843811)) (lf 3211625)) (node (node (lf 12147990677) (lf 7896017197248293535772) (lf 12147990677) (lf 12147990677)) (node (lf 8389140541) (lf 11141341222) (lf 8389140541) (lf 8389140541)) (node (lf 68726792478797) (lf 8560262136579375169606) (lf 68726792478797) (lf 68726792478797)) (lf 864774695835664408)) (node (node (lf 303139) (lf 783718698971414568) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 972885282054144068) (lf 57730333745221) (lf 57730333745221)) (lf 7986913385) (lf 1135001672419401772))) (node (node (node (lf 10000375941) (lf 774706000279355408) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 12885688384) (lf 15772000427) (lf 15772000427)) (node (lf 12691792317210438467608) (lf 82472767504396) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3424565)) (node (node (lf 85771370446980) (lf 783709902878392344) (lf 85771370446980) (lf 85771370446980)) (node (lf 9002857885867424759956) (lf 140747891376140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7047258149) (lf 127556503011396) (lf 7047258149) (lf 7047258149)) (lf 3449251)) (node (node (lf 7895918115861830975622) (lf 963856088607408156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091037) (lf 16846274670) (lf 16980091037) (lf 16980091037)) (lf 1648378493627318318) (lf 878297595318222876)) (node (node (lf 125905692598437) (lf 963862685677174824) (lf 125905692598437) (lf 125905692598437)) (node (lf 1958091) (lf 1062958374113345606) (lf 1958091) (lf 1958091)) (lf 1711436585663037500) (lf 107214463893556))) (node (node (node (lf 4765048839) (lf 810742494416699408) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763625100) (lf 1135024762163740748) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728715) (lf 118756785979406) (lf 1728715) (lf 1728715)) (lf 3211591)) (node (node (lf 11745353871) (lf 6198817663272125448220) (lf 11745353871) (lf 11745353871)) (node (lf 101716973658265) (lf 1130531059349127182) (lf 101716973658265) (lf 101716973658265)) (node (lf 1892455) (lf 129757942218856) (lf 1892455) (lf 1892455)) (lf 107212584452112)) (node (node (lf 119309428007063) (lf 783713201413275678) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115624304824) (lf 1071946881670430756) (lf 106115624304824) (lf 106115624304824)) (lf 2105577) (lf 10603749406)) (node (node (lf 10847144907794593103878) (lf 11543347244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16309182611) (lf 1130538761970434152) (lf 16309182611) (lf 16309182611)) (lf 3219847) (lf 14362894422)))) (node (node (node (node (lf 1204357) (lf 13087014984) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 11677564974) (lf 3825541157) (lf 3825541157)) (node (lf 48934106488855) (lf 107761266884616) (lf 48934106488855) (lf 48934106488855)) (lf 3211543)) (node (node (lf 79791760605869320014209028) (lf 622608) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3154452497) (lf 1062934733338279944) (lf 3154452497) (lf 3154452497)) (node (lf 778327) (lf 17181098006) (lf 778327) (lf 778327)) (lf 3375457)) (node (node (lf 99516071190675) (lf 774704902915325980) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056383) (lf 738675561106538518) (lf 2056383) (lf 2056383)) (node (lf 15503777959) (lf 1153049058962374692) (lf 15503777959) (lf 15503777959)) (lf 138546787147792)) (node (node (lf 990895282651873428) (lf 1134993975838081054) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736542807803314182) (lf 1130522266074546232) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16443547829) (lf 864785697394393132))) (node (node (node (lf 2483101701) (lf 711654505045000208) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 105565196386356) (lf 101716168319113) (lf 101716168319113)) (node (lf 8191327264458147414166) (lf 7969876220142187741192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162407)) (node (node (lf 15944059559947) (lf 86871619387416) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638464533) (lf 882790748511567884) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876163) (lf 17181229094) (lf 1876163) (lf 1876163)) (lf 3195245)) (node (node (lf 47830836387863) (lf 117658213859356) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 13153894427) (lf 4094009373) (lf 4094009373)) (node (lf 68726792233005) (lf 1153051261475323992) (lf 68726792233005) (lf 68726792233005)) (lf 83567984533528)) (node (node (lf 1351843) (lf 9297942731852075089960) (lf 1351843) (lf 1351843)) (node (lf 12101460469257547055112) (lf 1062957274601717828) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 7986815033) (lf 864786796906020910))) (node (node (node (lf 13221666949) (lf 86866250678288) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 16912449612) (lf 1417261) (lf 1417261)) (node (lf 761939) (lf 118756651761676) (lf 761939) (lf 761939)) (lf 3350935)) (node (node (lf 94568470126724) (lf 105563317338136) (lf 94568470126724) (lf 94568470126724)) (node (lf 1515577) (lf 10403037198) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 17181474884) (lf 7852564549) (lf 7852564549)) (lf 3391869)) (node (node (lf 31337759301653) (lf 6641584558137745408030) (lf 31337759301653) (lf 31337759301653)) (node (lf 532543) (lf 2097307) (lf 532543) (lf 532543)) (lf 16040911023) (lf 10469531676)) (node (node (lf 125906229502117) (lf 7084333445201925619756) (lf 125906229502117) (lf 125906229502117)) (node (lf 1826959) (lf 1130537660177088582) (lf 1826959) (lf 1826959)) (lf 141304224719085) (lf 98966986031156))) (node (node (node (lf 13355786375) (lf 94563100622864) (lf 13355786375) (lf 13355786375)) (node (lf 3154436111) (lf 1130481580922486792) (lf 3154436111) (lf 3154436111)) (node (lf 1663131) (lf 17181032462) (lf 1663131) (lf 1663131)) (lf 3457353)) (node (node (lf 1140973577) (lf 7084261378811794538524) (lf 1140973577) (lf 1140973577)) (node (lf 101716906541208) (lf 1130538755930636302) (lf 101716906541208) (lf 101716906541208)) (node (lf 7047274535) (lf 17181769832) (lf 7047274535) (lf 7047274535)) (lf 107213926793232)) (node (node (lf 119309428007049) (lf 810734799177547806) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441906360) (lf 1130511269750145062) (lf 140750441906360) (lf 140750441906360)) (lf 7852679251) (lf 1134996726899245086)) (node (node (lf 783718705347707014) (lf 864785691287486508) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14832836805) (lf 1130537662727225452) (lf 14832836805) (lf 14832836805)) (lf 3514795) (lf 16912769148)))) (node (node (node (node (lf 1204359) (lf 10939531340) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 864786790799114286) (lf 57728185999397) (lf 57728185999397)) (node (lf 103366625961301253300994070) (lf 135249057988616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3391773)) (node (node (lf 83572078723204) (lf 105557948629008) (lf 83572078723204) (lf 83572078723204)) (node (lf 4362444817) (lf 1130537656016338952) (lf 4362444817) (lf 4362444817)) (node (lf 14967038111) (lf 127554355527716) (lf 14967038111) (lf 14967038111)) (lf 3490145)) (node (node (lf 86321931657349) (lf 95667980976156) (lf 86321931657349) (lf 86321931657349)) (node (lf 1400987) (lf 1130512368188047382) (lf 1400987) (lf 1400987)) (node (lf 13282128667113555558440) (lf 1153040263003439142) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878288798956634136)) (node (node (lf 10551960965571011592206) (lf 7084324435803647606824) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14430036103) (lf 1071957876786708536) (lf 14430036103) (lf 14430036103)) (lf 974951) (lf 94563100622883))) (node (node (node (lf 4630618117) (lf 810733698323546128) (lf 4630618117) (lf 4630618117)) (node (lf 828755251310133384) (lf 7896071253637961613364) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9076798001593970114710) (lf 8560181037701221892104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309863)) (node (node (lf 42334217707533) (lf 9297870665461944008728) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337364) (lf 972862741059141644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1892515) (lf 127555697705016) (lf 1892515) (lf 1892515)) (lf 3211631)) (node (node (lf 87421443301523) (lf 864776895462899740) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953559213) (lf 16845946950) (lf 12953559213) (lf 12953559213)) (lf 15906726061) (lf 107212585041944)) (node (node (lf 1351717) (lf 11275075624) (lf 1351717) (lf 1351717)) (node (lf 1663115) (lf 1130537660042870852) (lf 1663115) (lf 1663115)) (lf 7852466233) (lf 1135002774548742190))) (node (node (node (lf 1543577607) (lf 783718697226534928) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 105558217130048) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810643) (lf 135249326424076) (lf 1810643) (lf 1810643)) (lf 3522881)) (node (node (lf 25840603750407) (lf 138548666662936) (lf 25840603750407) (lf 25840603750407)) (node (lf 3825639449) (lf 1130494775464869902) (lf 3825639449) (lf 3825639449)) (node (lf 15638241477) (lf 135253218738246) (lf 15638241477) (lf 15638241477)) (lf 3506557)) (node (node (lf 48929945329673) (lf 6641602572536254922782) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575599) (lf 882795697320525860) (lf 12953575599) (lf 12953575599)) (lf 16040960233) (lf 878307490923020316)) (node (node (lf 8412526037914533249156) (lf 783720899605282860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040648847) (lf 1130531064315183192) (lf 16040648847) (lf 16040648847)) (lf 9335178535360133824700) (lf 12885426211))) (node (node (node (lf 11208417415) (lf 11677319184) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 738675560167014408) (lf 96218744414351) (lf 96218744414351)) (node (lf 8389402717) (lf 101165002326036) (lf 8389402717) (lf 8389402717)) (lf 3162451)) (node (node (lf 5570207763) (lf 9297870667660967264284) (lf 5570207763) (lf 5570207763)) (node (lf 516147) (lf 1130494775867523092) (lf 516147) (lf 516147)) (node (lf 7986798663) (lf 135255903092846) (lf 7986798663) (lf 7986798663)) (lf 1335312)) (node (node (lf 972878684850651272) (lf 10603790366) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 614467) (lf 1044926383417786406) (lf 614467) (lf 614467)) (lf 16577880275) (lf 810740302842593320)) (node (node (lf 1035923583015338118) (lf 9298023798844391161900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564237461) (lf 1130538762775740532) (lf 14564237461) (lf 14564237461)) (lf 3227913) (lf 105558217089088)))) (node (node (node (node (lf 1335435) (lf 138551552344140) (lf 1335435) (lf 1335435)) (node (lf 7046766601) (lf 95662612480046) (lf 7046766601) (lf 7046766601)) (node (lf 122610110881991) (lf 9002749773083725561864) (lf 122610110881991) (lf 122610110881991)) (lf 3408159)) (node (node (lf 92369178402948) (lf 5100863504) (lf 92369178402948) (lf 92369178402948)) (node (lf 1369129474180055056) (lf 698139315498287116) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1585320401457348696) (lf 17181212708) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195235)) (node (node (lf 10268876933) (lf 7895990175650529263644) (lf 10268876933) (lf 10268876933)) (node (lf 1548349) (lf 1130537656955863062) (lf 1548349) (lf 1548349)) (node (lf 7449976939) (lf 1153030369411907652) (lf 7449976939) (lf 7449976939)) (lf 810737553325326360)) (node (node (lf 999886538786652302) (lf 9297933724652820332584) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 40136939708425) (lf 140754334187576) (lf 40136939708425) (lf 40136939708425)) (lf 16577872086) (lf 94568939520044))) (node (node (node (lf 9463472261) (lf 85767007469584) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962452104) (lf 963869282746941492) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510288969) (lf 1153049057083326472) (lf 6510288969) (lf 6510288969)) (lf 3244337)) (node (node (lf 81000834017446539126980612) (lf 94568200896536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025317) (lf 1130533258238197772) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929278100447367282850) (lf 135252279214136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342703)) (node (node (lf 118207768879239) (lf 1134992876326420508) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685058205) (lf 16846225512) (lf 12685058205) (lf 12685058205)) (lf 1135037413930598572) (lf 756694358065217564)) (node (node (lf 88255274378863047984037892) (lf 963862685005971496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249052438445024641036) (lf 140754334285892) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 2056435) (lf 864790095440904244))) (node (node (node (lf 2617368583) (lf 92364077334544) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763674276) (lf 1135012667535753280) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1827027) (lf 90169483231246) (lf 1827027) (lf 1827027)) (lf 3227973)) (node (node (lf 11745222795) (lf 963853888912982040) (lf 11745222795) (lf 11745222795)) (node (lf 3825541145) (lf 891797947900542990) (lf 3825541145) (lf 3825541145)) (node (lf 15906676901) (lf 130856380121176) (lf 15906676901) (lf 15906676901)) (lf 3408255)) (node (node (lf 84122774184073) (lf 7895981169550786134046) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575929) (lf 1130522264732368932) (lf 4362575929) (lf 4362575929)) (lf 2105583) (lf 774706001822973982)) (node (node (lf 10846892702916925472774) (lf 810742496027377708) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1990867) (lf 1062977065811017832) (lf 1990867) (lf 1990867)) (lf 17249042624) (lf 1597512))) (node (node (node (lf 22541666164743) (lf 95663954444304) (lf 22541666164743) (lf 22541666164743)) (node (lf 1071952929991475342) (lf 1130504670667014152) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8389369885) (lf 129752305074196) (lf 8389369885) (lf 8389369885)) (lf 3490135)) (node (node (lf 7748434236364146507923) (lf 7084306414808068325404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 891797948303196180) (lf 1564861) (lf 1564861)) (node (lf 16577798375) (lf 17181884534) (lf 16577798375) (lf 16577798375)) (lf 107215269134352)) (node (node (lf 1302683) (lf 138549069316126) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 1071947981182058534) (lf 1663171) (lf 1663171)) (lf 2007157) (lf 92369916100648)) (node (node (lf 22542605918217) (lf 1135001672419475500) (lf 22542605918217) (lf 22542605918217)) (node (lf 1098999269854691524) (lf 7969624018563054534664) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3244301) (lf 105564055797824))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135014321366990912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 810743595539005486) (lf 31338833174537) (lf 31338833174537)) (node (lf 1098999269854576788) (lf 90169080578056) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3178773)) (node (node (lf 79791760605864921497911300) (lf 1135006070465789968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362461229) (lf 1130522262853320712) (lf 4362461229) (lf 4362461229)) (node (lf 6510338135) (lf 108861718052886) (lf 6510338135) (lf 6510338135)) (lf 3440987)) (node (node (lf 83417800140907063963435012) (lf 6420241642551826022428) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564851) (lf 1130537656821645332) (lf 1564851) (lf 1564851)) (node (lf 16040911015) (lf 1153012775078117412) (lf 16040911015) (lf 16040911015)) (lf 6442999824)) (node (node (lf 10478164998020038606860) (lf 86866519457822) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11953940561512599404548) (lf 882806692436803640) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16980549861) (lf 810742501865848876))) (node (node (node (lf 1089541) (lf 10200743952) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 963865984212058158) (lf 101716168335497) (lf 101716168335497)) (node (lf 135804250415255) (lf 9002758780282980319240) (lf 135804250415255) (lf 135804250415255)) (lf 3227941)) (node (node (lf 11476787339) (lf 7895909108658213191704) (lf 11476787339) (lf 11476787339)) (node (lf 1089970077883973778) (lf 747682759690207244) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 106994141370981130044981282) (lf 130853024677926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309929)) (node (node (lf 12147925125) (lf 9297969746852769595420) (lf 12147925125) (lf 12147925125)) (node (lf 4094074925) (lf 16845684774) (lf 4094074925) (lf 4094074925)) (node (lf 68726792478765) (lf 1153040265150922822) (lf 68726792478765) (lf 68726792478765)) (lf 878307490654584856)) (node (node (lf 319523) (lf 783718699239850024) (lf 319523) (lf 319523)) (node (lf 48933166948361) (lf 1130522266879852612) (lf 48933166948361) (lf 48933166948361)) (lf 7986913369) (lf 1135014320024813612))) (node (node (node (lf 11074117765) (lf 810734797835190288) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 138551351017536) (lf 11745452171) (lf 11745452171)) (node (lf 14564384921) (lf 90169349013516) (lf 14564384921) (lf 14564384921)) (lf 3277113)) (node (node (lf 94567463469188) (lf 7895990173451506008088) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002839869819446395028) (lf 698139315632504846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852630117) (lf 129755526299716) (lf 7852630117) (lf 7852630117)) (lf 3187075)) (node (node (lf 963853893275631750) (lf 9298122869240100470812) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564735) (lf 16846323828) (lf 1564735) (lf 1564735)) (lf 1958123) (lf 810733698323603484)) (node (node (lf 99517145063557) (lf 9298122875837170237480) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663119) (lf 1130533262130511942) (lf 1663119) (lf 1663119)) (lf 1711436585662906428) (lf 98966985867316))) (node (node (node (lf 9597689991) (lf 11543085072) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 1135024762163822678) (lf 1433647) (lf 1433647)) (node (lf 2056403) (lf 130851414065166) (lf 2056403) (lf 2056403)) (lf 3227975)) (node (node (lf 783713206178758790) (lf 6346391615862070296604) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106115288604825) (lf 1062934733740933134) (lf 106115288604825) (lf 106115288604825)) (node (lf 7449944167) (lf 130857453863016) (lf 7449944167) (lf 7449944167)) (lf 92369915805712)) (node (node (lf 101715094446217) (lf 7895990176750040891422) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 1107975678689460260) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 140753462198504) (lf 864780749256523806)) (node (node (lf 96218610196615) (lf 117659287601196) (lf 96218610196615) (lf 96218610196615)) (node (lf 16443449555) (lf 140754334580840) (lf 16443449555) (lf 16443449555)) (lf 3260675) (lf 786467)))) (node (node (node (node (lf 1335429) (lf 138549404860488) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 117659421818926) (lf 2751766537) (lf 2751766537)) (node (lf 65426915254295) (lf 108860778528776) (lf 65426915254295) (lf 65426915254295)) (lf 3277079)) (node (node (lf 92919001325703) (lf 14362001424) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362461201) (lf 1130533257969762312) (lf 4362461201) (lf 4362461201)) (node (lf 6376054815) (lf 91270471270436) (lf 6376054815) (lf 6376054815)) (lf 3408225)) (node (node (lf 10268876947) (lf 7895981168451274506268) (lf 10268876947) (lf 10268876947)) (node (lf 1466539) (lf 1130504671606538262) (lf 1466539) (lf 1466539)) (node (lf 9076870068535266164902) (lf 1153055656032239652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 138551552344080)) (node (node (lf 990895282651873420) (lf 963857188119035934) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217821732469624815622) (lf 1044936279022436408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1135041812513980596) (lf 864785690951942188))) (node (node (node (lf 4630585349) (lf 756690501989793808) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 12080382004) (lf 128105521160357) (lf 128105521160357)) (node (lf 9076798002144061571222) (lf 8560172030501967134728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211559)) (node (node (lf 42333143932939) (lf 711652308840333336) (lf 42333143932939) (lf 42333143932939)) (node (lf 64325255864357) (lf 1130511268005314572) (lf 64325255864357) (lf 64325255864357)) (node (lf 1876131) (lf 107764488110136) (lf 1876131) (lf 1876131)) (lf 3244397)) (node (node (lf 47830836371475) (lf 10469769244) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107757) (lf 13154607172) (lf 8389107757) (lf 8389107757)) (node (lf 13429788191944845590572) (lf 1153052360986968152) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 963853888912908312)) (node (node (lf 1368227) (lf 810740297004122152) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 1130533261996294212) (lf 1663051) (lf 1663051)) (lf 7986683961) (lf 107214061240366))) (node (node (node (lf 13221798021) (lf 86866519113744) (lf 13221798021) (lf 13221798021)) (node (lf 3020201997) (lf 14362083414) (lf 3020201997) (lf 3020201997)) (node (lf 778315) (lf 127552744914956) (lf 778315) (lf 778315)) (lf 3375425)) (node (node (lf 1171471) (lf 10201169944) (lf 1171471) (lf 1171471)) (node (lf 35737953542169) (lf 16845488142) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852564517) (lf 118760544075846) (lf 7852564517) (lf 7852564517)) (lf 3416479)) (node (node (lf 48929945346069) (lf 92369580261406) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228243487) (lf 2097403) (lf 4228243487) (lf 4228243487)) (lf 1958063) (lf 13087506460)) (node (node (lf 6641602578041397330052) (lf 783720897994670124) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1958031) (lf 1130538759688732742) (lf 1958031) (lf 1958031)) (lf 9445872513900345131196) (lf 107214464090164))) (node (node (node (lf 10134610055) (lf 963864884028997648) (lf 10134610055) (lf 10134610055)) (node (lf 7449468967) (lf 1130484879457419272) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956932425629850) (lf 8560036925811680657422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162443)) (node (node (lf 1140957193) (lf 711654507863588892) (lf 1140957193) (lf 1140957193)) (node (lf 105565532782744) (lf 1130485979774369812) (lf 105565532782744) (lf 105565532782744)) (node (lf 7986864231) (lf 134156257230956) (lf 7986864231) (lf 7986864231)) (lf 95668450738192)) (node (node (lf 828746454143238280) (lf 810734799445983262) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1597507) (lf 891803996086911014) (lf 1597507) (lf 1597507)) (lf 16577896691) (lf 1134993975838007326)) (node (node (lf 1035923583082487970) (lf 864785691555921964) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 16443482329) (lf 1130537662861443182) (lf 16443482329) (lf 16443482329)) (lf 3547567) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 6443073603) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 864786791067549742) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215151126) (lf 17180983304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490077)) (node (node (lf 92368171745412) (lf 105558217064464) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362412049) (lf 1130538755527983112) (lf 4362412049) (lf 4362412049)) (node (lf 1826975) (lf 129753378816036) (lf 1826975) (lf 1826975)) (lf 3514795)) (node (node (lf 99516339658901) (lf 7084333436405832597532) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056363) (lf 1044920335768289302) (lf 2056363) (lf 2056363)) (node (lf 15638257833) (lf 1153049059096592422) (lf 15638257833) (lf 15638257833)) (lf 878294296514854936)) (node (node (lf 10551960982613777399830) (lf 774711499716657192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1035945575395639430) (lf 1130534360702631992) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 974935) (lf 94568939356204))) (node (node (node (lf 2483200005) (lf 10469212176) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468516) (lf 1135006070465953844) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1777753) (lf 1153030365385375752) (lf 1777753) (lf 1777753)) (lf 3326247)) (node (node (lf 24740957888517) (lf 756688305114120216) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716973740197) (lf 1044920335097200652) (lf 101716973740197) (lf 101716973740197)) (node (lf 1925283) (lf 129754720993336) (lf 1925283) (lf 1925283)) (lf 3244399)) (node (node (lf 118207768879251) (lf 7896071240443822080028) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559197) (lf 14496235547) (lf 12953559197) (lf 12953559197)) (lf 16980484325) (lf 1134996726496591896)) (node (node (lf 29140078370853) (lf 7896071247040891846696) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551710733) (lf 1107993270875504708) (lf 59928551710733) (lf 59928551710733)) (lf 7047159865) (lf 1135014320159031342))) (node (node (node (lf 2617319431) (lf 11274616848) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 963875879145504832) (lf 95119232770189) (lf 95119232770189)) (node (lf 1810635) (lf 17181016076) (lf 1810635) (lf 1810635)) (lf 3547567)) (node (node (lf 9961448974183116652550) (lf 7896071238244798824472) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737953443865) (lf 1130504671069667342) (lf 35737953443865) (lf 35737953443865)) (node (lf 15638241445) (lf 17181491270) (lf 15638241445) (lf 15638241445)) (lf 3539325)) (node (node (lf 48932092846089) (lf 94568603549726) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575583) (lf 1130511269615927332) (lf 12953575583) (lf 12953575583)) (lf 17248936173) (lf 85767007789084)) (node (node (lf 8412526040113556504708) (lf 9297942734051098345516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1071978770662473870) (lf 1130533263338471512) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 210014640521278) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 864786790262095888) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 1130493675550572552) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510321693) (lf 107762072190996) (lf 6510321693) (lf 6510321693)) (lf 3277139)) (node (node (lf 3422740499) (lf 6346436651858344083484) (lf 3422740499) (lf 3422740499)) (node (lf 516123) (lf 1130504671472320532) (lf 516123) (lf 516123)) (node (lf 7986798631) (lf 17181818990) (lf 7986798631) (lf 7986798631)) (lf 1597456)) (node (node (lf 237595) (lf 10603823134) (lf 237595) (lf 237595)) (node (lf 680003) (lf 1130531060959739942) (lf 680003) (lf 680003)) (lf 16577880243) (lf 11275624488)) (node (node (lf 1384489) (lf 94563100852268) (lf 1384489) (lf 1384489)) (node (lf 16443449493) (lf 140754334679156) (lf 16443449493) (lf 16443449493)) (lf 3293449) (lf 107215269232704)))) (node (node (node (node (lf 1597579) (lf 1135024762163740739) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 963865983540854830) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804653084887) (lf 1153011673687425032) (lf 135804653084887) (lf 135804653084887)) (lf 3490079)) (node (node (lf 1138699) (lf 138546787188752) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 10403020812) (lf 1466419) (lf 1466419)) (node (lf 193520556818524) (lf 101166210285606) (lf 193520556818524) (lf 193520556818524)) (lf 3260771)) (node (node (lf 12147957909) (lf 783712103512260636) (lf 12147957909) (lf 12147957909)) (node (lf 4362575925) (lf 11006148635) (lf 4362575925) (lf 4362575925)) (node (lf 16040960235) (lf 8560262135479863541828) (lf 16040960235) (lf 16040960235)) (lf 878300893584719896)) (node (node (lf 999903581552459926) (lf 6641611585233067819048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57730333745223) (lf 891820488761327684) (lf 57730333745223) (lf 57730333745223)) (lf 135805928259798) (lf 94564442988588))) (node (node (node (lf 10000343173) (lf 85768349646864) (lf 10000343173) (lf 10000343173)) (node (lf 3154485291) (lf 9298122882434240004148) (lf 3154485291) (lf 3154485291)) (node (lf 53332287234073) (lf 78074720927756) (lf 53332287234073) (lf 53332287234073)) (lf 3309873)) (node (node (lf 95118293049483) (lf 774702703892070424) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 1071941932861472780) (lf 134702322458773) (lf 134702322458773)) (node (lf 7315726437) (lf 17181376568) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 118208171532435) (lf 963856087936237596) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 15838961772) (lf 16980091061) (lf 16980091061)) (lf 1957999) (lf 774708756574732316)) (node (node (lf 88255274414891845003001860) (lf 1134999473396187176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124504285601153036) (lf 1130522267014070342) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2056427) (lf 864790088998453300))) (node (node (node (lf 4764852231) (lf 92365419511824) (lf 4764852231) (lf 4764852231)) (node (lf 1062944631225090188) (lf 963875879816708160) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1827019) (lf 91268994875406) (lf 1827019) (lf 1827019)) (lf 3260741)) (node (node (lf 96217938911367) (lf 1134990677303197720) (lf 96217938911367) (lf 96217938911367)) (node (lf 11511056563710483300376) (lf 1130512367651176462) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 16443547845) (lf 134154915053656) (lf 16443547845) (lf 16443547845)) (lf 3506559)) (node (node (lf 101715094462613) (lf 774706003769131038) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187619047702584) (lf 1044925283906158628) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 17248919785) (lf 810737553727979550)) (node (node (lf 10847144907794660253730) (lf 7896017206044386557996) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1728659) (lf 1130533264412213352) (lf 1728659) (lf 1728659)) (lf 3162371) (lf 622627))) (node (node (node (lf 22541666230281) (lf 1135002771930857488) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260750) (lf 882790748243132424) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2072797) (lf 134150351650836) (lf 2072797) (lf 2072797)) (lf 3539287)) (node (node (lf 1220629) (lf 756690504137375772) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 1130512368053829652) (lf 1548467) (lf 1548467)) (node (lf 15638257863) (lf 6789149506826970382372) (lf 15638257863) (lf 15638257863)) (lf 13086818320)) (node (node (lf 1269907) (lf 864777994706092062) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 1130534359494672422) (lf 1728707) (lf 1728707)) (lf 8389566517) (lf 1134999476013858856)) (node (node (lf 57727112241189) (lf 963864884700430380) (lf 57727112241189) (lf 57727112241189)) (node (lf 990910679371776148) (lf 78074452492296) (lf 990910679371776148) (lf 990910679371776148)) (lf 3211535) (lf 105559559266368))))) (node (node (node (node (node (lf 1106053) (lf 13086851144) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 7896017207143898185774) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761367) (lf 91268592222216) (lf 1761367) (lf 1761367)) (lf 3277077)) (node (node (lf 79791760605869319544422404) (lf 12885426192) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3154485265) (lf 1044920334828765192) (lf 3154485265) (lf 3154485265)) (node (lf 794719) (lf 127553416003606) (lf 794719) (lf 794719)) (lf 3539291)) (node (node (lf 10182836929063844724740) (lf 94568469331996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564843) (lf 1130538756333289492) (lf 1564843) (lf 1564843)) (node (lf 16577781959) (lf 8560118002699601379364) (lf 16577781959) (lf 16577781959)) (lf 13087014928)) (node (node (lf 846763051944411276) (lf 1134993975838048286) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125357547602052) (lf 1130511270958104632) (lf 125357547602052) (lf 125357547602052)) (lf 139104664461493) (lf 810742495423397932))) (node (node (node (lf 872488965) (lf 83567715745808) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 9298122879135705120814) (lf 128105521160359) (lf 128105521160359)) (node (lf 135804116066455) (lf 1153012773199069192) (lf 135804116066455) (lf 135804116066455)) (lf 3260709)) (node (node (lf 7453250302387237781643) (lf 6346391613663047041048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 828747552983023628) (lf 1482805) (lf 1482805)) (node (lf 1892581) (lf 134151559610406) (lf 1892581) (lf 1892581)) (lf 3342697)) (node (node (lf 6641530511650192507012) (lf 105563585773596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074909) (lf 12349300792) (lf 4094074909) (lf 4094074909)) (node (lf 68726792429645) (lf 1153049061244076102) (lf 68726792429645) (lf 68726792429645)) (lf 83567716098072)) (node (node (lf 352291) (lf 7895990182247599030312) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 1044942876092203076) (lf 57729259970569) (lf 57729259970569)) (lf 7986913337) (lf 810743601377476654))) (node (node (node (lf 13221601413) (lf 10603446288) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 786504) (lf 15772016811) (lf 15772016811)) (node (lf 14564376728) (lf 91268860657676) (lf 14564376728) (lf 14564376728)) (lf 3359035)) (node (node (lf 94568470126730) (lf 9297942723055982067736) (lf 94568470126730) (lf 94568470126730)) (node (lf 9002857884217955877012) (lf 698140415144149006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7315693637) (lf 134153572876356) (lf 7315693637) (lf 7315693637)) (lf 3219847)) (node (node (lf 1253401) (lf 6346436652957855711262) (lf 1253401) (lf 1253401)) (node (lf 4362592303) (lf 16846340214) (lf 4362592303) (lf 4362592303)) (lf 16040943791) (lf 810737553593761820)) (node (node (lf 125906229469349) (lf 6641611587432091074604) (lf 125906229469349) (lf 125906229469349)) (node (lf 1958087) (lf 1071965573368102982) (lf 1958087) (lf 1958087)) (lf 1711436585126035516) (lf 98961147322420))) (node (node (node (lf 10134560903) (lf 864785690750451728) (lf 10134560903) (lf 10134560903)) (node (lf 3154468903) (lf 698134917183275016) (lf 3154468903) (lf 3154468903)) (node (lf 1728667) (lf 134149948997646) (lf 1728667) (lf 1728667)) (lf 3293511)) (node (node (lf 9346855575561) (lf 6641539521041959993372) (lf 9346855575561) (lf 9346855575561)) (node (lf 105565532881064) (lf 1071941932995690510) (lf 105565532881064) (lf 105565532881064)) (node (lf 7986815079) (lf 134155988795496) (lf 7986815079) (lf 7986815079)) (lf 107213658325008)) (node (node (lf 119307280490633) (lf 783713203023888414) (lf 119307280490633) (lf 119307280490633)) (node (lf 140750441922748) (lf 1130504672680280102) (lf 140750441922748) (lf 140750441922748)) (lf 1990771) (lf 878307491057238046)) (node (node (lf 127005338443943) (lf 11543511084) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564352149) (lf 1071986464089030764) (lf 14564352149) (lf 14564352149)) (lf 3416479) (lf 786499)))) (node (node (node (node (lf 1597573) (lf 117653516156995) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 11677728814) (lf 7046766629) (lf 7046766629)) (node (lf 65426780905495) (lf 118756383326216) (lf 65426780905495) (lf 65426780905495)) (lf 3424537)) (node (node (lf 92919001325701) (lf 786448) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362444841) (lf 1071941932593037320) (lf 4362444841) (lf 4362444841)) (node (lf 778271) (lf 101166076067876) (lf 778271) (lf 778271)) (lf 3440993)) (node (node (lf 99516339626131) (lf 9297933718055750565916) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466523) (lf 882790749182656534) (lf 1466523) (lf 1466523)) (node (lf 1908841) (lf 8560118003799113007142) (lf 1908841) (lf 1908841)) (lf 878287699444989976)) (node (node (lf 8117414155484147122316) (lf 6420241649148895789096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736550504384708614) (lf 1130531062167699512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2023543) (lf 878307491996762156))) (node (node (node (lf 1409392645) (lf 774704900767711248) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 138550545711156) (lf 128104447385737) (lf 128104447385737)) (node (lf 9076770979996205891734) (lf 1153029265873731592) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227943)) (node (node (lf 24740957921293) (lf 711652309108768792) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864341) (lf 891797947766325260) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990887) (lf 108863999754296) (lf 1990887) (lf 1990887)) (lf 3309933)) (node (node (lf 84023517438318590189256710) (lf 138548935098396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8389107741) (lf 16845930564) (lf 8389107741) (lf 8389107741)) (lf 13429720636300764741676) (lf 963877532842246168)) (node (node (lf 1400995) (lf 11274911784) (lf 1400995) (lf 1400995)) (node (lf 12175328511995280900106) (lf 1071964473856475204) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 7852597337) (lf 95668450983982))) (node (node (node (lf 1105927) (lf 1134993975837704208) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 138552827412566) (lf 7315234853) (lf 7315234853)) (node (lf 12765570287955020955674) (lf 129751768203276) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3408193)) (node (node (lf 25840603766799) (lf 117657945423896) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362543157) (lf 738675560569667598) (lf 4362543157) (lf 4362543157)) (node (lf 6778560549) (lf 127556637229126) (lf 6778560549) (lf 6778560549)) (lf 3441021)) (node (node (lf 31337759301641) (lf 7084306415907579953182) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 747687708499165220) (lf 516143) (lf 516143)) (lf 16040943791) (lf 864776894657355804)) (node (node (lf 8412526040113757855906) (lf 783720898263105580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13624729743) (lf 140754334302278) (lf 13624729743) (lf 13624729743)) (lf 9445872513900345000124) (lf 1135006073083625524))) (node (node (node (lf 11208351879) (lf 1135001672419213328) (lf 11208351879) (lf 11208351879)) (node (lf 7449468943) (lf 10402988040) (lf 7449468943) (lf 7449468943)) (node (lf 1810525) (lf 1153012773601722382) (lf 1810525) (lf 1810525)) (lf 3391821)) (node (node (lf 1224988445433233416) (lf 711654508132024348) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516157) (lf 9932333076) (lf 516157) (lf 516157)) (node (lf 7449927751) (lf 135255768875116) (lf 7449927751) (lf 7449927751)) (lf 98966985670672)) (node (node (lf 972861642219094152) (lf 9297969747952281223198) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 565315) (lf 1130512369261789222) (lf 565315) (lf 565315)) (lf 16443662547) (lf 774711505823563816)) (node (node (lf 8486285992611741450374) (lf 7896071249239915102252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832836757) (lf 1130538762373087342) (lf 14832836757) (lf 14832836757)) (lf 3178761) (lf 105557948653632)))) (node (node (node (node (lf 1597575) (lf 13087014988) (lf 1597575) (lf 1597575)) (node (lf 3825541129) (lf 7896071250339426730030) (lf 3825541129) (lf 3825541129)) (node (lf 119311441748167) (lf 6125057697579801018376) (lf 119311441748167) (lf 119311441748167)) (lf 3522845)) (node (node (lf 756688309476966532) (lf 105559559241744) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369129474180087848) (lf 140754333794312) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1585320401457348696) (lf 134151425392676) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3539297)) (node (node (lf 10537345173) (lf 783712101901647900) (lf 10537345173) (lf 10537345173)) (node (lf 2056347) (lf 1130531059885998102) (lf 2056347) (lf 2056347)) (node (lf 15638241449) (lf 7969885260326791331908) (lf 15638241449) (lf 15638241449)) (lf 774708756306296856)) (node (node (lf 10551960982613777399822) (lf 774711499985092648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933166964805) (lf 1130537659237564472) (lf 48933166964805) (lf 48933166964805)) (lf 135805928259798) (lf 107213927055404))) (node (node (node (lf 4630683653) (lf 864776894657298448) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 963869282075770932) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510288983) (lf 8560262102494514708488) (lf 6510288983) (lf 6510288983)) (lf 3178801)) (node (node (lf 42334217805837) (lf 756688305382555672) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 1130531059214909452) (lf 103916265447589) (lf 103916265447589)) (node (lf 1990851) (lf 130854232637496) (lf 1990851) (lf 1990851)) (lf 3285391)) (node (node (lf 87421443301511) (lf 9298023790048298139676) (lf 87421443301511) (lf 87421443301511)) (node (lf 16980123837) (lf 16846094424) (lf 16980123837) (lf 16980123837)) (lf 15906676909) (lf 1134990677303123992)) (node (node (lf 88253503491431971867082756) (lf 864783493874843688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 59928551661581) (lf 1130538759554515012) (lf 59928551661581) (lf 59928551661581)) (lf 1693417238545760312) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 864783491727163408) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 963875879145537600) (lf 130303739076749) (lf 130303739076749)) (node (lf 2056413) (lf 9002749775282748817420) (lf 2056413) (lf 2056413)) (lf 3178821)) (node (node (lf 96217938911371) (lf 83567984574488) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362543145) (lf 882790748645785614) (lf 4362543145) (lf 4362543145)) (node (lf 16443613413) (lf 127557845188696) (lf 16443613413) (lf 16443613413)) (lf 3359103)) (node (node (lf 10330573028832560988168) (lf 7084324430306089467934) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819226783) (lf 891802896575283236) (lf 12819226783) (lf 12819226783)) (lf 1958125) (lf 963856087935901724)) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 12470512451469747699730) (lf 1130537661385048152) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 210014103650366) (lf 12885450816))) (node (node (node (lf 13356032135) (lf 95662343831568) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 747682759421771784) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8389369933) (lf 118757188632596) (lf 8389369933) (lf 8389369933)) (lf 3359063)) (node (node (lf 10134659219) (lf 6420223628153316507676) (lf 10134659219) (lf 10134659219)) (node (lf 417819) (lf 882790749048438804) (lf 417819) (lf 417819)) (node (lf 6912794663) (lf 135256305746036) (lf 6912794663) (lf 6912794663)) (lf 105564055535632)) (node (node (lf 253979) (lf 117658348077086) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 1062940781927301158) (lf 1614019) (lf 1614019)) (lf 16309182643) (lf 864783498371137576)) (node (node (lf 2751782949) (lf 963864884029259820) (lf 2751782949) (lf 2751782949)) (node (lf 16443482309) (lf 140754334695542) (lf 16443482309) (lf 16443482309)) (lf 3326217) (lf 963875879145439267)))) (node (node (node (node (lf 1335443) (lf 138549404860512) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 963865983540887598) (lf 101716168335525) (lf 101716168335525)) (node (lf 122610110881943) (lf 7231871349203642138632) (lf 122610110881943) (lf 122610110881943)) (lf 3522847)) (node (node (lf 1006739467) (lf 6443073552) (lf 1006739467) (lf 1006739467)) (node (lf 11289920812058490978322) (lf 16845471756) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 193520556818520) (lf 118758396592166) (lf 193520556818520) (lf 193520556818520)) (lf 3342691)) (node (node (lf 99516339626117) (lf 98966515908636) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575917) (lf 11007123492) (lf 4362575917) (lf 4362575917)) (node (lf 9224444023324234301610) (lf 1153040265016705092) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 10201096216)) (node (node (lf 999903581552459918) (lf 95668786282536) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933166964745) (lf 1130512371275055172) (lf 48933166964745) (lf 48933166964745)) (lf 16577773782) (lf 1135001672419213347))) (node (node (node (lf 11074084997) (lf 1134992876326060048) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 12885524544) (lf 11745468587) (lf 11745468587)) (node (lf 6510288921) (lf 7969633027961332547596) (lf 6510288921) (lf 6510288921)) (lf 3277107)) (node (node (lf 95118293049477) (lf 7895981166252251250712) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 1098963530625744908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852597349) (lf 108864805060676) (lf 7852597349) (lf 7852597349)) (lf 3252619)) (node (node (lf 118208171532423) (lf 85768350040092) (lf 118208171532423) (lf 118208171532423)) (node (lf 12684992669) (lf 16846258284) (lf 12684992669) (lf 12684992669)) (lf 7449960495) (lf 878296495806578716)) (node (node (lf 99517413531813) (lf 92365419806760) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939107644646129676) (lf 1044943975603830854) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2072701) (lf 878307492533633076))) (node (node (node (lf 2617434119) (lf 1134999473395925008) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674252) (lf 9298122889031309770816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 2056415) (lf 101164599672846) (lf 2056415) (lf 2056415)) (lf 3293509)) (node (node (lf 10671480967) (lf 963853889584152600) (lf 10671480967) (lf 10671480967)) (node (lf 106115288703145) (lf 972862741193359374) (lf 106115288703145) (lf 106115288703145)) (node (lf 16443547813) (lf 135254426697816) (lf 16443547813) (lf 16443547813)) (lf 3539327)) (node (node (lf 101715094462601) (lf 9297933719155262193694) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744825) (lf 1062939682415673380) (lf 141300197744825) (lf 141300197744825)) (lf 1941737) (lf 810734798842003486)) (node (node (lf 88859811084653856798556166) (lf 9297969755648862617644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16309215443) (lf 1071984265065775208) (lf 16309215443) (lf 16309215443)) (lf 3187075) (lf 622659))) (node (node (node (lf 40133852274697) (lf 12080021520) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071961176664227982) (lf 1130511267736879112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810589) (lf 135249863294996) (lf 1810589) (lf 1810589)) (lf 3211609)) (node (node (lf 15944596496403) (lf 756690504405811228) (lf 15944596496403) (lf 15944596496403)) (node (lf 1548459) (lf 1130522263658627092) (lf 1548459) (lf 1548459)) (node (lf 15638257831) (lf 8560036937906308562980) (lf 15638257831) (lf 15638257831)) (lf 5100560400)) (node (node (lf 1269899) (lf 864777994974527518) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 1130537658029604902) (lf 1613893) (lf 1613893)) (lf 16980549875) (lf 783720904101576748)) (node (node (lf 3825541159) (lf 9298122878036193493036) (lf 3825541159) (lf 3825541159)) (node (lf 1098999269854691476) (lf 6124958618387998687240) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 3244303) (lf 1135012667535654947))))) (node (node (node (node (node (lf 1138821) (lf 117660831105096) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 105564793733166) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426915254343) (lf 101164197019656) (lf 65426915254343) (lf 65426915254343)) (lf 3162391)) (node (node (lf 79791760605869320014209030) (lf 589840) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4362461225) (lf 1130531058946473992) (lf 4362461225) (lf 4362461225)) (node (lf 6510338079) (lf 135249997512726) (lf 6510338079) (lf 6510338079)) (lf 3318163)) (node (node (lf 86321931657363) (lf 7084324429206577840156) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564827) (lf 16845553686) (lf 1564827) (lf 1564827)) (node (lf 16577781927) (lf 1153040262869221412) (lf 16577781927) (lf 16577781927)) (lf 138549404860432)) (node (node (lf 990878240020267148) (lf 963857187447865374) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 1130512370469748792) (lf 1630279) (lf 1630279)) (lf 16980549813) (lf 11544059948))) (node (node (node (lf 1409359877) (lf 83567984181264) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 1135002771931267118) (lf 128104447402121) (lf 128104447402121)) (node (lf 9076798002144061571270) (lf 7305793433487435923464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309861)) (node (node (lf 1155085) (lf 6641539518842936737816) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 1130504670935449612) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990885) (lf 135251071254566) (lf 1990885) (lf 1990885)) (lf 3178861)) (node (node (lf 1237015) (lf 10469605404) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 16845832248) (lf 8389107765) (lf 8389107765)) (node (lf 68726792429613) (lf 1153049062452035672) (lf 68726792429613) (lf 68726792429613)) (lf 107212584845336)) (node (node (lf 417827) (lf 783718700582027304) (lf 417827) (lf 417827)) (node (lf 57730333745161) (lf 1130531062973005892) (lf 57730333745161) (lf 57730333745161)) (lf 7986815065) (lf 11678277678))) (node (node (node (lf 11074183301) (lf 864777994168942608) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 786508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 778333) (lf 101164465455116) (lf 778333) (lf 778333)) (lf 3391803)) (node (node (lf 774704907278172292) (lf 98966247473176) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424645268) (lf 1130485979371716622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7315693605) (lf 135253084520516) (lf 7315693605) (lf 7315693605)) (lf 3375485)) (node (node (lf 13745439023113) (lf 6420223629252828135454) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592287) (lf 2097179) (lf 4362592287) (lf 4362592287)) (lf 1958119) (lf 10940022812)) (node (node (lf 99517413499013) (lf 95669054717996) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630351) (lf 1130534361642156102) (lf 1630351) (lf 1630351)) (lf 14020088509751603462204) (lf 963869282075697204))) (node (node (node (lf 11208302727) (lf 94562832187408) (lf 11208302727) (lf 11208302727)) (node (lf 7449468971) (lf 1130480481410842632) (lf 7449468971) (lf 7449468971)) (node (lf 2056395) (lf 135249460641806) (lf 2056395) (lf 2056395)) (lf 3342663)) (node (node (lf 1140973581) (lf 86871887822876) (lf 1140973581) (lf 1140973581)) (node (lf 105565532881048) (lf 1130534357884059662) (lf 105565532881048) (lf 105565532881048)) (node (lf 7047274567) (lf 135255500439656) (lf 7047274567) (lf 7047274567)) (lf 94568939094032)) (node (node (lf 119309428007061) (lf 7084360459103108497438) (lf 119309428007061) (lf 119309428007061)) (node (lf 140750441922744) (lf 882796796832153638) (lf 140750441922744) (lf 140750441922744)) (lf 7986913395) (lf 86866519416862)) (node (node (lf 127005338427527) (lf 138550008840236) (lf 127005338427527) (lf 127005338427527)) (node (lf 16443400389) (lf 1130534364192292972) (lf 16443400389) (lf 16443400389)) (lf 3449251) (lf 1597536)))) (node (node (node (node (lf 1138823) (lf 117660831105100) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 138550143057966) (lf 31338833158153) (lf 31338833158153)) (node (lf 103367511432038939215151174) (lf 127552476479496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375389)) (node (node (lf 756688309476966532) (lf 16912449552) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3020234769) (lf 1130534357481406472) (lf 3020234769) (lf 3020234769)) (node (lf 1827031) (lf 107763145932836) (lf 1827031) (lf 1827031)) (lf 3473761)) (node (node (lf 10537312403) (lf 6641611578635998052380) (lf 10537312403) (lf 10537312403)) (node (lf 2056371) (lf 1130511268676403222) (lf 2056371) (lf 2056371)) (node (lf 7047028777) (lf 8560262118987189125158) (lf 7047028777) (lf 7047028777)) (lf 734173610880778264)) (node (node (lf 1302559) (lf 94569274638376) (lf 1302559) (lf 1302559)) (node (lf 15503909063) (lf 1130533261190987832) (lf 15503909063) (lf 15503909063)) (lf 974963) (lf 107213927022636))) (node (node (node (lf 2483134469) (lf 783712100156669968) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 864790089602433076) (lf 128105521160329) (lf 128105521160329)) (node (lf 9076798002144061472918) (lf 7969885227341442498568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260711)) (node (node (lf 42333143965709) (lf 711652310450946072) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987297813) (lf 1130512367516958732) (lf 64324987297813) (lf 64324987297813)) (node (lf 1892547) (lf 118759604551736) (lf 1892547) (lf 1892547)) (lf 3162479)) (node (node (lf 10256777027746147745798) (lf 864776895194464284) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953559221) (lf 13288824902) (lf 12953559221) (lf 12953559221)) (lf 16980484331) (lf 83569326710808)) (node (node (lf 1466531) (lf 117659019165736) (lf 1466531) (lf 1466531)) (node (lf 1925323) (lf 1130534361507938372) (lf 1925323) (lf 1925323)) (lf 7852597305) (lf 107214061273134))) (node (node (node (lf 1006706695) (lf 774711497837576208) (lf 1006706695) (lf 1006706695)) (node (lf 7315234829) (lf 16912449632) (lf 7315234829) (lf 7315234829)) (node (lf 1827037) (lf 134149814779916) (lf 1827037) (lf 1827037)) (lf 3506497)) (node (node (lf 25840603750411) (lf 10201333784) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825639465) (lf 747682759824424974) (lf 3825639465) (lf 3825639465)) (node (lf 16443580645) (lf 134153707094086) (lf 16443580645) (lf 16443580645)) (lf 3473789)) (node (node (lf 31337759285257) (lf 9297915704756752678942) (lf 31337759285257) (lf 31337759285257)) (node (lf 516127) (lf 828752501791981604) (lf 516127) (lf 516127)) (lf 16040911023) (lf 864780749122306076)) (node (node (lf 8412490009117514285188) (lf 7895990184446622285868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14966907023) (lf 1044953871208480856) (lf 14966907023) (lf 14966907023)) (lf 9445872513899808129212) (lf 1135006070465912884))) (node (node (node (lf 13355835527) (lf 810743593928343568) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 16845438984) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510321741) (lf 1153040261392826382) (lf 6510321741) (lf 6510321741)) (lf 3457357)) (node (node (lf 1543675923) (lf 7895918118056491204636) (lf 1543675923) (lf 1543675923)) (node (lf 499739) (lf 738675560972320788) (lf 499739) (lf 499739)) (node (lf 7449927719) (lf 17181802604) (lf 7449927719) (lf 7449927719)) (lf 286736)) (node (node (lf 972878684850667668) (lf 105563719991326) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 581699) (lf 1130522264866586662) (lf 581699) (lf 581699)) (lf 16443662515) (lf 783718705078321192)) (node (node (lf 1035920284480454790) (lf 864785692898099244) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16443449541) (lf 140754334629998) (lf 16443449541) (lf 16443449541)) (lf 3211529) (lf 105564055633984)))) (node (node (node (node (lf 1204363) (lf 138546787221571) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 864786792409727022) (lf 7046897705) (lf 7046897705)) (node (lf 119311441748119) (lf 8560027915313891016712) (lf 119311441748119) (lf 119311441748119)) (lf 3359007)) (node (node (lf 92369178402950) (lf 1135012667535654928) (lf 92369178402950) (lf 92369178402950)) (node (lf 1369119578441187344) (lf 698136016963354636) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1585320401457348696) (lf 135250937036836) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162467)) (node (node (lf 99516071190661) (lf 783712102170083356) (lf 99516071190661) (lf 99516071190661)) (node (lf 9224227824150015983770) (lf 1130534358420930582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 128108541542568) (lf 8560181070686570725444) (lf 128108541542568) (lf 128108541542568)) (lf 774702703288090648)) (node (node (lf 855771350710796430) (lf 774711501327269928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259987013) (lf 1130538758749208632) (lf 57729259987013) (lf 57729259987013)) (lf 16577872102) (lf 963864884029186092))) (node (node (node (lf 4630814725) (lf 85766739034128) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 1135006070465986612) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5973401625) (lf 1153040260990173192) (lf 5973401625) (lf 5973401625)) (lf 3211569)) (node (node (lf 80999653353768227677749252) (lf 6420241640352802766872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973625493) (lf 1062934733606715404) (lf 101716973625493) (lf 101716973625493)) (node (lf 1990819) (lf 134152767569976) (lf 1990819) (lf 1990819)) (lf 3309935)) (node (node (lf 118208171548823) (lf 85767007830044) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058221) (lf 15570526312) (lf 12685058221) (lf 12685058221)) (lf 16980484269) (lf 1135014318682636312)) (node (node (lf 88255274414894044227608610) (lf 92364077596712) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12249124504285601153092) (lf 140750642962500) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2072827) (lf 13087703092))) (node (node (node (lf 1543626759) (lf 92363808899088) (lf 1543626759) (lf 1543626759)) (node (lf 846771849111306380) (lf 105559559340096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1810587) (lf 1153056753933271052) (lf 1810587) (lf 1810587)) (lf 3195205)) (node (node (lf 10671480971) (lf 963853888912949272) (lf 10671480971) (lf 10671480971)) (node (lf 4362543129) (lf 1130511268139532302) (lf 4362543129) (lf 4362543129)) (node (lf 15906676933) (lf 129756868477016) (lf 15906676933) (lf 15906676933)) (lf 3383707)) (node (node (lf 10330573028832560971784) (lf 774706002426953758) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581121) (lf 1130512369127571492) (lf 1581121) (lf 1581121)) (lf 1958121) (lf 1134996726765027356)) (node (node (lf 56627600613383) (lf 7084360466799689891884) (lf 56627600613383) (lf 56627600613383)) (node (lf 1761491) (lf 1130538760896692312) (lf 1761491) (lf 1761491)) (lf 17249050817) (lf 13087801408))) (node (node (node (lf 1122313) (lf 95662612267024) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260774) (lf 1130494775062216712) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241755165) (lf 127553281785876) (lf 6241755165) (lf 6241755165)) (lf 3424599)) (node (node (lf 12013723795) (lf 6641584557038233780252) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455200006170) (lf 1130511268542185492) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16040927463) (lf 17181868148) (lf 16040927463) (lf 16040927463)) (lf 105557613084688)) (node (node (lf 1286299) (lf 10603986974) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 1130533259983028262) (lf 1630403) (lf 1630403)) (lf 9224480056519836713138) (lf 107213658587176)) (node (node (lf 31338833174565) (lf 94564443062316) (lf 31338833174565) (lf 31338833174565)) (node (lf 16443285653) (lf 76974940848136) (lf 16443285653) (lf 16443285653)) (lf 3195149) (lf 963877535526600768)))) (node (node (node (node (lf 1597587) (lf 138546787385411) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 95663954690094) (lf 92919941079177) (lf 92919941079177)) (node (lf 135804250415303) (lf 7969741112153366380552) (lf 135804250415303) (lf 135804250415303)) (lf 3178789)) (node (node (lf 9597722763) (lf 138546787221520) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 738675560435449868) (lf 12148170899) (lf 12148170899)) (node (lf 193520556802136) (lf 127554489745446) (lf 193520556802136) (lf 193520556802136)) (lf 3178857)) (node (node (lf 10537312389) (lf 810733699665920028) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 16845668388) (lf 4362575901) (lf 4362575901)) (node (lf 1941613) (lf 1153049061109858372) (lf 1941613) (lf 1941613)) (lf 864780748853870616)) (node (node (lf 8191210140077751713934) (lf 7084333443002902364200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 972885277557686299) (lf 57729259986953) (lf 57729259986953)) (lf 135805928259798) (lf 1135001675037114412))) (node (node (node (lf 13221568645) (lf 756691601501437968) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 117660629778496) (lf 11611234443) (lf 11611234443)) (node (lf 5973286937) (lf 81373255860236) (lf 5973286937) (lf 5973286937)) (lf 3391797)) (node (node (lf 774704907278172292) (lf 6641611576436974796824) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 1107970729880502284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7047258181) (lf 118760409858116) (lf 7047258181) (lf 7047258181)) (lf 3424633)) (node (node (lf 711652314142883974) (lf 1134992876326453276) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16980091053) (lf 15973179502) (lf 16980091053) (lf 16980091053)) (lf 7449927727) (lf 783715955829489692)) (node (node (lf 95119098552453) (lf 1134999473396219944) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663175) (lf 1130531063107223622) (lf 1663175) (lf 1663175)) (lf 1711436585663037532) (lf 98966985834548))) (node (node (node (lf 4764917767) (lf 783720896249823248) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 138546787221576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1826971) (lf 107761669537806) (lf 1826971) (lf 1826971)) (lf 3162439)) (node (node (lf 11745222791) (lf 9298122867041077215256) (lf 11745222791) (lf 11745222791)) (node (lf 106115288703129) (lf 1044920335231418382) (lf 106115288703129) (lf 106115288703129)) (node (lf 15369543845) (lf 17181638744) (lf 15369543845) (lf 15369543845)) (lf 13086818339)) (node (node (lf 119307280507017) (lf 95668115193886) (lf 119307280507017) (lf 119307280507017)) (node (lf 141300197728441) (lf 1130533259848810532) (lf 141300197728441) (lf 141300197728441)) (lf 2105581) (lf 10940039198)) (node (node (lf 10847144904496058220550) (lf 105564659515436) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14430134419) (lf 1130534363923857512) (lf 14430134419) (lf 14430134419)) (lf 3195139) (lf 14362001475))) (node (node (node (lf 40134926082057) (lf 864790088797028368) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959233624260750) (lf 891797947497889800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16980353181) (lf 17181081620) (lf 16980353181) (lf 16980353181)) (lf 3359067)) (node (node (lf 29139004497941) (lf 756690505747988508) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548443) (lf 1044920335634071572) (lf 1548443) (lf 1548443)) (node (lf 16577847527) (lf 8781397866791225835556) (lf 16577847527) (lf 16577847527)) (lf 10939367440)) (node (node (lf 1286173) (lf 7896071241543333707806) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 1130538757541249062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104664576181) (lf 783720897659125804)) (node (node (lf 2751782921) (lf 98967723868206) (lf 2751782921) (lf 2751782921)) (node (lf 1098997070428668052) (lf 7969633025762309292040) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3457297) (lf 1135012670153392192))))))
set_option maxRecDepth 524288 in
private def p21739 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7aa6d1c1ab1b4536b62838dac87030db41c04e6f81ca020a736c07103e139ae27383889cd303640104e2b834638aa341c36d097e0e0233bc40f089a19dc36086829ccf13a47194e65814211aa731c4bf09c614422eec5f50bba1442730c5dd0be9052e077814b025d394e0b18e529cbf37940404e5d8c66128c324869c87cb0f9423543cf879e11aa72dc37700e610941c946998a82128c35886c50d31384602e8e108d7b14642a046a98d8a1aa2359c6bd0d65396612784c5076a392a72bc629052d0a660d182989cab0594729c03b01291ae62a086330c921ae2322c6d70c8a0bda719c1a303fe38ca32bc6571c8538c60b2803b012136e60308e311c69362e0d58d8a880706ac6dc43ff87fe11442014e5180c2077c718ce310c65195e06985fd0cc518d6230845b084d022632b86c500c2022214cc1dd053218a631a86289c9f13f41138e3c8c0f1b0c3034e4d86ea01141c24e4b8a3214b2724c573062d391e20284ac87eb0ddc27c83f49c8b13b42a04e4389da0e22720c055071138fe0d581ee9c7b134428b40898cc237aa043c0870002022271dc26b0a8138de1b68e369c73184430c4e3780560e020efc1a309e6077a71ac1a309ea077a6dfc4fd1b7d38ce13481dc9c6319243338dea9c5f0f5c218442f9b1a198220ec42f0c65105e20e841708d538b66ea869e9c5709ac0ee4e2986da13241c0442f8c92199c1c4442d885a11642174e27888636ea712c4f1081a0e2a711c6a3010a17ce34385f29c43057c03280949c3f141403483929c3b00e42ce4e1b899e145a6e7c1a11b9d384e0d18e129c33050c00480909c2f18b42fec6bd0bf938560048005027d384e274805d03bd38460d180ef0292077c707c12f0c5e182e35a860a858f08bc04b41238386048c161c2c705f60b0a706c175090a0d3c2e98d390325362e03a8d8a9c1704dc248842a9c13045423e83fc93bb0c8418d831d13b9381e26f81d2830f11f40c34e058ad6162a701c56b09b6162a352c0d70041062e0bb818a8bbb192435242518bba1a7a0dcc1a1005e09440dc418b88fa062a700c56b1ae137fe04f80e29bfb123c235459d813e030a2ccc5b70bb112b62cc84ad0b39043e0878df883e306ac28381f09b2b0d446ca4dfb85fa0c141b24df988fa34c26fbc25904c208fc060419d86aa06726fac177031537ce04f80c09be305f40bb80c09bdf06b411f80209bb701546ed4ded9a6e0b8c092465f86a20d822eec5dd0cbe0e221ecc3d90aed37ae27a838986de0e226f4c2ff0622095a6f3c1ab0a0612e26f2cd470bd9378e111850300ce07b26f0c0630145377e04186218c421b142f746398d7a18e26eec51103ba351c34f46358d8618d26edc36f0712020c32f86c30bd937665a286c98b422d0a35fc23d04e915c625c85b90ae211aa2f2c6c90bca1a2c24c45e78bce1afa1bfc36d06fd375e30f8dd58d86197a648cdd5193e07d46484dd5841a08046454dd3834206e26e8c06501210f8e1f1846a9b9f0aa426080330375028e11e80a301c537362c385cc819304dc248819e818b031400380c89b97160c2be84b89b930cac29485c486d31a44349864e833705e40cd4367835200f426e82b90452074204cc36905f20d9a04bc099000a025a2f0c3c70851177e00185e10bbd371e05080c29b8b126c6e1c5d51b831b54344460d8d8218326dfc1ab044a07ba6dec4c1037136ae1bb8daa9b770f5c21543f5883e0e4a1f3c3e707ea11aa6dcc4fd03dd190e35a86429b6f0dd40d4804b00411abe36186ae9b6b2b9c572846a9b6736bc3504db189be012c1c2465d8d0e19726d7c6c50c4136b62b5859a9b5710841c94d85883e166a052c17d0149185e6c286169b5306fc0104da7878e0f1413d45eb8c3a126c2f586949b33366430b4da58a7609ea6d1c50703dd36860d581f09b3f03d409f4d9d81c209ea6cdc33d0311366636b86889b2f047c08780208233042c08c80209b2b08f413d418988fa06226c9cd8709350676249817901c206726c8c1ab0a1207c232cc6590bf31af42fc4d8f866a0d926c0c1771b01196e082865b0c0b1ad430246ab8d7a1aaa2e7c5b70b9d363636286569b1714240f746758dae19d26c4c6110d15361e69f868a9b0b1b5c36346798d2619e26c1c5e70ced35f60bb8d7c9b030ccc0c54d7f8cba1a1c313467d8cae1b1433e4d7d88fe0d040c54d7b86920d345084d798af60c9c2e14d77847a09da672c4a50b2d336e66d85ad0b5e32ba66dccb10b62335265bccb719b616cc6724d758bd21b426b9c0a70a3e35826b8c4ff0b2d35be36a86c69adb1b646b5cd3f1abd35a619883609abf0c946af4d6785c60d826b2c2df1a69358e0d681af062d358611e825c9abf11e42bd85c29abb353c1ad4d5b8c9a184636586109ab306f46abc33704ad18fe365863e9aab0de41bd846a9aa708f419b83169aa305cc23c81809a9f34fc3264d4d8672044c6984d4b88f2170a0b8c11b02e1352630f8d478d8618a2328c5eb0ca11a5e2ee86970945351607a80209a8705e40ce4d4187ae0ff269fc6cb0d9134f63258d3b8dae185a69cc6db0c371a4c30d46d58dae1b5269bc2dd1a6b0cbc1b04613866e09622f4c5e90c2534ce1a0847f031305dc08a81889a6305dc0c44d2f82e611cc18f8180893f05d424383470325127624f8447093934b628e831108d5) (ReplayFast.packedGroup 6 0xae40e64f5b816a060a7acc1ad035609d27abc4731df53d566be80411e6d04f609d813d00411616242817308e618f22bfc57f0b0a12e27a9cdc109313d46248813703313d3e248813703353d362398f409e9711cc7a08d8909313d262398f411e8f362424d46018c021a527a2c1951b33366424c4f3b88863cea7a1c6d51a760d3c79481950a76032c1e94e73891e39cc1e94e0d8b1a049c7064f41865202b40c14f3f8682173278cc47f1e313cde23f8f369e73044c161427d88fe3ce213cc27d060a09e279ec115030d3c9619c8f249b9311bc2f28dc89e7704541fd444d8ca2113279cc1131e6f0d046984f35814e0612799c4711af13cc61a88d669e5f0cd42e74f2d866606221b1c32f05be0d8a795c06d03d13ca61a7848d0ba93c9e1d880a49e4b044c0c24f0381f63c0a791c3511ac93c860f182e89e3f01c46cf4da58196369278ec4d903993c6e2eb80989e330d042e74f1788ea372278ac5350a6212e2784c4891e113c4e2c98f118692174a209c67908253c3e0de82bc8c830c9c3204f0d89b60e120f5c50303d53c2e2a582769e13164c2e946cd84ba095c26c81d08c830ac432086cd0b853c1e1988eec9e0b0f5c214491f9af2247a781c57905813c0603680209dff14dc2e74ee984523ba277ec435093934e61a785d31a72065277dc0ff03013be669f8d789def0b1477ac30b04b13bce18282589de304846984eef9ade170a776c35106c93bae17180989dd300f404a46798cf21b6a773c4dd03993b96266802e9dc700f40e74ee1809e03a40404d4580d635126efc02901d6377c7684edf81d6021a76ec4df1c993b6e15481b49d33133474c4ed98922350a76bc22103a13b560388e3e9da7011c26e82bb03a13b46260802e9d9f19341ad4ecd89ce0e7c01484c10831091e12383169d9700ac0424e6f804a013c7374ea388421aea20cc5dd010510561df8419082a11aa0ddcea303753b262688e4c879f132c01743cd879a0f3a715c4ef1c553b1e15b81d08d0313bc3404ec5820a18143174ec3810637940ee4ec19bba021275fc4d30a2d37766ee85ee9d7b13f428b440380e2100a75dc50903d93ae60af8dd08daf016436b402f805e092c6e946d7813a039c36b4eb789ba074275ac3371ac1350608d8d409d6704cc07c4eb180ca057404a4089899200d40444ea99b5e3aa26fec3d71bf93abe03084f51c553ab6747861e9d5700dc2608e9a9d531a842884ea7841a0e846bf429980b209a427482989d4b0f6c07c4ea38c4a18140824d7f899a374c6bf83809d43137c0e84e9f86620d84182825c9d3b137c0e7408981120e0274dce171a5938761248e1c9d3300dc1c04e9789d2081c0ee46cb89ea018413586ca87db140c6d043e587da0f9274ac4990c7a1a2a749c24509713a4613685408cb30d4c1b240b9898a0274018824f017219641bf4e8f9baa373a746c4bf0d353a2e13481dc8daf09a436b4e89807e0e12743c3331a6139fe1a981969a0b00d47144cfb81420302362c6c51a0a080467d442f885e0e2a733c09d0bbd390e01f8dcc9c672d545ab846a9c4b124c0cc4e199a5a12fc01a8e178d4237766c683809b9b13441c248d7886a10f446b4dbd80b209a427481dc9a5b12fc2884cfd80b632da365c6cb1b9d336e26b8384996f373c27a82690d951b5e0698e1703b91b2e333863303b91b1610b81fd19f91b0e01a83808d83181400146bb8a120e4a35ac5070b2d1a760358e188d3713a46ee4693897639da348c5bb1a591a1e66d8cb68d0b013c733468180a638ca33fc36f1c4919ce0d08dbc8ce316dc6e6418182e606020cac175032906de0d081b6836b06840da41bb834206ea0c1c17303050e0e1b68382832705d40c9419182ea06420f0c1a303c107660d181d887170dbc1c541dd834607720edc1a303b50e361b7838c8ca70e8473f461d8ca6187230ac6530c29180632986008c931a4c34845f58c9217d2332c6870cc919be35d866e8cd31aec33445ff8d7617fa320c6c10c8118f6365863c85ef1b2c17b466d8d9619b2323c6d70c8d178e35a85e2853b1ad414e45f78d8a17da1eac6c307a90eb636183ac8bb71b0c2ed44a38d3a128a335c69b09451136342844c8c8f19fc226463d8d0211321eac67107a9178e33983d4875b19ac1d642f78c8e0bda14ec63d0539000e2f180028bb7176c001418782ee061a71ac05b1c850b1e0b482c69c0f018471a4deb8352381a6f1c1ab1bc50f662dc83d88373131c0dc4dcf80c237aa064c179019108461088dce9ad30d446b44dab80e636aa07cc17b01f115de2dc8576848f06b412341ed835607b20f5c1ab03d506160bb8184831b05dc0c641d38352074a0e8c1a903a107360d481cc839f06a40e741e9835607a228ec5bb0a3917362db85cc8b9716dc2e5439386ee0e4a151c1af0545072e0d481ca833305e40cc419f82f2067a0cbc179032d17462db85d09a970cb46a5438586ea0e12742c0711b45396e2828e5a9b7f01c46df4d9180ea36426d8c3751b613a0e01084af03d90986098802084b7096c17e82609d0300fc1bb84db070939fe01a86829bbb08046ee4e1f86ee107c70f4e7d89ae393273dc06703df06ac28181ee9cf3019c1118da28c6719243194e77842e14426eec1a304d6377220ec4e7083937162428dc49ceb38b42884e7388c210c2738c1ab0a0e)) (q (ReplayFast.packedGroup 6 0x131c6e9861f0c461abc31c829706220c1c13180eb1576369c28c854109da2ab231dc311060e07b413b827b04c61ba417f825d02f605f46db863b01d62aec54b8da70a322ab427680550a820e2433286b68c77011c0be817b1b6e098c01181790e7a1e143d58a97049e0a5c31b863b0d5217cc72c808115ea05140a38ab19c2a2c3254bcaa907323d7a3d5c17d02f636dc04185ef0bda17c46c68dd50c720a5c1278aa91c522af47208ab3044213f470d478595762eb412783b513c11cf60be817b1b6e01547af873d078e2f1239ec24f052e18dc3548e590d730f1c5cd43f5804611a422f845708ca2d7454f8b6101d60a5c31b863b0d5217cc72c8b5100922bbc1fa808100aa0f1c71943f582f605e40a28147027e2c220f6c6b9163a1cf435c83f503e629d4105820d03da13f454243f587ea1ae459f8b5d0372188c31c899302fa05e40718ac88a7f121c7a243f58e7a0bfc188825d0dd21ae459f8b5d08ae117c23484650d22008c54f8a65098e082c6e9861f1a8e1eac1fa8aa300a638aa1fac519153e131c011820b1ba636bc35086270be6187c0d0800b001a2adc55984fd044a2a9429f8aa906da0fd434b85650a2a12e21fac4eb09da2afc55683f5078e2ac454b81531dc114fe5528a9f0342002c00682ff061a01242688a99057a12e415485650f0a271429f8696956f138c288839f1b222ab23d5c2ff062209740be81791ec6263239eca9b0dd200fc17f831104ba1ae459f8b5d02fa05e439e87ab0372188c35586391cb2264c0718ad4932709b407382968f5700fc0be817916a20ed44e6826d01c62b3239ec03f0e7a2d441da87aa8e7b07cc01f820d03ea1eac1da8ba50e7a2d9a3d5c7ab13991e561da83828d731ae459f473d89fa07b235cc17d02f636dc374803d05fe0c4412e85190e7a1e5453286b9154607b427084fd156608647b046b983fe1ae23cac24f0f2a0ed44e689950f570a244344795849e29ec3ca8b6703da142427e8b9b174a0e7c10c89928f2b09ac0ff898c8e7b011c01e817d02f636dc01181f30e7a093c3ca8a7b15ea03ac3d58b6704d613bc0298297151318a40ee47ab83e605f40bd8db7043a08845c18ba5029e138c3d586931cc23b7a3d5c39f1b222e6a3cac3b5098a39643c0c6ad0cba0e0a39ec1f30a3200f453286b91546088455984e31ec11ae613584ef00a61ae40ee46e985fe0c4412e817b060e05f457186e9035206c46db8f6d00420ddc39e8781049e3a6c55d8aa9155a2a8c7b2827704d62acc1168a6507321eaa3c0c377062205dc1838ab717ca2ea45e0878104ee2dd413587af016a1d023c0c4ed006207cc10f822115122f64075839900aa020c7308d2c8e7b2cec17f831104ba05f40bd86e9035200840d88ae3060e3a6c13b87808dd32b8c17f831104ba05ec183817d16ba1e547b4827703560084374873d1eba2acc2b08ac08e7b0dd41da8b2a8dd32d740bb873d0dd22ada7b4cb5d0f031e047b4846902f6117c0be8cb7035600847b7c37707a53da60be817901c53d8e13680e3152d2d765ae8f63156d2d76125824f16b932de65b826d04d22de265bc46908be115c2328acf176f09ac6da4ae385fe0c4412e817b060e05f45db8ae3079609d47b48f6f035236dc7b6802106ee3dc45518a9715522ab402c8cb7072e0e64559822d14c93dc61278f730f013dbe18382ff062209745db83cb04ea2b8c0bd817d1ee2093c7b7878100420dd47b9c795076a2d9c1348ad49ee32a8c54b8a9f04d209343c04f6f85fe0c4412e8ae302ee093c39d8795015e1b9a7b4cbb703e63db42ab8f689edb05ec0be81cf035212a40104f6b868e0d6a3cac17b02fa1e4c3ca802094eb3dac0fa820b14e93dae5a681ff14e13da67b4820d04022d327b4cb5b03ea2dc2571c2ff062209745db817b02fa3da40108ae3175212ac1c24ae396ea06a45ae81f5156e3b9430f8d4715c60f145e04ae389ea01845714f6985fe0c4412e8bb716ea2adc1ba837717522f0401884f500c23da45ae824b099a07d46e9861f1a8e2b8e74583cb15c53da65ba8377178213d41ba8ba9006212a40e781f31ed22f641168a8901d60e646ed4f6983e62dd41bb8bc100c213d41ba8ba9072e3da433283889ed3018427a817d02f218c46de81dd15c6098c0714bb782f605f40d5802106ea0ddc2548bb7156e2ea45e080311ed22d740e781f3043e08845448bd901d60e942738dda9ed305dc1258f66976f0dd41bb8e9b049a131c3ca8bb715522ab401b85571566139c1cb820d1d533aa43394bb7876a0dd42ac8bb69d3712a41bb837502ee3a6c1278f678f2a1cf4374c0af0dd13a6e5548aad153e13140e781f3043e08845328ab300560e942738e9a9ebb0bfc188825d156e05ec0be8abb1eca06ac7ae802103e6083425481cf153d3d9655d8ab709760bfc188825d02f60c1c0be8aa304ee09ac3c0824d153e06a46db802115520ddc5568061072e1a6a3c0c17b02fa1e043be80209ebb138c25d817b02fa06ac010837506ee2aa455683970a221a7c6ea8e411eba3d8e1268a9e9c8306ac0bd817d1c8207cc10c8a65007a008425481ce9c8305f40bd8db71552138c0d58f6100420ddc2548aad039e0e5c10f8e4114c93d860be817b1b6e2aa401e804714ca2a641d28e189ebf0f1c5564f5d86ee2ab41cb878e8ce311ec19d8670839b) (q (ReplayFast.packedGroup 6 0x943c844a187960dfe18686b90aaa2cea186c077017201d41868235060e01bc1888275009a00140fe8b3b078a336c1bf8b71169a2a8c2508b6686ff02e4026837f17ba2d8455d8bad09430e946ef437f8d2237a405c804d151a38ac31885f30106146c137898d10d20e94538430d817201bc03a8073009a2a3403b830d046e0f146d881fd09420dfc5728adf159e3a3456a437f86fe17b42f98d470d46177c342868117b9177e5b88b791cc62d9a250c1fd1b621ba428d84a1074a2afc5b38b0d0f021a1457a86310be60732250c6e916262dc44f98ba50746128228dcadf074a2b52250caef179e17b43c081cd15fd0dfe7378a9a861b02e4037807503fa0c341e28cb6861b0c1c05c806f062201d413a8a8d10a107f659d81f30aba07f4552837f039e02e403a81f30aba07f41bf81cf01722a9403681fd08d2117c1e9851b0aba07cc1868465154a140c39e8ed50432082c5de8adf16262d6c1b7805501d213640e780b9156600540028025013a379c0e882b705722bfc2bb80ef1ce2098c06985fb0bfa177c33184a1169e36c45d2473d84321cf2265c5810aed073e02181ce83fb07f4536437f963a084c59b41cf89b209540e741fd83fa2c84033837f03e602e453d8a6483fb0dfc0fe8b2486ff132c0b4816314fe0dfa53dc25514f52e0e00280390171132e0f980968377132c15781ba96eb01146f84b6386220bfc0bb817d018203145aec04304b12d3e1cc8388965700e40494b0982f605f40d5807500412be615b83fc95df351c0ec4ae3891a065256ec479065a1712566cd3d06b52b1605c8005166e0e941cf8cdb17352afe1d283a717412ade03a8eba95532cdc1008b20954b07fc10c8b708d6f159414bc6b7052d2a7e1358e571c552a5e0fe899c8d831b040824a8d81722a6c07380eb1592018c53640b981722a162af8b4894ff135c74443ed87da2caa53dc03d1ed929c6559824b16b521a64348aa894cb2c741048b2493e72b7c1348b7090d7226441b80b510cd21a61258b508f570c44183817d02f2038c1e8827683db07b476d4795891a34e23c8c0831bca38aa3c2c0531cbe38aa3c0c17b02ee011c15b816702491cf610a8b8a8dd300940158aa88d7311a422f83d28d5b352471546ab808e1002348c029004a2a7a268c3c50d220e941cf84d08d2329fc1cb8a7a8c7702d442f4637809e014456e8dab158905060a08b0c8bf3015476645dd80c21a6a2b2c20d1da113461e28b9a883301541c5414182f605e4210814087eb071c12b42c789a23af20f6c621010102e605c8b3a839b01440a3808081730bfc188825d0dd2073405c8a6d03da00fc595803b049e0ed416383b5078a27cc57c83970aae2bfa163c3c513e60b1c1f6cb2f072e2cda163c03f00760b1c27b8e1b02ee242401d803d05fe0c34046822f11760af407f89d883db008c532803f007a2aa45ae8a9f03da155c559437f88ae11941fd41ed898a08343398daf0d420f14556839709ce144205cca9b039a1ba401180eb03da0dfc05c81b907962b7a0dcc055097608641cf84e7083102e602a836f01d6093c011809d07da02e45d2804b00922d6c57f81a1041606e430f86230c4e176c2fc85f3016e03f404040b981d60e6405c43ed897608641cf84e70bba39ba1bfc023078a03ac1278bbd04320dfc3158637052e098c1e58ad91b7a0fb45b5437f897611a40bd845f08ae11940be8d8d1b5e06e47198db717360ed41d2837e858f115c232840083db155c0e640b9876a02e20e6c6e90016003417f831104ba11a422f830708ae0c34232869103da09dc1fa81f3058e082c10c82150c7615945b08bdd039a2e4231dc30d08ca2a7c5598aa5039b134c27e8da30399159622b84690dd2117c232869106220c1c0f6827707ea07cc163820b0432085431d827b0046002c00682ff04ba03ac2b286ab076a1ae2355c24f10d115962b28ba5098a39641da83990d2f1ab432e837e8acb13b41b7824f0a3213f43558b4f1706134c2628e59076a12e435387910aca1a5a355c4fd061a11946df8da30d56134c0e6c4b9039a15da355c45f070e11942188b5116122d8c1da840d13e918ee005800d061a1194025873d16b50b1e1fa81f306220c1c0f6827708ae117c23484650d221ba4005800d061a0b1c355837d0c760834542873d89fa13446d184b91c3615da355c2c714ca07b459f851904c629ec72c86a70d5e391439e42c78dd200f45ae803f05fe0c4412e830703da09dc1fa8b3f02ee117c23286ab0c762aa41068209174a2e0c73c8dbf058e2ecc5868ba10856102c48589f5015e21aa355c311060e07b4374803d16ba115c234803b0a320fd413b82630046117c23286ab153e396435386af0a8213b46d38e328d5707cc22b8465041a082435583b515662a9427e8e1b058e0ff2355c4c50a321e0429643f583da1ba401183f50d5618ec12684c71ba6187c3578785151a00fc5d6478584c60c4418385190a8213b439e803f1b4e2e6a39ec311060e369c53f46ab8622098c183827b0d561cf428c878514ca39643538da70d5e391453f4785807a2c7239eca8d007a2d82355c4c5004609346e9861f0c46189c35786ab0cba1cf43ca8aba8e7b14642a08e5909da3d7a35bcdaf0c6d18ee31d804b007e29c231dca7b007a2d421fac311060e07b413d82630dd2008c31d8b5d07ea) (ReplayFast.packedGroup 6 0x23fc18f835b0c9a184457742fb89a20a4c1a482fb11fe26f418f830d0c2219345cd835a9a7b11ec2e844d189a2293a122c2450a3932de23d833b196d0bee19d81bd0a6e37dc17d8117822e0af269cc31f061932de2c385d089a3122c26882c906420d241ad864d05c232dc4cbc3210526265c5f288fe996f0b844d34c6b95aa1b725c8cd8b0859146e181830b0a351346268853185222792268cbd905262e44089823d066e26c40de8d591e72096415e80bd09aa14c40d783030fce1342600cf291b4a2b8a5c8c23d066e0c844d881bd04b22d5628f8b550b8a1b442f48b9097fb35d42174be59a7e184423c842f0b8a029c28f8eb497bb16ec120831695eb123457a4261826a09825ecc28b14192f3e0318092978b2744562891a978304c475246a581ba1a925dec44307ae38225d9c4790b892eb61a581949753037c734417b82f60a7c6a940db88f20cb45d2818081ab036c06a4ba59aea352a5d0c11b05792e6e16a89b0972324ac1868a469717071c6f94b839bfe00142ce4b7985ae233a5bac2c30f020ffa5b8c11b05852dae09e819a96cf0c2c17e83111699035606a802096c30de47b74b5b854215da5aac47508f224f228ec3af0a392d461958479158a35d42e2499785260a444cb4b1384ee2c4c13d4b0d9a622c346fa4b4f82260b125a6cd631d260c5a59dc34712ed2cde145829113a12cbe1a28a0c964301b46d14b1380da38fa586c04101852c266fa8d3100821672580ca17051226d257fc2a1062d2bd6066819495872b0c1624aef937a0c3447f49a785260a2c4d34ae580ce07a256fc2b3062d2b66090818c8d0311f43404ad58ca20d6a567c0fb0af20ffa564c2d706b527ce19c89f2958b11e47a04ac38616097a55fc5430a8e12e255ec3391a612aee0de823895670cdc0e48ab1847a09622a2c5450a9212e2139c39704e52ab601b8ea68caf016c32b429984020a62552c055169d2a8e1eb8f3a839b009c0e64a9b864a3bea54cc0331db517e610985f894f700dc6bf48d78872235a538c0591d150f561b983d48bc70dcc2f1429d834e0a721d6c37107591a1619486848c631234318442f865a10ba532c0691655056e0ad8f1e93e711f47784869884636b23d5c4d31dad1e460398ea28f0b08046de467f80be19fa35ec4ed04da1af212ac4d904a91e060258e9c8e7b11fc79f46bb80ea1aea374c04b1bd51ae61a78d3b0daa1ae2360c3531e9d1ae6246863103261634093842a8d2311bc24d468588ee3d6a341cdb11cfa095a340cd311bea027c6cb4663823e063231bc26d1e5118c61a785d28bdb0cb423c86111a7e06047818d4a8bbf0cec08d858705810c3623b830c8adf121424c451b853e10da268c11305c20b0c15e856f053e12e42a48436899b120c239849889170ce40c44469813a00b43604465891604a40c944578bae363a224c499088f37042e944138892111c1a485930826174a17dc30b05f606f412c443784ee09ec04f8f00885f11e40c1437f8bd60652186c0af03050956021825503a509ce01584bf1d82139c01584bf086e10bc1c0414380a63a5a07ac06501ea05640a141fd83fa08640ff8c6a83fb2ff41008c0082fb107c2564151897e0e8434d414185c608c2011c151004601a45c18df10171021e048809302d208ca011c02314da2e0c0438b3b06220c1c53f8df1028202e4033806304ea05f40318ac882fb019c1f68b2104d221d20a8c02314d9051e01b84cd1ba505066f88a8c8047008c043c55d1675008e03b81fd16760c44183830d010e39f459b839f074a2afc5cd8df1000a008c02084d115ea2eb41e3827b15aa03a40a087851b222d9a0a0c145028e0502043cb37061a01dc59d817d06ee021c011802b0052009c5848e7d04e5021e0be83c5061a05f4043837703fa054458480450082010c1bf80e9078e2b520a8c30d02fa021c0a881fd167639f45b387ab00a62b540748083196e115a043c30d010e05460028df0810f05f41e28087097e0df40be81fd0f5632dc0a8804f08ae117e074808288af17b42f98d470d463a5c2ef4151959e115c029869a810f05f41bb830d1612010404380e902a20f1c5614151878a07f4074845709c63862043c30d02fa0ddc5848041097e07f470b80871cc60f14580408783fa05f425f8ddd097e385c2848083010e013c0a8863707a2398c22bc46908be115c23283c71b690dfe0bc8b5115ea13045d684e30a221a8c2f98087039a0514558427396a22bd426c81cf04aa074c15b823682fb0c341bf8273004600ac0148b3b02ee05f4063825519b62d42139cdf10a36010c00281fd049209cc6d78673163909ce13986611cd62cba139c17d02f20154029804f16d62b6413980e28a3705dc06244a19b1a1a0a1bfc30d03fa05dc1bf805509ce12846f880c50046010c1248b610ce6375c1c444a189ce07f40bb84a11be203140118045008609245a884c11d511286273805503fa0944731437f83fa05dc5e28df116ea03140118043173609245aa8e631b6619ca186c1fd167602e45468005009a0c341bf806d09422b1428d8aa3004a020c2f986a319b6177a28dc1fd01720dfc03684a116760c34562851b0c621ba40128027155a2aec54c85dd097a0fdc55e46318172013454681fd010617b46a38e9704d607f42748a8d1bb62f1228dc0b9009a2a345598b7117ba)))) (q (q (ReplayFast.packedGroup 6 0xc2c17e82c4928b0a444a24f7b88e211bc4c44f7988e214c2433c43910cd3dc61428a1490a30f5c6fe83bf085116d62da88509edb36c415c83fe9ec711c42378a58994709b41348ca2933f192424d485190a23d8c7b8899090a327244cf828f10e516d67b688508a1f143c2da4f77890e0d1c1bf494d929a255414788469397332c6068c4919ae335401280eb037122de21c897a8877272c21d88b69eeb0d2c29f4f73850a25527b8c281050a21527a2c487068e3d127b7c46107a51a1e2b086869ecb192424e48519eca217c14688509edb0a44145829313193da618e832110d90ea621d807d0751103e241840e9ecb0a0c143884e8b3712d4257859a9ec70a241408864976711ec6e585cc8aeb0cb43088d3f085e2ecc05385749ec313742c54aa388fa2a8a107c063041e024250fc011143d3d7e23e83fa817b02f408881849ebb0b9c65d4011802e004407142fb98ba0bec60340f781ee15ce2b982a295cb037c13c41e983d22b94038816a9e3b11ec1fc4b6b89222daa331c47d067a02f43314af5869a2bd2773cc991dce3c742e54f5b891e1ae272ec1a31cba076a7acc3210b893cfe23e8dfc826b1a9409a80208ae314142b84f3b85c63c6a32cc3330cb13ce619f83169e3f07041194f038032004c07145758a3e096a1efc57507be0a8a713c1271c4d3c0629b8e690b953a361a883311d1931ae51582cd148115de1a48c6a87c30f842bb4efb81d6314a778c35501c23d6276dc4791da1002600b800901813b5e00b80c0980334ec36a8c009dab0c6c7534e9d8a6e175c74e43cd8b6e11ec1eb8443079a10a2768c2cb1a7a2a6a11cc1bf011a08e2767cd7515793b360d481ab04653b0601c80c09acf0d4c6b34ebd86a63aee19883649d5311e473748af824e22ba753c3491d353a9632586d51e113a8e2b5859689f713ec25c4ea186a6115a74ec47b1e5d3a6e166835a9aa30cb46a84e9789a60742749cd3b13a13a3611e8d730db218646004e8b8c2a1b4c6bc46178c2e35e2713c48f1c4d39be7378d5e9aa3184469f8d51055a352a6b9c32d08f2184469f8d7298030d3c6004e7b8af62e926b9c42f1ae61712738c04b1d41133e267858a9cdf1b442f48a9a8b8f11e419685c7085d39a612e82591cc3010c75b4e5f8032002c0604e5786f60dd41fc4e458086010415e4e3f86a2115a712c00f000a030a704c01b001a02fa08bc1c3022d2b8e246834f032527461a78ae2821b38944e882dd021a38226e8ce151ba12de65bc8a4093a32744712c10d1c4938ce6cf8d309c4b27941488a409c37176465d49d193a2197e197865e88d30cb46a88469085d29b60708a6c9c2f14ec06582789c1326c414789e496a314a45a84c6b98d617526ebc1ad035609da5e2c3df027d0ebe1d78dfc9737079413c4aff8b722bfa2a7c54f04f52cde19c8b9a902b0f5c73e84008cf319e42074811902220540104a278b1a10c24f7cb371c1127464f989d1144e043414589ee944f27440868b37142d27460f389d0943f01ac09f49d19bae043451389d1178a18543698f17143d382650b89ef850a27ba6f5c3531a8534d61a98d349bcb14142cb4ba5974a2b126ebc10d050a27926dbc3531ac9171e30a85c69ab7118c22a83fa85b336dc6038c9b040e32c2086c10d0a6e0b6269ecd5b06b526d66ff80051be50b6608683370b0e34f209ac1351c490b4e16982d913692c06031806704e9153e2a78e3f04e9269e4d38b0097b30cdc0e38bd89aa70cdc0e38daa85b30b6446742fb81ca311a0f3c5d70ce1043617d810d03ce0d44520445b88b62f9605d80a4957b0cb41864a6d8a9609e2457c58d1c4d14763528e2487eb0cb46a841e79c2e38240868305066e37940de82590abe02620bdcf150a3a12e2086ce1703ce386c71981ab1bae08f419b811d02f612bc281810d086e095c15b818483cf37ac70d82dd05be38cc6eb823d149e05ec28181e709fa36541fa80cb136222bc03d8a6d1aa522be5f288ae82f7375c70d82dd047a152c589410d821a05ec22a8abc9bd706746eb4d5394de303c6a9820d0566300a1fac3371bd60fd2720c59314952f961a78ae30c322f944954e339bae152c6bb4be5865a2f921fac3f5011d386e6b48dd79bae385e17d8a408b8f1b4c2e34e0985ba37926f8c0c104ad37760cd806b1a85047619b811d017a06126ebca0d1bae0b746ee4deb8072023a6f4ca79042e2a1a6f3c44f08a60f4a6f2cddd1419377e032813e8147028c6ff825c9bbb0a244d84dd785f6375a6edc5d919bd375e19b8361148136fe01c809083f707ec6124dbd80c6083c0474c8b80c6024c107c00701c507de0fb820f0406322a0fbcc0503ee300a6dbcdb7040a080c6074db7993e086c6024db5869a3c226d6c3ab077536ae01c82569b4b008c5468da38a3e2d8a6cec27b1cf609d26c7c0671c7d35fe11c823300ce07c2559c23d137914d629a8ab2937b0d544de4bd9817a095a5cdc0a715b12d5603e843f02ad2b6623e8ad883d739c40f58d9103d23cac0388e7295df39c46c881e9132f01c421642fb93e60bea0fdcc1b03f630e217dca4f17b208f419b82fb06420d245778259037a265c1698ece95df0c845aa42d3919e0b4c4d845318642170a268c59916950bee17d81131e6e134217dc2fb0a6126f62a58d9c91ff163431842fb86920a4c17d82c905c2) (ReplayFast.packedGroup 6 0x1fa14cc3ef058109060668f7483fb35d478b41e98b8a1b44324856e80ff01fc28541c78542132a03fc1c705ba07a42b08241086601fc22289f3093a1a2c30882991b2a07ac159885303fa328c43842b3865e157c03f82410866071c0f489f307c21274345861105321ecc34486d5088a123c5b0856108762d8c16c83bf02fa0e3c3a082b3057207241ec817a85b30b746ca81eb13e6123c1eb832f1bce3acc6fb8c911c2a252c47f8e2e838f142c0f4832f06c20c241838303048210cc03f855f088a27cc247849d0d16184414c8e9f038e0ec41f283e3058107a60f482df0a150a66062843b053107a60f4850a8533218c4198685111107a62b081e9046e2aec12083e100fe0cbc2eb836106863ea46f38d4d018a3e4c219811b02d6049c21d8d99108907a6285832f06c20c0c32f85d70ac209041f0843313e6046c7c981e905b20a6442948b39e2e219232bc0cd17590a664a5849d0d160a64066834b11c10a6648885ed141d09062ac829902e20a641208b510ac22aec19b8361060a197c03f855f04b236c432b88b311ae2bbc16c46578492268c6c58e748533156403f82990ac227cc1f084590abe2d4416f865702aa235c21d848f08520f4c70a8cfa8caf30346308cd919aa332c61780e904da0e7c04d8656953f39b411a429984820a6416f8fc4934730346308cd9193a268c54f42998ac2090403f8b5106ae0b741ae8d8b05320554459843b19222aa415c82531f750a666068c6119aa3274074829896a33f1412042fb891e10a2120c24102e20bea22cc4591edd2b6628484b89397121c7a349bf8d16126a21dcbf717f603ac61d42fb848201fc4f9855f018a32dc2ec8f93065e0d841a1843b02aa0bec242849b0d121b542d585d28877335c624843b049e218a4ccc3fd07f6162472648f988fe3cdc15d88f8887726645ff80eb187909062ac850b05be27cc16e807f0abe15840628f6d0482362c4e588d7091e0f5c7828e85084d090613c8c910876303463080e910a505ee25c824102f52536614894d1869268e6878c350402307a1f0c07f09260f846f585d89333039c0748bf8932b0ca40c04991890a174a47cc33b0ba1221e4cf86da888f111c24d4875890a3c42433c99905222172412c9911e9623e23d9c1a91a291c4e19b825917160972224c47f0ba101fe2ac807e87930d246e2407f8792157c03f89f31f7d01fe1e4807f0abe37a422485d913e626d474f43c9889201fc1e4855f0ac20f1c1e18cb70bb2197c38947af88e211bc4df4713996e176419780cb17060ce41b08303060e0c243d782c107c605c450f8f9f0e251ebe08d83e5143e3e7c4e54713893a1a243458d3b0c2234fc38946e5865a27c2224c07f1a6a142a19cc33915b1071e06081c71dea391203fc0cb00fe27cc28585d705be0b741e4855f0ac20f1c7c986e50866111424e86890d1634ec3088d3f0e263efc50f8e2f0b1a1122389cf931f5a2d447a089d112a51b964f98f6d1f22235c4598bc51921055621c81548a1717641f0c55f196d055621e882481c311cc237883880ff038403f82df05c217646f485b480ff27cc06b80e1092605e4164855f0ac20f1c1e18cb70bb20cbc1ae82dd03363cac093886710ea10cc22284230a161d041f0849d0d161a34308860d0e261b84372888700fe05523a0c25b1bee0964020831307c63bda1f0c1c907c11c4e3a082890e261ddc03e81548e831ebc3a08abd0f65219e65b89f310ea10cc24e868b0c2234fc4338bdd134626544cc8abd11e5268e4d18fae97bb0a3c14489c690eb27cc7b68f8f185d0f8619b80d702f206a40e382b3057204f43528bdd095a0f82433c83310c63edc42c8fb7050221da21dc8b3087610e4433828110e93f162ec8de98a6e32da10acde9042a08645c64fc38bd627427e0c48509353efe19b80d9047a3ad412c8043018134862cb84309a370c7c0c14945928a346c1cc8d209f23272c04f8c2e9a2b06b412c4c2f939639d402280c0929b0e5c6174945873e0e9468a483f929a20fc1498f90907f251441f4fbd89b214e27ddc2b5167216b45a14fb99f72241c14589029f730a4414289129f5b3ebc7d64fb78d0a3ed6308868b09393ece21c89369f6310e448a4faf924e3c5c49648e1893a14fc345894f0bda23827d6c9d111c52d464e88fa293470a144d48b5113452f16247806d164207ac213842d01c22f12687c1ff0432343a21dc289051e10ea7d5c2dd0bb13ea61a88d908893121422487951f4f0d344af4fa5890a11221f0c3e109713e5e7828e6d084d3ace15b8f9687b70f6c7594fa39f4621027c6c1a91f193e8e414868510953e8605788e28323121c2f581909f3f3c1446b46e79f3a1bac14186e69f3b0a44145877c9f37255434288e89f2f36c47cb4f99895612cc29c4ee389b23b8a759c29f1d653e5e15c8400953f013c0748a9e9edb0adc7b64f958b120afa7c9c47108e611bc49f4f9190820a344a643eb88e211bc44f4007800e001407143e387d60f8a7c7cc9111653e360d582309def0cdc77b4f8b92de0b544a54f89890e364a5fbc0e901ce2fda73acccb181a335c66c8cd5197e13b41cf8aa50976086473a4f87863e0c74190890c9f0b01a47c1c03d012536662438d9903253e0605880ad11d92b7e01e8bce856b0ad456f4f7f93be22147a58924916710f421c88b29efb)) (q (ReplayFast.packedGroup 6 0x141c2ca441d8b72141215cc5a116f905f60be8b22845716e46f2417d883a1a7c6a380f5162a0ae411581f317c22a442d085ad15262a0c2dc817d1ae22a047578a8e883b03d458a82b90b6e107453e8a951f561ba220ec0f5057208ac20e8a910b5a2a0c2dc85a115262fd41cb8a810a0b14146c24bf583e616e47318d71151d10765f08b14857308ac15c8bf5073e014c20e4bf5857218ac6c6822b162a2fd46d88be1185e30dc5d885ad174530f625f8c3697eb36c45fa4c3b979216845e54bf5962a2f8415c862b1b1a08ac6178bf5186f0e9471b4bf5973a2ec42d0817d17690ae6029822b03e60ae41d2839f1b622e7471583c5175d1ba63748b8f80960c4c1808b8e85732c542dc85b705722d0c1158db100a630dc3508d8d185e07cc71585a11c6e2fd261bcc2f03e613a42884bf58b722ed46b88bae97c316e42db82b985723d82115cb1504562ce25c7cedd19b6097258acb151672144c0d484d309f62e3c2dd85b91a1e12e45f08bef8ac22f325f0cbe107321f625f0c56117712e3e58a80f5162e2a1a5c4c5b90b2d2c5e2b08a9489f716ec2dc837709f52c5607a850d046d2c462dd8467062a117422a8bb5173a0ddc2b84b0f89fe2a3a581c5b315052bc62d08d2b07de2e52574c3a51d951f861cf83a517391a765e8839f1505137e2c98a0a83b32ee41cc8a9483a7164c3f040f583e616e410f822901ea076434e8ae91bca074c22e8463085212b20edcb8907362e1a0e9c03d06020c3c70f8af109be0fbc1f882c103a6387c57883f107de34541898301095a10145818b8f0a3e076a581c5af16fa2c0c7088b1895e334545788397161e2da45c285af095a2ec42028e1115f70fcc57b4af19a2a2e1c5b68b11095a10147088afb0b5e0fcc5e44ae983b208a459385a916892b1e5cc85a917e91a7601e8eb904522b1c72d81d90d3a2b1c1148e5b18760762563c0f5084a076225ec4bd16611a765f78b888b3f167c1cb839b1745167e5dd83a1173912f61cd8b34884b2cc41cb8db11659076e726825c83b308b459c40f5845a03d40ed81d9177d076e07a822d1a46087c7478b7283b303d411681f31a46351c10f8b7303b22c542dc81db15c2016453881df09c234f45f041db845a087c07a81f31a46351c5b983d117be13bc13581da83b301747038e2b177e076461b8bde81eb348c6a381f301ea10943c284e91c262b1c70381db162209ac1e88b16884b087c59140f583e6087c11484bd0d42363421284e109d203d468a44258452348c6a385b90d3a2bc43c28ae91a9237540f98d471c5610942dc8c3d0b3e13fc6e78bc6987b1014211838b0b662eea212c5b9172613fc2cf8405084a0e2c5c34ae983e6348c6a38e2b1baa077c5748bed07a2373c5e54af18d3a087c6918dd515e20e245b64af1843e08a45b28e5b187903d610f83770b7616e422a84630352343c25c8b6909ba2df46828af101ea10841fc469d8b721a7469a8d498a0a34f6212859e9a6b087c69a469d843e08a434e8c8d187a01842d48bca9a6b2cc40308b22991b2e1c0308b648d3b087c1148d231a8e1a74646878515d216a4569469d843e07cc6918d470d3a076c591469d843e1a745bf826b07a22fb234ec2290d3a34ae2d485a717111a76210815f0d39348e34f8229043e08b40f984bd1671343e2dd85b903520dd426f84b8986f09a41e88ae0897b16ec233831508ba11540d484bd06ee2fa426f8571186d2fa65f48b65170a13a46964be986ee16ec23385b9062a117422a81a917d215c425c85011a1e16a45da4d0f9cc616a45f64cfb97ce398c5d54be989b213745f484e90b5e2df25f4c6930b5e2fa225ec4bd19f634546878b8716ca0f2c67e8ad29a2b139c2748b6c9a1f1a4c6968bab0aa62ee267dc5bb0b7206a41ba84df097213fc61b4c8d96ca30f62d48b7e986f30dc61dc5b30b4e2e5a61bcc3717122e5c1f785a1172930de2d786cb8d962fbe2d48bd68d970fbc2d48bf0897b12f45c38bc71cc616bc2d98b9d17920fbc5dd44bd89ce12f45c9869317ce157c5f744bd89ce398c28884bd186e1b2c5b44c378d9630da5c7ca7f171d2f4e53f8bd2986f2d945be85b307de2dba61acc3515b62b442ee8ae6986b37546a3878516f638d45b64c2f897e12f45d84c2989ea07d45388d49028d307e0338223012530361268dd297ff019c01e821f01252fe6199818497ef13dc28182348a630d242388530829300ac262838082070524077803502052f7615c8e60978300ac10d84e71c4634b25d6cbad178230ca5e2c3cb1a552f0668c83a31a452eb65d68c37073234725d6c395073a30b25c5c06104d638ac314c62905291a5e1da80310d2e39625c1cc8d193607e46034887910e3c425b5c487093637043184b61890a111a5a8c43d09392bbe1a98b6a95870cdc0de8ac28a630c842b78fa50d161a5469f86510a622aee2d2835a8a370a842a2851a95530d6c7b2864e934712741b48ea691fb0d3c78448e186363a6a46bc483086a12622a6c34d1f4909ce02a827287b70c7c1ed410b82162f02188c3251ead09162a6824485ff0c44011851f05fe09723a0c4e91d5510de6eb84368dcb12347a142d9863e0b62285c4851b861262265c32b0b850f86194818287b70ca437243d983563a0a183c68513bd0b6669e8182821304241ed42b388e611bc47e407f8ab2) (q (ReplayFast.packedGroup 6 0x362c53b4149809a086473186a11b1a05220e5c04d0a1a0854731869f0d5e03d4271805f0a32020c0e5854104c609ac55b8a768397020c026805f1cc603d442b80e90d3e1abc271851906260c242a083c71b4e09ac55b8ad081eb017c29d84bb008e01345ce8697155e03d473186a10d3e36340e581491501072e02f84bb009a020c595806300ce30d207ac047042e080410c8b8716da072c540405f808e017c07a8bc2839739e41b38c3a829b16845e440f58abe2f3202fc04d010616ec2dc81a906ee053402f8ba717b6073c26c8ab501ea12e40188b7309c214045ef826b03963e1454341cb83fe03ac0298ec280bf0f1404183130612017c044807584022c8a02fc1cb00ea076402f8be683b301340418e630d42363402f81d9005600c45458a651571076625f804d0701072e02381a9175613641108b1080eb0ddc02685bb08ce0c5422e8455035201d467d8e6309b203d42b88be917da2f840e540758d3e351c0d4807517ce136407a8b7b0f0a0f1c57340758d3e351c03a808306260c24044cda7156d01d6041831306020c2413b80750abe09745bb8a6504d6050c5454075809a020c102405f8b7616dc7de4047808e10cc0ec80470866115423183f8808f095402f804700ea011c04240758b5e2e6202fc0751672017c25f84bb1756157c5dc405f81121a8434f8d8d04a22d0c6ea81db009a020c0d484dd00be0a645da8dd50b7616e43bb84b90a0e373c5b44299809a0e040008e6a811309442738047009a0224288805f81063b4c273804703b6013410b8b97170a2bcc01a83810caa375414c8869152a2c2c202805f07150a662738387009a3234723838a8113013473b8b94808f0224023427f8b721ad2044cbe108aa118c2008083056e059c174404783b6013404185b917462f5c5f08bd501122bf46728046811316e435a808916dd076e0ed807516722f8436441db80ea076c6958bd083b7076c12ac0751671076e13f807504aa16a40ed84bf009a156410a8b930bba2ffc5b2425589e201340418d2d0d3e375433f85a9161609545528a7884ff01d41108ba684ab00f471041db8b1a076c5f08ac6808f011c763425183b22f520edcbe30b422fca0ecc0831da6356a03ac07503b2020c2698557009a16ec18985b9061206a42b081db0eee12e427e8277040b067c5c041db8ac2076c27e81ff170107662ab8b40833f09ac4d04075962e0e1c041846708ba155c56f83d2809b01d40cf8db1009a15840ec41db81063afa026c04d17de067e0cf8b3883871f84540839714f9067e026842480eb0134041803d00ea070c74b8e7103b62efc2cf809700ce01945b6806315b6119c22e830902d2067c5c341db8106070c738803d1d2e01d40318067012e2cb4184831304ea0e5c1ca8ae116e62f44134816904a1070e041809700ea018c22e8015009a16ec23385b90352070c0ed8bbf09a6095425c41db80ea0194026806716da018c56d808308ce1174184819f170e05a40ed419f833e0814429894b019a26742a583d2838701d40a282a50612018c03380830626070c1cd839704fe0b2414c82051c0e18bc429864304ea0b6c145899c85330c041878b6f16d2059414c427f86020c3c0ed816902ca0a645c241db809a115423181db06ce2be20e1c07500c61174026846703862ce412ac4f707a509465b98a971719070e184831300ea018c0338275002a020c2dd85b9035212e40e48d650b6901d60418f82809b013403a81c2809b01340a682511b622e9a128c04d074e09440418b8f0f0109462dc8ba3044214145da42218b5216845c28be11761072e2d08bea838701346d88a7c814b2a0c1f785a1152101360d485b90b760ddc02684b90a02117422a8467062a15c407a817d074a020c189830900ea29dc5498a8f071e0f1c13f8a6904de08042c989a480eb020c7c2404d82fa0e841d284dd09b212fc1b683c7014a013403a806914ee2a0c5458a9114d213a41e28a8f0a3209bc0e1841d1525070e0d18567094618cc0f040a589ba0df422a84630d5612941c983c709ba13640528a831522107c2d08a92814b0ddc041831308ce0c040d48a65012a029412e80210212072a0becb39029b06a426984fa8107020c0be821d044206a407a84dd16722d0c2d78b268107020c59840f58b7616e41bb8ad8810705f410e822101ea020c5438a791606020c07a814d14fa070c0be8221150e139c10e8a7903e616e42db85af15223d8415d8e1914d505360be821d06020c3c0a641c382fa088407a8083150e0874180830f072e0e6c53e8a83029b0fbc1f882c10dd1020e041817d04422ce2042c30106120d842cc408382fa020c6878507010a16bc2d986ca810b05f40418d0f0a0e08745788b9681070e7c273805502fa08740f98251010a2e145ca8255038606f4696802b0d4617cc04180eb01d22a9c2ce8ad2810b09440be81f3010a09cc1c48bd50cca053458c85a917e2108c54a4665873e01545e0438980aa05f40f9825505760e2457485ef0beb363461e438984e6053c0a68afd15d621a42d48b0484ab16e42db8f60810b09445d8808502a6053c57d8ba2810b09445d8839f09ce01540f983890cce19942fa86a3010a3b7c349802715562eac57b82bb04a909460be821d04a216bc5c2425183e60e7c273805504a22c5254ac5b915292c562738d2c952b) (ReplayFast.packedGroup 6 0x141c00f801508660ddc38d871106363dac102864a803f178c00ac01b003e00343a8801507da006c00f800d0ea200544018471093a1a2c69f8d790f7a0dd41bd847d0801005600d801f090a00542058498802b003400d801f0ea20054116401f801a1d2c29880790e6e0b5c24e89f3003d01e61878569093a007e1a486950ca20d6c18d87b6802b1a2469d848f09261192006c4730b96006c0bf800d093a1a2c3088f41002a007c39185c71a5e14e42b4401f80360c442e4878d1bd21ef200ac17f0036003400a84af0b92200a006c433001a10f4257400d803e003412880790b0e04922f1c01b087a1c8a2e5c01b0df21b8421e85c985ae171e239856f06d215c2187c121061d16a618d85a8840b34ec36a849f040a3c42232c01b0e461d9423287f68b530b2c1ad459b9e8a09b42854571863e03c22b4c56900360b5c16887bc8ad3006c39182cd0e3513c6344849c883710f426c440786a235da00dc01b0836101c1f684f0880f1f9c00d841b080e1fac24284950d1634fc6bc89f30f6d106e3a580150fd5006e74e801b0e96006c20d453981f60c3a292c64916a111961a78464803711f4199801b1619084e2c98b6a83f307ec0fc82131a2508263628209041a07d4686441b8fce1494242841a8a4b38242eb86f30a423d9c6294521815a314a20dc473002a3d1c20d450d82d205742164507887a1f9a282c43d093114062428f4a89a70c4c26944fd9ade3c5a27dc20b03ea083461044f79de63aea278c433098d13667da831089ab30b461983971871134e0008258899b0ca4127818289930004189830104b1131e23e8e56898b0ccc1b044af8e6e005438644a38cde1a3a225c3f319bd10060908400884b0da41ad441b8e163d343d1440b88de1fca204cef90d15101e238846f10310fe621e84350e590fb625484b513e6162a1ecc33f0a6e172a1dac33f1dfd0bc6166857b064235e432086d305e22b521d9c53919d50e8e2eb83898a6e3cba1c1c53715610e066a78f6a86f30b7404c42b786920ada1b5c37506f63d7a18ac34103190c3e1ba837b0b0e11ec20042db995a301c1cf8cb085770e6460742b786363a9475342ad8b2635b431842999a0207fc60c425585be0262128c37506f611ec1fd422d8b6e05dc23f8d54842b06f41614205824e163421641f783ee2e0a018c0310fb1051e1a98ed880bf0d4435f4031806208141cd805f028e0dd42b08cc0840b0dd402f83771979017e018839507420ddc02f8ccc828f00c41bb837519a60e5466440ab898e3032041c24b0b8d00c612a8083006208141168d0701560a640308255010608540f983751a3a34a40a382510c3e31bc6a38e2b17890a6612a8031010608141138d1084ab15841024147849a051a128c24d185108161028cd48443113c6984215840a15742af8d26840b02ac1cb8375197d02ae1bb8cca81070ddc66584af0952145c1ba8cd5072e32fa018c37506ee00c404185611759020e4a2839d074e0e8c68b403181561584018808281570dd41bb8bac80630ddc1ba8031072a0e6c615408386ee0dd44a6407986ea0dec78e4031984e0e84618401580f20ddc1ba805f006232f4660839f0736302465f8083093a1a2c69f8d4b002a05a42d78caa802b00540068090810702ac018837506ee32f403c805f19820e6c65f839f181205fc2de82a5040a31cc07f80830e6205a46554205803e00340b2812481070a9425484b506ea0ab42c58cc4806301e402f801501060e641ca839719aa303c1028cb10062029c2178e310c22185463b868b0da612746a582ad015500c603c8083072e017c1ca8cd50732303c1028cb119d2007c00a800d0036312c01882151c623ae40488c77190a051407782511aa2196c11042518d16127440842219a7e352c2648382842b0ed42af8ce0840b00540068204810701e402f8377002a003466683a50742302c6658083195a08160b48090810701e41bb805f199a0e846658b3106ea0fb41bc808307c616a4668841b0b35020e03c837700be020c666405f86ee017c2b08cd280bf08141cc8561182612a425785170aba07cc117822d044e155c6778cbb193232a467984c5006e0184356805e840b0dd42b08cc883fb07f434241d9834a069c17b41d78896126a078c34906b502ae382810d0f9501e6404807908f207643458fc0812b15e407d80da80f30cb4219880500f21bec18686110d16133440440798866201410286df08f205cc1b5801f002a00341ba801b100e202424c868b0c2234fc1fa842f0d0a352c56e80fb005a029c1d980ab0f1e15e428f83b50a4a148431e856901e2178c335800308861c9c54d87c115863ad43bb83d9012a01e40eb8c1c840b121440441db97fa2b720eccd3f0c220dd46a58acf07e9073e0338e528103039404041cb898214420bec3331dd90526199868081eb13542e48e0481130224641840b19a102262048407190d020e2d78cce80bf09341048dd2809b0cb46ae8adc800336c4000404782d20252000c001008e01345df804717dd01360be8001800201341e28b40809b011c5984001810603d47c280f509c6017c25d804d01060c4c184800114fa0864288869f1a8e05240448b68829309ac0a1400181ea017c25d804d01061a5c0e5814914ce2f7454880011b1a1a8473180750b4209fc5494001809a020c71480010d36))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc1ff8e3d19210c3e25584b70b16002c0d480190a0d0a663c38083035a06bc18b81a9049a2c72104c00b003a058c09241f78f0e0d840fb81a9035608240f984b10956145a0fbc083095612dc0d48319065e0ccc14c835f0e721dc423c858b09fe357c18781f686bf12dc76684cf001606a400c835f0e8a16e4283c0bf03ed0d7e23c835f0f921efc21c8485049e12646c4842e86bf002c0d48019017e07dc2cf80ad0a490a663ab880b103a10e42428f4b0e0d07de127824d18a9050604181f70a0e0264199832f02820d7c25581ab096e06a42c582990eda0934685435f835606a428e84ff049a306c0ff8d02828312ac005801d096e06a40a08ded0b160d7c28e824d19310d7e0d48d0b06be3202283c1f706c90d7e126850683ef020c0d681af03ee0c5c0fb8361035206ac53a81770956002c00e84b7163a09343b68d37028237b428e858b0a0e31ea0fbc35f0aa206a40d581f68aa30d7c7c6877b0eda14a43bc430f814e1b442f481828557080460b42998afe0a62041c0231ac60cbc04181ab035a06a464882ab0f060c3c6498551050209dc3d2430f8f0606a40d58c91001606b400e81f504960a046508c450f4a154418742ab835206ac64884ab035a12dc2c582ab0af614740d98c930aa20a0413b87b0855706ac0d48ca503ea3252041c333065e12ac25b81a905561ce43b8877b0eda162c2bd8083192905060d581a902810aae199800b003202fc1978f990b923b3425b81a9189a32cc64984e5099e1e0c1558cea8b930ccc197800b003a06a41718ded189a31e427285068b7315ec3ab45a1835a06bc19887b3150a0c5a2cfc7070af61bb22bfc20b03ea308a2b4c331001606b40d480191be115161928ed08a7305dc2db83411ac5149662182ab188d14763c1857b0f3d146e38c857b0e65141e3c1871501fe1cea27fc7710af61dea072c0e518251396127824b1925134e2c38d40898f09ec6eb80d4801f003c00280c0897b2b340c944b9843e363a25ac477015e0b62257c5250c9d12a61a78d9889271a2428244818926119e6a18ddd06211196239856e88bf121c32b445d8a3e36b222ac34906363b6a21bc3491f49003604f80410019108e6a182f91be910762c38815196d106602c8e2a8103013c22f4025809e0094040400d801a3512205c00d0a3510060068aee82f700340bd43fd801a2eca09ac00d02690986006826087f7003428e43f9801a2afa1f6c00d17510dee00686a481ab003406a4377801a2d321b5c00d16cd0c460068680861f003421b4301801a3c5215cc00d0a8904f6006813c8233003408c427f801a15fa115c00d1b2d07a60068dee838700346e5419f801a12e2010c00d0041052623881e8810b00340a44075969601d4042414d9b660842052c5b908aa16dc231858b09b60fea03ac3ed061e2d2c000814d014a01dc11a81c30ab201d4189830904ee067a0e1c39f074a070c2ac855f16620c4c184827700ea1074115827f16fd08ae11583c706ed08ae0008313060209644c6837b163d070e1d38b34814b02945a5830f029a0f140e18313061209dc03a8001060229dc11a8a8f04d6157c12c836b1319070e5a5814d0b7211742db846300d208ac0e1815d02d210ac1c98599094a0ae416f858a857308ac6ec41c3878a0f1c0348dbf00022c8c54e8b1f15960ddc01840a5814a2d145a581c3029a01d4598839b0ab20e5c18785b90b2e12b425282b908461a742cf806502ba00fc04842b986260c2413b845d08c6066c214855f0b320d5c15c816916822c8c0308b8b1c560c443168e4d0d66083c5d586bd15ad0ae653b8a8f06d62e2a052cb4b0386102c0a68d1500ea00041898309014a0ae41fc8b5709820ff42ac855f04ee2f1c5e1851904d61dfc2c78e5c87fb00045ab824d0abe2f0a1fcc58d16961174231839b07f20ff40b4840087fb00045ac824d07f9102e180855f09a510062af8445062210c40328dbe87fb2f4c2cf43f9872e2d2c0a682b900ea168425e85590b320d5c5c58beb07de2eba15ccb6d07360e5c5b7827f96d20fbc15c41c3829a070c5988b23029a01d472841c38002070c53b8a7315262a042608b890bba2c3a0e1c001168a2c8c0e184c1097e12ec5a98a7f16bd070e5988b890bba13fc5a0414d87fa053453740a5814a2a020a6c3f907fa09fc0a681c287f30c4c1848da71b21070e13f81c3080a2d1459883f9081a2c1c0b0844483870ff4200827f00022c7c5a28b3109ca072c7168418829b0e9c1cf81c317762f2c1f7814c814b070c1cd80a488030004106821914e50ff613f8223012e05a41fccb450b4e2cd21f6c30f1671067e591819f16810dee1268b3c86ef119c22e845508c609a45db437589ce072a1b5c00114e60934545431180020dac1888b5e86d709341258ab88623093c550430f8ac22d2a018c0e70061094618f84731396060a116c18d07f60ff4102c0451e19074e006825d04b2027c6d4407986160bf415e4031841a092c35b4015802a303c0ff8c9e802b08641008c04801b005400684430061006e18d89a2802b074c00d8015086a1f9a00ac7e7002a1214788801f9eca1b6a00dc7e7002a0d2440384391f4a1f9c237880e802b006c3eb400d8fce003400a801f087a1c3200fc0150866131c00a8433003e04841b5401f802a12a425a83f90b1615a411684810922) (ReplayFast.packedGroup 6 0x6c663e8029194e3b241e38c5119a2054e12580331c9e304410580eb00aa0b1c1128cb903da053e0a9814f19ba0fc463e4151810e32e20a1ccdd07de021e2d78cf480c3056463e4029805230440308cd1010e331c7218ce7098207d41e28a7f19e233b4135824d0a320d6463387850c5618b43548daf0c72392c29580ab036e0a5423a803305e1021e043835918cd021e01b806119a200a4608806903ea06c40ea80590286314401c83c519e238ac3158daf015633b42ae8ce7010e054466e414380b2018466881f506ee3b92014c2d9198e00a40308cd1028609a21c3c69b06bd0b66029806119a207d416c8ce7070e38ac3c28cf107a2319a1c3c0290c5636bc2b280ab18a239f4676435980c20f1c6684269878e319a0a1c26900c233440fa8387015633b40a1855d19cd050e0fa84e9074a050c6a38358870f014c1bbc61f1a8e38ac1af42d980c233441e38c6703ea3b2462882d906bf0f1467842d989de1b5a030c1f500c20d7c16c837718220e641ce8cc719ba3b24628855719e238ac3158daf07de0f3c67a437786be13d403081f506ee331c01b83870c5636bc055855d19d90e1e7158a7119e20f2c63343779c860d7a1b5c3cb19e10b661c382d886bf339c1b5835f1d5a15921b5cce709ea07d40d881d5073e0e5c1cd8c11198e33741af803f010e1594031861f18ce351c538435f99ce06c40ea8c5106be0e7c1cb839b1822331c66e8039010e003c712847d067a0fc4698435989820d621afc4c109ea07d474783598d3e1442193c78518cd0c4e313865d1d310b6616c8cd0811310b404489b885b307d46dc42bf8b5e32e215ac5b319710ace1a0844885571a2424d42a788de1ebc1598d33116a0d1c79b8121135612bc2d442778886134a13ac47b0839099e2428f12839f088c0e741af860a06ba132c2010e81097e24783cc82f70fe40bd400180020ad208bc2e1022d06be189836a812b11bc4d6408f9dfa01ee34486d511f9017e2128498809b0cfc2b440138f0e017c00983310f661e9c0d5807b06a63c0c02685530c790136654826918d1004e02f8787035a06a400987b304b6184c19f833d014e1ed404787ff009a1d3a047c7b5014e023c14583450e8e1c1c23c82cd05b1023e3a387b1009b11e4745842e8027017c3c387d3009a0be41a181a90a3e06ac00580130a6e023c3d887ad0dd60c8423a85c505261b4c3b7865106b60b2411882cd012214e43d2408f8356002c00981a905160a1c38386ff0dc60c8423a85c50da619441ad82c90462024416685390dd9013628f81af035a008c04a808f051601ec383833d0099023e0d781ad004602543d68075011e0c5c19e873e812b16dc79c404d868a1d1c18f81730a3e06ac0d48add009a1b1c36882c90bd202541fa87b5054e0aa4322826504ce340c2a98cfe811f1ec437580af03b501ee28f80231ac606ac5918b4b04d6154c2a8405f8f0e09dc02f807b0356002c0d681a9011e1ecc12d82f9067a37cc13a408f8dea097c3ff81ab035a06a428f87ef08ea023c12b8e5f05561b1c69d86d50a2e26f43b142ab835e06a42e285bf064e15e45a787b8811f097c3ff847506320cf42e28ecf0e9d01ee3c381ab080e168432d84c880bf09dc3c381ad035201ec0bf835f00be1ffc38f808f0c2a1b4c56e851f0c263aa43dc408f88f206b40d4842f1536029c6ab87b880bf06ac00581ad03520cc402f8df304ad01ee3c381ab00f6152c203407b84ee1e1c00580130e3e1bd43a7833d0f6601ec3ba8091035606a42ae823480f706ac005801303e601ec04782ab03ea13ec2ad8c24855706ac0d48c1b182a156c15542778f0e06ac32a827705920d641bb83890e8e0cf43d9851f0b720afc3638d3b0daa0b5c28b8ef10e1d16e616b873286ef09dc00581ad035200640bf85b9066e37c21afc1a9070509de13b817f06bd09de25884ab035606b425b81af0e8e05dc19e87b30b8209dc1bb865b8aa62d2a2e0c38906aa1d7c2e083210fd1195632a87868c87002c009801d00320b643218473102119566cd835f835206b472f825705f20d7a2e0c1ab0a490afe0d781a90b823d642bc8475057e0502292c5251ed518de31b89d08c7b328c31e464f80ba38ac7098ce28c8711dc16c43898de2097e1c487d30522097c1a087870ad314dc3d9425f871206a412f83830ad2190c14887d28c871cec3c987890c8311dc69c84851e8d15a63fc82910f310e0e19f838284bf397c12f83890ad20a147ce87a88ad31df4145878884bf06b40d4833f0a6e097a1c4c019071215a404143898bae0cd423f8389161916861a885a08c7b316c2f1c26b18c5172e03f810c8b930c9418645b985ae0b3438c457f82c20baa2a8c1ad035e2cfc5a08316812b0cdc0d781a9057e025415e4539835e06a45d045258c9634ec36a8516870311c419082cd070235e2127c4e5189a093c1268c428a3b092c556451793a2385c7944507933e193a27fc487087a133e238849886bf06ac0d68f0a862b11fc18a430f88e2132a041c0830f0e0a14378408381060d443d3429984da09ac63642098af61d6a0a0c57b0f85020e03a8082817312646c483e08107020c29c800b0032004c0d681af066a0c5c06380b88107050404181f78016004c0484083828207dc14c8333065e08243c38083096212ac0d584b7035205a4171858b061e)) (q (ReplayFast.packedGroup 6 0x396005817a81ab002c1fe40d3801604d2063c00b04c1030e00583fa817f002c1fc40b780160fb204ec00b06f5022600580d4810f002c188408380160c02040c00b05710186005813c80ab002c08c404f801609fa026c00b045500de00581c28043002c0cf401d8016008200cc05d03bd004e227819a801701540058013051a1f4a005c061009a020c00c80550356004c00586f5050a29b43d4400b80aa004c124800b035a007402786e70e0e02041aa8485098e14ec2ea86d91a7e00dc187404d80aa1fe40278700803301846be804d0016006406140838ee60184041808700c234cc0fb408793e634cc02a81ab03520b9c118408380c227cc0308055096212ac25b858b013a020c0438209011200941a483210b2a2ef428d86310dba1944564409d83561ffc3b487cd06360b3476a848d0a4a192c2bb87b11a7614ec65189d0810f015425584b70b16020c0448349010d02262bd87b8810f004c1958abb0c9a34fc78b8140810712cc25581a9192a004c126824907650186030805580aa020a030c0610ee61f4c3a38087009a1e1c04480bf009a027405b40bf8352157c27240b7801606a400c80bf18850276044804d00160064125824d013a02fc626409d8ab6190c1648ecc8113013400581a900323264009824b018e314a043c1a90bb21fa464c8013049609340ed406180aa0d24041806081030d2437a4061869e0d343b18ef10f5101561248012809f0a44009404b83f207ec68182071a1101262c98024808f049c513403793e6167a01acc6901ca314a018c1191b3d00be0f18ae4805323ac5d28984804b00bc0188ce7004a331c01483a518220e5c66880690742021c66e402f8062339c0128cc700520e94608839719a20f14678803500d200bc64b80370c5618b435486b319f2157c67685191cb23144595821f1c76329a01bc03119ce00946638029074a30441cb8cd1005e325c1e283a119ba00dc2108c870c9e329c28484b8806f00c46738025198e00a41cb8cd10d76329c1e38326805f011c65c8029004a331c0188ce7072e33441d08cdd074a30441b681a1006e01240af8165190e31f407782110552187c3128605020605fc1e38c67005e015c62885db0072026c060404980520094663803119ce0e5c66883a5182201a46df8c51005f00c46738025198e00a41cb8cd1078a33c425f802e808f00c46738025198e00a41d28c11072e33441e28cf100d20e8466e84bf02d236fc6288ee9192e00be017824b0c4618e44c98268805708840cd4029805230440128cc70062339c2fa802a806b00c467384e306bd00ae35086610bde00946638029182200ac0188ce70432398c0408cf118ce0f44668827300aa139c66e838b15d210140a2844480530094663803119ce00a46538067008e012401a86a11cc607bc6784035804a331c0258029194e019c0248e5518fa00d401884a119cd01260258029194e00c4673821f192e088c65c85af19ea01241f98c7c809700c46738029194e337402582230569012e66e804b008e00c4673804f01123ac415a40478062339c023820d192d011e0148ca700ce00c46738025007a085c0238cb906ce073c1ff404f8052329c033803119ce013c0308087841a011c01e8c9680c300a46538d8b0052329c10f8c97044632e402780670062339c0128cc7078a33c47188e63029a31f2027ccdd009e00a46538223197200c42d98ce6809f00a46c58ca6809700c46738025198e00e401e8c510a3a325a014c03119ce08040148cd1009633f4633404b8062339c0128cc7097e00a466885dd06d500a6025802918cd012e0128cc70062339c25f8059070d00a60348029192e00f40188ce7004a331c25f83d119e21a6c731805d0d42321c6c686c300c20242024c03119ce00946638313042100c62b08cf8804b009402480311b9a339a018c02507ee33d401885ad19b900c61f88025813a021c64b804b0062319c0128ce7009e0fbc67a8bcf04520afa023c1f3042e011a027c02519ce027466e8087192e013c1b380b6809f013c67340b78b5a33d204ecc11004a339c63e8027010e325c04e8ced016e33440dc80eb1dba314205bc03104d102760438c970096336a043c03118ce00946738c7d00660834043809d0d4236bc2b2867318a20924022859c813b3044673820d078e33441cf8374810f00a46538ce7041a00fc0438daf0d420f1c66880d31972088c5e74087841a15943398e1d18a100c66d88c970052329c0128ce7041a31f4019803104c609b4678809d19da02ac6d786a1010e304407480b6810f00946738de31972034c6688e81010d034e27381cb0736050a05bc02519ce36c464b820d18fa00cc05586270be600a46538081039a17e41d38c8719a21e4466e409d9b62325c0148ca7004a339c63e8033006209b4678850304c6135c1c280051b4100c604e8c1101d202dc6768e7d0062314205bc20d0156093414b409d8062314401f8029194e393460f84db02a1013e15a8cdc804b31f40d88c6702a633440128ca700520752012ce43182203a4013804f1b9a06dc0228c9718a2082c125809d004a034c1318ab7044a32e40a78a990c423b82012c09d004e17ec2fe85f71b5e17c405b81b501fe00920a9cc7d1d9231440f68ca71b62054c64b41ed805236c464b4047808e32e20d8c1b103ab325c0dbc04b1b99) (q (ReplayFast.packedGroup 6 0x1a9c1d683d50c8d0846242821112323d244e7421188e2121424d868b0c2208447a48abd13e90846142890a83c7292c52681e3041b121423881b50935078e0f18a3e8417054c52a420980de0cac1a7847109363714344868b0daa34fc31884cb0b8a159c27584c30a461a62103c251040b039c7bb4201865a0c3452a41f585223dc20f1c1e3149507be0868e7b1471078e44581f512ea0d440f188df0402228c19984c503de34ec36a8c010a2e090c4f9847d1e42013469842019d1a22f40fe88d883c708041a884c5066629344f9810f08fa3604698804103c634ec36a8c010a2e090c790801c84030d44100823d040a3a344944205890e250c2398c0109250806243892913c607ee21e8f4a83f335e449041f79ae61a2a0fac88b12ea07d446f88c315ea34ec344815311b107d6445897503ea222c4ba8a2515ea34ec344814314c107d60fa8d3b03c507d657a8a0a83df1a240a188d883db35e450241e38d1213fa08ec9e3050a282a069c6d511fd004e08e8d4d1e4a044c22880bb018e004c18180f901a506e605d81b883bf029c18a41c385ae017a0dbc64d029906d61b4814c83631a543288ed4825f192c34486c706b6133c2d88f7882030b3429240db95c62744037857b00ae3aa46af80db0da203bc08085e9025e10bc7338608835b168c6a5406f8fca1214037847306e60dc42c289be81ab0cd406a418d87ae3d6a09ec3dd16b504a62d185c280df1f940378748813f0e4417d406f813e01bc2198485025204f421e8735102e11bc7968801177a2a8c1eb837306e227cc6cd87cf1c0627741668e0b0ed605d42268f6a827b34cc037843d08721c92094c129087a10d4699872a825310d440d409f80de027c21a843d0e5604f4406409f813e1214238837306e206246cd8f3d177a0be418c80a70af23d3c2e186c70c8e05d40da409f80de10f404f40ff89220f5c23e81770332350c21180610612399204fc48508e20db41b983710e52054c344868b0c8e19b469f8b29168e0ee478b855f014e1c5c6d8825a80df01bc3a487e501fe04a404f871d090a11c41b983711d2a110c599409f825211c4242836d06e60dc40c681ad1d2a1264177868b1a7e170c5948b3313e636c458d83f1013e2bb4157875c835b121429884710dee1264347866906da0dbc1d487ec825311c42428128830b102424c413d88e2366c79e80a703621e5a094c4990d1634fc6bc81ac81ff01bc3ef87e50e9203fc09e800d0ec204a43ee413d8e9203fc0c2876b102e1f94094c46f031903fe07f87e5090a04f44008735102e11bc094413d81fe1f943a4813d03860d24242836d06e60dc40db846f092a1a2434586470cda0edc28f82b307ee0fcc5cf41b78e52127434a81b70ca216a43e2412985ae04a20e1c0ff027a03ec3f284850e921c843f881b70f760b44237836d06e60dc424a86890d16191c31f866d05de0bd41db81c3056104f679b874881ff077c3f2874900de03fc08a848506e60dc479b88010d823a1c3b5846d0279077e1ab874900de03fc08a8f3703b7110c6ed40ff9a66206a04fc49106da0dbc0a3835317f2027c0cd80ff008a32fc2108cbc83ab0c5423f8815056506de090827506290036248814706a635f479b800d033506b64f987c6831b0dcc1b88175090e3a520c2c491026901be3a4806f1a66061408a8f2d031a120c0db836d06e206b43f884951b921a2c3c5866d067a3cd41dc41ad89060dcc1b784cf02521a2434586751a7e103c2d28f78831b3cb408a8185036e1c0c40987fb08fa06340d685291b361e6a0d6c36d06e206b47ac418d814e02c40c6833d0f3506163848817022a207c237848306da0dc40ea84970d1619b41dc80b10f420cf40c241d5903e11bc241836d06e2029c0ea41b788e211d440941b186da0dc40d841b586da0dc43ac81b10ecd065e1aa8089032d01be037872f036a11bc394413d82ea3a52037c06f0e9104a61b98371093204a434482ef0c8d01be09e87e500de06dc3ea412986e60dc402f82f31d2901be1998df9025201bc3b3846f036901be093806f1cfd075624c84a3077101be042806f06da0dbc65e83f1199504f63f281db03aa0dbc1b984830822360c346849908e2077c09e876b03a6200209ec36f06e6120c2088d830d1a1264237876709060dbc1b984111b061a3424c846f0fe20d0409e41df8fca120c1b783730822360c34684130931076e1b78373090610446c1868d093211bc3a941d586de0dcc24184110cf618745714187809a061a0e9c333027b0d4c09e413586660d4c09a41b583a60bcc0da41d386e60dbc1b884890b2619da0e7cbbd1546081479e41cd9ea204dc1eb85e0839701a404841c38a3e15e415941b9820e034a0dbc349036b0dcc1b785931e12122433c41b19e2e14a40d6c6cf0cde0ef20d5c2d70ae106a61908f6a834334ec30d864b0db63dac2d58f10833f1244782400184a600020c5c18b1a3e0e64692418b874a0e7c68c417f9a761b5431b417b828605966c485c882bf06f46bf415388ea3f020a8c57d009a0204017414f995632c41cb8cac829b0d24190853108e20d6c2d585b11dde21d20a1c46f1f81050629b807f1e31049600e81250176062a018c33d1be9002e0058030827b002c240400d8016003209ac00b08cd046600581d2810b002c04241038016102a07fc00b0801) (ReplayFast.packedGroup 6 0xd1c47041d785ce065c65741b1890e0dfa0cbc1b1032d06e60748c0683630b5c16688c6832f23241688a28831705541f5848509321a543288885029a223a0a8c18b09a904e601d83148223163421b40ff88b20bea05dc6950ca2238200ec139003900c629b8d60803704446cd819713e60cf40a8846d08e211bc0188d3101760f5c0268391028210cc1f980ff003628da0cbcd9b022227cc0a8846f147905461a7833d07ae11f408786631a6204942478391028210cc7d28d990b1a049c7174141891e0bec70684268267126c098c18d0d1104460438d9b13e6044208ec07700fd04464b7811105ae10f4173833d08fa34c465d8caf0bb20fcc07f4111915a229c23781b11f8103fe29b82b281bb0c146ee81e8811312441aa8d43033604ec044401d82660072043c0ff067a037404340ff8cc603fa085cf4f060604dc08580c2820f020c74e802a820305ec4fa40fd890a3d2207cc02b0bae020a063c08308fe00ac1d18e3f023a222a05ec6110c9a3b52015ca4b147e222c063802b026203f410581d702861a2c14886111a36242a015ca3f018e00ac0418537067e222c088828b017a190450e402b9116054401580830a6e0acc12281010a96020c19f85371ac202ec159838309ba010c11e802b090a126c3448d3b0daa25d4600849f0a2e0c0c09381411d6e00bc0f2801d01ca041c2b680f882830e0c5ff814082030cfc29b8d610706010c23789871bd200dc75b8a3503ca0c6c0804151851628740a186890daa137c43a41319a66020a063c0c7147e065c44540c7947e04c40418537067e222c063811195663584053892904a225d2063c0fd02221a2c34a86110ca2031c0538d1b017904c60418537056628fc4458f371afa3d5407d80bb02620e0c47c8eb709ba0542098c131087a0b5c145849d0d1a18345aa8a1a82630a2c46141118286127421e88d8818f3b5414580c70262096a081cf37022206e46be40fd88e611bc49d408381062932063c0c713660a2c4d240c785260a2450a40bd92660a2c48c40838106222c05e80c7023a0d4407e89fb051e270417184c503de250207ec88b010602f4063811d1e5a03f2063c0bd0106222c06381031282078c511819d03f1078e19882891382359c4c58af5021a18646b58a388207031c05e83310106040c791819d090a07da081c0c7017a020c081888a826306f45024103820604c40898928826323bc0a989868227121c23889cb085e039c7e14103844a12b401284df051226ba063c0831e5a02f605e81031116031c525847112ea272c102842f1251031e08180c71115040e05e888b0262040c08981978522278a089c26314b61fd44f6897f090a0822081ca4b111628fc09880bd01060a4c4d78485069211c42a585d912ea040c24d8471067a1a243458d3b1a7e06547ac80cb0a3e09e43318ab10f56158a081c33d047a044c29a82e1037a2f646ac8103057904c644581f5042e02f4041888b032e0a2c1498a2312c62694238848709361a2c34a8d3f0ca23de40d48579059204c40f64197817a222c52d8a1512fe117c69d868914b625fc2438471093504c60898214817b222c05e81311566065c148890b13f6054c4fa419793da24cc0fe8a548263031c14589191446054c50e40c794b6080449940bd833a078a015c355047a0cf405e802b032e0224063845b1a8500ae09881070055078e041888b03ea078c1458d9b139d078e44581f503c6020a125c325030508c6062822b8416314a112c3311acd02f619e80bc83f32504746898a81fb11c41a88263033a121424d86890d16184469f80fd065e0b7c0fc8ac50bda25641858c0083f323bc4858755041103f623881f9158a03f20fbc47103f207dc24d4221847a15642af8b1304b212940e841f988e223bc7c481f8835b11c424d8d871e2d03361a68471019a06b422f42198cae38e47a641ad8f2a186429f8d3f0359082e10580b1015e242a105c9f5015a24ea0f1cd9b13d906de24385eb08bd054e55e86110d16054a037c06f08d1000e0378002836b01bc2ed40a980de19aa041c88b03c602a404181b514b62acc0db41b5810602a444581b5144506de14889fa836b0a2c52d40838152078c44581b70416078c0da808283af0a444fa41b591160a440da8ab313c506d6445828b143a06d40a940839116082c23880a903c6020c5598a5513da3c5c29480b10d9e1b44337864903ae0eea041c0a9142a082c041888b08e229540a9868b1a7e08646bc8a3084330d3452a815308e2371434785ff04da086459b80ec843301f4529420b83c6222c054820a84230ec45f2420b94ba0a2c5128ab3052227f2041c0a91116078c04181b791a60a2c0ce88c28107020c054888b03c6084410c819d04020a2c14989a508aa28140de8575036d080610086110d16082a10cc9330516067448c4211842206740fd821793da0a2c4e7421192660a4448540838152078c52e8943111611cc46f817906920a442a289fd14760cdc1458a2506aa08f429a8aff01020a4c6bb89c303ca06f40418ab08153078c0548a6303a62374445894108f204347378a38815302a40ce81e283f712140fd40a9949a078c44588cd03a602a207ecd7913b502a61088a0b049211c4242849b0d1634fc30886890daa0d346e285d30a7a24a40b98abd085e0fd46a58add015203f426185670a5a)))) (q (q (ReplayFast.packedGroup 6 0x35fc6c88e2e803f121400f86311f4e174a032cea31c0a144c0af406380ca01a47824059893a1a243458d3b0c2204fc12581ee80a7158411c401780160d7400b85d70abe15842ac8433093a1a2c00582dd05c6014c1e383c300b2018c1148dbf04b5016669f861100ea10cc02c8b631bfa11b423e83e91be608040df820b0aea247a02cc48f00ea0f5c546825b1bfa06fc6d8846d08fa02741008a1f041610c42c680c1157a247a029c433093a1a34306868f0bfe1a2c69f800b05ba0b8c164805300ee088c114825b014e36fc0768391001e328c6f38e87008603ec0ab88c51af222fa029c00b028e123c03a82dd05c607cc1988357049210ec5b180591bce0f4c1d88053043a021c73981f10d6a001425383850402043c53d8c0901d2317a087cc0301d23162060c54d1431021e092815b1d0d014e21d81f3049208d40df825301820c5c087857300a5016600581f306ae092420f8d9100a7009402c8bfb18b6014c043405981d2301402c8086827f24742178a2c81bb07a408c4073846a2fdc6d0401780160d7400b855f0ac20f5c171833100e603741e38a1f05f503762488ddd033604ec08c80dd037e0f1c12d84271b7e2a7a039c3d706620b8c0a3813f045201cc12d413f891e132421d8b63001e049408882fb085608d41c7859704a63922092ce15001e04fa04ec48f033604ec04e40f78b4e327a043c4f3010e2a2414a40879946178a00bc00b066205dc1ae82dd05c601d41eb847d0cc6043c0438d311bea04942b0848f013e005c73680f71bbe0c5c1298234827f3b5c09f41d7936a001c36641c980da018c11b41c7837e08ca049c23d1602024c01e8daa83170d3c0d8413d91f626dc0a989ba822336440f8842c81cb11c423788da81b3118c1ef8316808711c42378a208037145478f400b8036002c442401b8036010c06c86710016249452181531479037e23d82768017037c221800b00860364338818a81bf037c2c6801b001603840a740df81b2010c0128cdf01ca16242d18cf681b33f140214073807237da00bc3d7084e01cc6dd400b803607dc26880431bd23e4c2ec8b49040e002c2198443002e044424783d701b210c200bc1f51c2a04fc04880171826030477d40d9847a369c181813c8017152c66f829319e608f4247833703ae071c06c80df0e263c14669800b0d0615742768c7f199233a41ca8e18838f0f1c0eb40e5891e0f5c213838f038e039209ec48f066e0e3c1df83e507c604f416281c901c9081e00d80431bd207dc7c98215086615bc3448d3b0bb20d247d2858d0a16110c24783d7040e10c40fa8e15143e04fc0488017018210ea103c3c71b2231a4654826f03de081c4af42159bd21764242848f1f260f5c24d86890daa21d42c68427042a3644654421599be12141e4849b078e1a24634818d04de10e44b041f78086006c0ce81f708661274345861103f234e4102c28b141107e6145891083ef37a424883d70bb2337c7c9826119be0d2401284271b220f141e38ca919e631a41378fb10b5610e425a8a1883df239c22f891083db10e449c419f88e6081a0bfc47108e624d20a7c485110d04ce34480c988860632021c01b03da14dc23d833f0ba2160c2be80bf01ca010c00d81ed08f614dc19f85d10b0615f4072838f076a067c099849d0192158434485bd029e0634122847311d1053e22183ef05ce065c0a7897b02fe28420f6c1f70267067c06483d7086622dc099853708f60cfc2e885830afa03941c781408267067c00d80c9116e121c2198f930265067e00d81ef01c2067c064848509321a5432881ec83df006c0fc853708f60cfc2e885830afa039405f81ef008708f41c18d611cd2010c0f28df304f107be0fc847b076a006c0cf8537067e17442c1857d017e03941c78561093a1a2c69f861109c209240f7844307e60fbc1738197196231c46558293029e38620fcc19f03ef176466f8443042d07be66c8cd719aa146414584e30976150411286b10d523ccc295419f87ae067c29b833f08f617442c1857d01ca0e3c219848f084e1ad42c680bf003607bc0fb83831ac2093413c41ef88e611bc7d9419f8866006c0648f93033e121410a843911360e04424419f803603241eb848f033d075e11e824904f231a413d80e701d20be46298c13001e2cac5ff8227156232646748a7f155a33220cfcf930866066621c81f8819301d40cf819907ae123c2ec8217088604dc7058f050b1a127434483c70daa03241a18990833f01d40bc8ab307ae123c00d843303ae14dc23d833f0ba211ac2c1857d0762039405f838f084e067c73684f900c204dc1738197196207bc6568cb3196a326c25d85dc83af10cc134419982f20f5c247853708f611ac1e18199088604dc4284199891e075c102819884d317647c982171c1609862c681f7887207da128c439112109360218df2848b092466f8cd70ac2156466a8cd909c612ec28c852b0d4e1abc748854118c2153413583c7014616344cb8c9c844b280c69c890e842f0b9c0cb8cba842b04cc421420b94be24e42e48a32840b05e4247841707620f0c0308d4305f20c145ae825c8403080410283970575081666683a51815080665e8cc1073e30220fcc48509361a2435c88eb12d205ec4c141f7890a35ec22341f5801e01ac032803483df0b6c01f814e83db221443e884503c7) (q (ReplayFast.packedGroup 6 0x22244f081fb124d008602384f0803f007c0008021090a271c01b81ad087a231201bc0210002007c24289c71b92283a00fc001003e0554142843d1171007e02780750046123c0008021010e0ccc6f580371612114400f404f88de024c027807500020084237849d0d1634fc04a81b7050a2574799895107ae11f419c81211331025624e868b1a7e00040108094809f11bc027809382aa06dc04940758046123c0108075026a021e0008087050a24140a989e6810f000403c407580ea021a04ac88f1e2e218a03ac023066600040bb848f08fa34c4586807507620f92043c433009f12743458d3f0002008423780c5012a06dc027834d0a9a37142c68099013a314c08e8086813b02c47d040998a76032c6518d911ce6374421d40958002008403cc88f106607f4431403799be32742ac8036809f013c78b8078812710e421e88aa80f3238c4a8841b1149013e458896d09b223c201bc26b19b100860108037069a121401185d7066a11ec2e7852f01aa17342be851f1d3a079c2db846f09362d84344868b0b1a1844336804f0125008601185d700f20082027c5b70016001c1d5863507760fcc0ef40218046175c19a847b0b9a15f42e785330a5e00840f3804f0002127434586110d1216dc237854d0b1a024e247838f008e38bc049817906a604ec6fe82a30762091a049c0c51f46314c0578091850a238a027c0230bae013c03cc47f0e7a112c743404f893a1a2c33680230bae0cd4237800100f20314560847b002211742e74037887a10e446040078b6e002c1d8847b02ee001c1c78391006e013a023c6d51a76123c3728ae30c621184023407980f202bc058890280f318ec4174077863a0c844fc406d88c201b2018c33f006101ce000810680e30d1c25e406d88a608b2035c3a104c901a601981ba80cb0d142cd4059863a0162031c321063e24fa02cc43d0385014e239846f122d013e02681d480970284008403d88722352001c6050005008e025803d00020d24011885f10420c7401c404b807a000401180458506218a020c283120900f6011888480770c1c4924039887a0b5c5544023800200e400080228073277c1428a0680470a4414589c6802b00540e5401b81d6301a00bc34108fe3d546fa8dc70021005601c8138801705dc79f400180160004783800b0002005c00a854b0036365200ac0231b460bfa000c0010016005436084851e5a038422182ab031a211200fc48f1b223e5a00ac00b007a00ec00b83791d3a00040f58871111e11c40aa8015003e211201ec0171d7a002a00bc03b001601fc04b81bd05ba005c04880670ac208ca01dc00b1d3a0004447847102aa121424c868b1a7e21f4799888e803f14fc28580cb0531005e01d80791aa500561a68870800f16ec1d7400587860042000c00b000a3c1c00580050132001c16f8eeb00020cc41b28353060a00540c481d6802b31a407380e918a6304c532815d02d203fa003c00500160cc41b28353068600040038cf303d632a41358015019636f460981ff012a06c44a3401598d203a404b8c12800f002c002833106ca0d4c124835701320004679800718d207cc679820f182603ac62983c71bfe334c0368b8b1951001e0f9826d01d2304c117822319d232a4271862914e100061e58557000200140058017000e0f142aa80990662007c27b4007802e002c00281eb0a763aec00a8006802f00040028eeb001500062ab803d012e0f1401e800500160cc400b80991b4a14ec21d81eb05d2150c2a3855500822f7400083d900a5010612c8df70616010402282c5009e0544025813c80a70d0c7c98dc4807b155c0058005002e00f400780a706f2123c6d283c5078215546df84c900e6070405f83dd08d611b40a381251c5e10a42b5843307b2016201ec00b000a026421d8331045237ec12b40179b4a0f0403a8f3e800f0d0c04a8dc4800b002c0038da5002e001400dc3311e6235a4791823d06a20364247854b080e362c590843102c2109a002c3311e623c8c11e83510a9e00141104017800e002c6b483510662152c20380170126172c1744017843a157c55840118b6e11ec6fe40078016175c00580070036004419885cb0abe158401e80a3002e01b400a403d86a61b041748360803f00f416f850d03a2129c672401b800e002c247801b012e1b040f585d70abe15842ac801f07a6379c22c83b100a6005c648803d03a2007425384a51a41014e16f8d4d1d823a7a00fca651f0a096a00dc0070016051c2eb85cb0ac2005c0f58014802f12143d7849b0d1634fc00b8f33135206dc4a74017933606dc4a4401199161b0404b400780160cc400b836106a6001c2af85610392028a003c0110886007c008808b0016005c78d8007091e044400d8dbb00ca1a1a008c00b0662005c1b0801f000e123c1a9807700d238bc2c68011091e018a00fc00b002e001c247833106c20d4c04e855908c20efc73982fb0b1a0046219801e800f002c198801706c20d4c0298007002201ac2af80dc80a7123c0058331002e0d84181807100a600741d8809d02b23c3c005801706620d840388053091e00741d8809d1d720c1479380a704223c6c1a983d71f26066402c409d8ac2156411b8fa907a501c61b083531ba210ec2b08559046e04947d480711bce38ca043c49d0c0203b203bc091037e00e412d855b038e) (ReplayFast.packedGroup 6 0x174200fc925003e277a027c405009d00e61858039035d007e19484730301001e003806300b2036c041400780c6001c009807900ca079c043800108de06dc431846f091e06dc1a58487003e01d469d86d5032622bc31840758c1e1b1c342807480cb079c000808700ca1214048884102a62572048c1fd1e922132043cf2d003d01960488828800f001c0a2807900ca0d2c031800103ce3cb47c980870132227c37e80f10872226204cc4870cae186430880cd0131021e0db883880df0cac0544065802625ca031c02b018601bc03c800700c6035406f807308de06dc0628065087217644358c5280c7030c03780d5010e01cc003844300c601e41a58487031a0a0c09789f880df001c22180c3090e01e406a806f01c903f621c892e81e7000441a889703fa2192072c0e5126103c619684870a7e366424c8d89008503962438001112608644f540c38026030c07280871ef6005a072c08712f1035624580068187004c03c80011ee6211a054c23b0696121c0ba84991b323e9428581490d1216442c7853d0a4e191405480f305390256238847311e1021e06f800680f300f44ff406f82621a4201ec013007a257c238806f042601ca037c01300b200f4037895f090e11c4796807910be240c19689cd1e8e0c3203cc95f090e01e40fe8f4910ed01e6796895f090e06b448b406f807a11c400b8a068087015c0378180807b016450780df00f100b634486d50079000e01680028047103401240138046010c02c8013010e2802009c013010f1b0403c4013890a21cc509846f010e00040158435092a1a2434586d50c22004c78480951225021e242887313923d2424589128047008c0398001009d008e04380590046010c43f86c1111621841a68f2d1062164c06188830bae220406280b5095a315a061c8610d82222c06a888081430cd46b3408781420d4c22b80c300b2028436080831f26021a061c0a11e5a0162050c02300860a144eb4039838a3e52011c05900860394011835306c61b0401c80f880470394239834d00460004050802a804703c41a680e502e62194194823b018600ac6da86d91a7e0bdc14d85b505c2177c01188928187042409b8f4f01860c0c17c81170b6903c6072834d01e201cc07dc473014103c607284851e92277a072cdb7091620d4242893108de03c400080e5126503c6142890681cb10d47a98db48143164c5b04039886a11cc01c4087886a00e203cc4ad09be0092022ccb70abe19c2021c045008621bc14889c500e610d42c9843708de280a021c04300f201641ab827d01c2037c043407980860114106887a80a713340504043808a010c072807300b209f4029807881cb039413e805881cb0d5c7dc82910c822732021c04501ca01cc21a83490b26010c7d240e58522274c238801713a50116145804501ca0164078810305062182078c0e10506218403c807281db11bc03c40e5808a0a2c1068882808b0a2c0728059008a0d5c000802b090609f407080eb09321a2436a826681d70d5c21a802a81cb27cc145888f01c2005a06ec02518ea169c63b40a388f6028a06dc5d704a9034e2568e410049008606980208007000c08240d9834a069c32240d589fa3c22060c2fd04862c3205fc61715e9029e23b8d1a81470cfc2e88cb71cd101be077806e814311c47ac409993f23d0444f409585da0c32049c30b05fa0b02043c02b00f3164c0a7407790ca1a1441a405980b2001c02780c680eb3c5c41e405980b2001c0274059800e222c07c80730461013e2568048807b36d44af40398b261532003c007003e232a00bc32106921214298814d025e193436a8d3f025221d2003c007000200f40bb801f002e000403b83490071001e003801f147900f600f800700b2121428286950ca228f40d589268077357c3638d3b01b5001e242803d000e19640274007807a001c0be8007003e38fc01d88ad104e228408988da8077001c01e8eed065e38fc7c98001018a314c00f88890076039c0c5405988e6249a01ec03d092204d4242804f8002007c44489e11e92249a01ec01f0bae1214000800704c625cc52487db0412278201dc8ed083625aa00fc007033a00ec00f88a88077007c01d80011172232414888228077007c0038e3f0002121c45c81ad11a100de2a48b9a804722cc44b40218daa34ec5718517024e2e4200fc143000211bc00f8021004625bc14889528047211c242884106920162010c007003e38fc0008485006d007e00f81770002005c01085d90046007a010c01f0666001c1a886891802090c000847d1619007e0a18001000e1a2c3088021003e121471f803680430004010868900020314003835118020bf41b08d3b0daa145c1388e3f000201e421d8223012d00de4a981ad12f1008e4f98216803f3e6c16b801e80431a2c308843d00760b5c243846f09321a2c34a86110ca200ec2b880f1063a241200fc43d090a11bc24c868b0d2a18443288f9b06920d6c2e3831d11c500361d5800a800f007c504801f004600dc239803d01ca209c450800d07ae22b400380210866050201ec43d003e2224010c023003e000401b803d050a11c44fc8007001a00844ab403d88e600041428908806f007c0008037104e008c01e88bb01fa013c45040378046007c01b8889087a013e242848f09321a2469d8657026a25ca01bc01f0002))) (q (ReplayFast.packedGroup 6 0x6dc10440138052005c0018013005a11bc243850703c6000c4ea402d93b20e044fc4029802e007c4a94017802e121c016846f000600dc148887c802f007c0148291002d00a60148007068216dc0bb848f022a110c5de8aa300da0f9a016c029000e007c0018013005a121c5de8aa31c0600d41488381110100d618e8a37059a389c038402d8522212a014c291000600ac014807b005a0adc440402d88de235a014c01f01da212a00bc20d1099004e6998007802e032c009802d003e00a4239803d00ca00d4003403d9d26183a01acf4100c900b60098017003e23a406589d11a761a240a18930804335e44c44017803e000c009802108e600b44aa886513d6275c2438016805b007c00980210052121c7a4848708e63d1c03240298006259c423817b12f90086009801f106a241c47480c5126211bc0db80b11226314c2af855904f210ec5ff824e8027007c00180290026067c148895702f62542009c02908e600b4001801310c2008401a4013805a121c01484730006004c01bc0210935004e2438012805b007c0018843017a3e8a014c83305222412011c8e512a225ac0fe896c80430d1c05d401f809e007c79686c1018a222c07c822a803f013c015844307ae04dc04f80031ea2035c02a816d02de042c04682e4802f059424d40139e9211cc440887f016a3d1c0534007800627ac0bd89d680070164245800708de11cc00182a5002e004c4764007854a005c0038435054a005c0098003000e120c016849880070a9400b8007086a016424580030042007c1528017007a05fc14180748007016424582a5002e001c24184990d16184401e834b1b3204ac344853f01a2033c010801f00b205140148283000624d43a6806e80070f6c011899507c21ff4001402986960a9402c814500522434298890680530f6c011818103061e740014021854a005c003843500b23cb400f8f93054a005c01e80591e5a007c0a2834b0482223c01486ef01e1007e1528017000e008421a801e80430a9402c848b03ce005c01e84730082249200fc2a500b2122c0f38017007a0d2c0038483028a14fc24c80cf0d121a2c69d861100420a0c492801f07c202cc01b402180b2122c0108904805309044194021854a005c003803d069603ea00bc021033a005c02c848b11cd005e014803f00420674239801712f100a60ce802100b2037c4a98029086a25d201fc05909163c8c49280591e46277c0228a4303fa28f201cc473120900de0ca819300ae03bc08286030fa206d2011cd3b02ea065406c8042804300fc0108023018e014446b847108de2922011c0d5004300fc7c98021007e00e40118d3b0d12121c24c8f870341008e02c834706ae0b84243811b093e065409380cb02de05ac01b844301160e4c04185d9095a008c6694039807e3e4c01a803f090e1a240298083007210d47bf403980420164170811b0071014e3448d3b0042016422182e1023605bc0938ae280730d4419786d51a76300428b81e50071014601f86890daa014447e808280a304cc02c403980721604049403f8b0e016408d802105c2048c2ef8b7101260c0c150829f038a020405b827a806b121c24d4029833a119434586110d0a25ca013c48709321a2c0ba832d03b203c2010c059004e008419d811b196e161c77182c31efa0b140b48303053e0ffc6ce803f016d00864f98029006a008421c889a8043016408d8021006a00a402f8083010e0b7c2198b750af20674028805301c2132c0c686c680a72134029882880bf10d401a402993e6016408d8035086600840288029090e017c16f8b750af201dc7a481ec80ef11c46c984ca80bf1764062852101f900a60288059023600d42198021033a017c16f8b750af210e4014405f91d201e44c04051806a0084028805e80eb11c4239890c80bf10e44f4403593e600d4010819d00be0144070848709321a2c308806480bf2134414884100a707f4425403593e600840ce803500a33c8c02c403582fe0144243803500a606b47a5893080a7121c24c868b0c22241c55e89ea80a3255428088e8806b24d47a589f0804327cc028803500a603ac010882b051a20b2010c3470866008442e884f03fa2162029c03501c2067400b884c80a300d40708051090e01dc24c868b0c2234fc16a885d1056014c427405186ae067441f4035806a067c028403586ae067406280350bb2314a028c293052223ca01ac09d1f02255a013c059004e037c4f9805f0866009c02c807505be0b240288487023605b4093807f006a021e0798892806b05fc02c811b02da049c2ec80c5006a032c0c8407f9f0e01c203cc1fd12f9014602c819d00a201d203bc48709321a5432880790352219a02fc02700b201d416f81da804f016403a82df033a00ac013843500b209f416f802b09060b24028805f00ee3dfa02fc48300be209442a405185be20fa013c2a500b201d416f802b04c617642568c13004a10d40a28cdf0afe059c6448c7f01de0144206802719a6362c65484f31d8a078203bc293051a218a02fc483054e0d1c03b805e8043121c149828d00423da4097886c80f3121c1a3805f05263da203bc31d131d01d602c81710866067432f807500fe19c203ac0590bb2304c65d8f8b00ea05ac09380770406086c654840319d101de3d784a880eb046c02c406580ee224a031c5cd0abe) (q (ReplayFast.packedGroup 6 0x74c02b40018002005c00682e680030004003801903e60024002801700a600546578445080a11f40bb800b082a0ec41e083c3195a32d462e84ed00b60e3433386330832326c0338dbf030d002600b800d00a6000400782e7180d000e00b80330026007c00880650006002402f4011800a006c1a8854b00661314174802f06a211f4042801104f5006e0198003032e16f41738e1a8033005c175801700a6003c00d8019180d006e00b80808033025c00bc0270009005621f8022802308f4060400f80fa008a004c475017d001e2cc8b98800b00440168057003e003403b80130076000e00a805300b2007c00280070006007c02c8005000e14dc01e823d0145001e028828f0085001602c801f002a001c6998035000a00640078009002e14dc19f854b070608f410e811904f1005e1718d330592015401b8017051612d401c40198a6e0cfc6d2825d04b608fc0df8229003a097c21d40059b4a00d420282e305c234cc0f980c5004200fc2a5802f000a05a40ae8163005208a41118c49188230fc6258c45004a0062002c035000a10ea003c00700b2007c78d80011a6600ac19f85370062311c00d825d01ce378462e4031806a0004699802b00622c940078dff18ba03a4603804b1d8100c62a58383006206fc6f9827918ba087c0dc402b818a00fc623400780b20284003804f0055005600f805900820054022801705260a2c02b806500860e0c0df8089006900460088034808b005c1488050807f01b401f80448083016474e80151d42007c71f8049050a01ca00ac01500b238fc00f8e9d00ca0a140284015802a005c0a2801f001a004c1658f5c802b063c0a28041002e007c02c807b001a065c1738013006a16a4325864d0c22011c011805d00fa005460340418bae016201fc04100de02d401f4041816202b4020403786920d3401b401180d205e41eb847d00d60d0400883b100e2047c0268061013e0fcc031407180d23cdc035c06903a600cc00382e70106386a034c00700a601a40358ea900590156102805480d301a402f406d815e02c4482406980d201ae019801280d301a402c8ea1002d01a60038053003e067403c81f9059612d202ec05d005900f603f807100ea0a1c01e405d9a72017a01dc2ad007500060008033801a007a012c0250066323c04385ad192900ce1d0805c804b03bc019806900490176329867d00d90096035805d004a331202ec4e900ba068c045861f1a8e181c0da81dd025a026c131818f01c6380431e408b80d602ac0438cc301ea3322043c4db1d110096012861f015615946758e7d189d0096274805d0346351c30381b503ba1e14096809b04c631940c780e28033009404380f7004a017400c862f0c16052c06e408798ea3274077805d1c1e0062000c00118d5020e0008b7881030004169407f8002269a03dc001167501e60008b2e80ef00043f14075800221e2039c00112c901c6000889480df000444e406d80021102032c0011419017e0008a4680b300045274057800225da02ac00114ad014e00088ce80a300044f240498002256a022c00113ed010e00089b08083000449e403f800220ea01ec00110b500e6000891a806f000450b401b8036311a01ac00101a500b6000892a805308bc1724027809e073c063402380022912010c00113dd007e000888c802f00045204013800228aa006c0010219000e2eb80db0019000602c8003000212b402480730005002e00580c6801b3aec77583050019001e2488006801b0cfc780400788860732001c00d000e3cb400f8013090e00e4001849b0d120324047803d13b5004e001895111c6255c0bd8840801b004c243801700423d2444c800d0d0a10cc21a860f031a222a010c013002e00842438473028a008c2398439069e009a011c4390bca357a010c013090e005c7a48021004600a2010c013090e005c7a48021005310e4006889e8043004c24380171e9211cc003801f00060cd42eb847b0b9a15e421c800d005a126442c803f0d19005e01084710b7a004c24380071e5a007c001849b0d1634fc6bc80168043001c796801f004220dc49c893708de00d2010c0071e5a008449680239e76001a010c0071e5a008441e828f120100860038f2d00060084011828f11ed008e010847b000e0cd42eb85cd0af23cb40098439093a38fc344868d1a76179c22f803711e9008600380031e5a20c441581b3066a175c7734013803e25c40038f2d003e004c00180290872001c796801f00260254001848509321a2c3088d3f0d0a0084011403f8bce00da014c8e511e20c8c21c802911d9004e003801f0bae38fc7758012807b222c080890a806f0b3c287403591d638fc0db8914802f248c4188743002e2392016c843001a2202014c5290291004e4af828112950036243846f016a02e2003c0070026277a003c007000604540148433005a121c01a846f006e02c424d868b0cda10d4006802a806f004c1288028806b00a4009843914a100b60148013003e22da014c007022a000c016846f006a02c424e868b0cda00a4221800d977a2a8c052837d001a0ee201ac02d08de004c00f8847090e126434486d511fa0324015402d800e000c00f80131a6600b2014c003003e004c0038d33005a3d8c01484990d1634fc78b8a42805b3d8c4be8a2f14b2121c0c240298906121c4bf4017890e) (ReplayFast.packedGroup 0 0x7c00280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21739 : (runProg 6 (evenMask 217) (s21739,get4 s21739 0) p21739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h27 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s21739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z996 24),Z5510,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u106 Z2187 106),Z6742,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3399⟩,⟨⟨Z162,(R (R Z4829 u72 72) u102 102),Z162,Z162⟩,⟨(R u24 Z1202 24),Z5996,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2382,(R Z7291 u64 64),Z2382,Z2382⟩,Z3735⟩,⟨⟨Z476,Z5086,Z476,Z476⟩,⟨(R u93 Z1488 93),Z6218,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2613 113),Z7498,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R Z694 u16 16),Z5266,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1736 u42 42),(R Z6448 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u106 Z2982 106),Z4316⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4737 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,(R Z5557 u102 102),Z1019,Z1019⟩,⟨Z2224,Z6812,Z2224,Z2224⟩,Z3489⟩,⟨⟨(R u65 Z227 65),(R Z4912 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z6048,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 Z2498 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3794⟩,⟨⟨(R u106 Z504 106),Z5121,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1504 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2742,Z7776,Z2742,Z2742⟩,Z4079⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5330 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1832,Z6542,Z1832,Z1832⟩,(R u60 Z3054 60),Z4363⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4769 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5658 u27 27) u91 91) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2264 u42 42),(R (R Z6917 u16 16) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3566⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4969 u100 100),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1356,(R Z6098 u64 64),Z1356,Z1356⟩,⟨(R u49 Z2526 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3861⟩,⟨⟨Z560,(R Z5178 u112 112),Z560,Z560⟩,⟨(R u93 Z1536 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R Z2810 u39 39) u56 56),Z4136⟩,⟨⟨Z922,(R Z5403 u112 112),Z922,Z922⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6582,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R (R Z3180 u61 61) u64 64),(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4800 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1147 u88 88),(R Z5805 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2322 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3644⟩,⟨⟨(R u103 Z346 103),Z5057,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1453,Z6148,Z1453,Z1453⟩,⟨Z2575,(R (R Z7474 u16 16) u80 80),Z2575,Z2575⟩,(R Z3976 u72 72)⟩,⟨⟨Z601,(R Z5225 u100 100),Z601,Z601⟩,⟨(R (R Z1653 u80 80) u88 88),Z6386,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u120 (R u104 Z2883 104) 120),(R (R Z4207 u27 27) u91 91)⟩,⟨⟨(R Z962 u27 27),(R (R (R Z5445 u27 27) u91 91) u102 102),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u109 Z2128 109),Z6668,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3320,(R (R Z4492 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4572 u100 100) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1000 24),(R (R (R Z5523 u27 27) u91 91) u102 102),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2198,(R (R Z6783 u16 16) u80 80),Z2198,Z2198⟩,Z3424⟩,⟨⟨Z167,(R (R (R (R Z4840 u27 27) u72 72) u91 91) u102 102),Z167,Z167⟩,⟨(R u24 Z1207 24),Z6010,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3758⟩,⟨⟨Z488,(R Z5093 u102 102),Z488,Z488⟩,⟨(R u93 Z1492 93),Z6238,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2617 113),(R Z7556 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4043 u72 72)⟩,⟨⟨(R Z720 u80 80),(R Z5283 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1788 u39 39),Z6508,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u106 Z2992 106),Z4326⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4751 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,(R (R Z5587 u27 27) u91 91),Z1029,Z1029⟩,⟨Z2237,Z6841,Z2237,Z2237⟩,Z3498⟩,⟨⟨Z249,(R (R Z4925 u27 27) u91 91),Z249,Z249⟩,⟨Z1321,Z6062,Z1321,Z1321⟩,⟨(R u113 Z2509 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3811⟩,⟨⟨Z519,(R (R Z5132 u27 27) u91 91),Z519,Z519⟩,⟨(R u29 Z1508 29),(R (R Z6309 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2754,(R Z7826 u64 64),Z2754,Z2754⟩,(R Z4087 u102 102)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5338,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1840 u40 40),Z6550,(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u60 Z3061 60),Z4378⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4774 u72 72) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,(R (R (R Z5678 u27 27) u91 91) u102 102),Z1095,Z1095⟩,⟨(R u45 Z2298 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3613⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4991 u27 27) u91 91),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1413,(R (R Z6110 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u49 Z2530 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3874⟩,⟨⟨Z568,Z5195,Z568,Z568⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u120 Z2820 120),(R (R Z4143 u27 27) u91 91)⟩,⟨⟨Z927,Z5420,Z927,Z927⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6592,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,Z3195,(R Z4450 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4804 u72 72) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1154 24),Z5960,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2326 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3656⟩,⟨⟨(R u24 Z359 24),Z5062,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R Z1463 u91 91) u124 124),Z6164,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u49 Z2579 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3992 u72 72)⟩,⟨⟨Z611,(R Z5237 u100 100),Z611,Z611⟩,⟨(R (R Z1658 u80 80) u88 88),Z6412,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2901 49),Z4246⟩,⟨⟨(R Z983 u91 91),(R Z5454 u100 100),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u106 Z2173 106),Z6680,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3337,(R (R Z4506 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4602 u102 102) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R Z5532 u100 100),Z1004,Z1004⟩,⟨Z2211,(R (R Z6791 u16 16) u80 80),Z2211,Z2211⟩,Z3452⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4849 u72 72) u100 100),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u24 Z1215 24),Z6020,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2421 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3762⟩,⟨⟨Z496,(R (R Z5103 u27 27) u91 91),Z496,Z496⟩,⟨(R u93 Z1496 93),Z6260,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2651 u56 56),(R Z7617 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4056⟩,⟨⟨(R Z746 u16 16),Z5316,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1809 103),Z6518,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u63 (R u60 Z3004 60) 63),(R Z4333 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4755 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),Z5602,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2241,Z6850,Z2241,Z2241⟩,Z3505⟩,⟨⟨Z263,Z4935,Z263,Z263⟩,⟨Z1330,Z6074,Z1330,Z1330⟩,⟨(R u113 Z2514 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3820⟩,⟨⟨Z539,(R Z5139 u102 102),Z539,Z539⟩,⟨(R u93 Z1528 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u120 Z2764 120),(R Z4104 u112 112)⟩,⟨⟨Z883,(R (R (R Z5358 u27 27) u91 91) u112 112),Z883,Z883⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6560,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u60 Z3068 60),Z4414⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4785 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,(R (R Z5708 u100 100) u102 102),Z1114,Z1114⟩,⟨(R u109 Z2314 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3619⟩,⟨⟨Z317,(R (R Z5000 u27 27) u91 91),Z317,Z317⟩,⟨(R u60 Z1429 60),Z6120,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2551 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3878⟩,⟨⟨Z580,Z5209,Z580,Z580⟩,⟨(R u93 Z1581 93),Z6362,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u120 Z2867 120),Z4148⟩,⟨⟨Z933,(R Z5426 u112 112),Z933,Z933⟩,⟨(R u103 Z2022 103),Z6632,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3209,(R (R Z4469 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4814 u27 27) u72 72) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,Z5974,Z1186,Z1186⟩,⟨(R u45 Z2332 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3697⟩,⟨⟨(R u1 Z415 1),Z5071,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1473 29),Z6184,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2589 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R (R Z4002 u27 27) u72 72) u91 91)⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5248 u27 27) u91 91) u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6426,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2933 113),Z4262⟩,⟨⟨(R Z988 u91 91),Z5462,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u106 Z2177 106),Z6704,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3353,(R Z4519 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4616 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1008 24),(R (R Z5542 u100 100) u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2220,Z6803,Z2220,Z2220⟩,Z3462⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R (R Z4859 u72 72) u100 100) u102 102),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R (R u24 Z1226 24) u56 56),Z6034,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3767⟩,⟨⟨(R u106 Z500 106),Z5109,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1500,Z6284,Z1500,Z1500⟩,⟨(R u49 Z2682 49),(R Z7740 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4070⟩,⟨⟨(R Z772 u80 80),Z5325,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1822,(R Z6532 u64 64),Z1822,Z1822⟩,(R (R (R Z3048 u91 91) u124 124) u127 127),(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4759 u72 72) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),(R Z5638 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u60 Z2259 60),(R Z6873 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3547⟩,⟨⟨Z270,(R (R Z4954 u27 27) u91 91),Z270,Z270⟩,⟨Z1348,Z6084,Z1348,Z1348⟩,⟨(R u113 Z2521 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3825⟩,⟨⟨Z547,(R Z5155 u100 100),Z547,Z547⟩,⟨(R u93 Z1532 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2785 u102 102),Z4126⟩,⟨⟨Z906,(R Z5376 u100 100),Z906,Z906⟩,⟨(R Z1946 u40 40),(R Z6568 u64 64),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u109 (R u93 Z3150 93) 109),Z4426⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4790 u72 72) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),(R Z5723 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2318 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3635⟩,⟨⟨(R u103 Z342 103),(R Z5023 u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 Z1433 60),Z6134,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u113 Z2555 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3882⟩,⟨⟨Z593,Z5216,Z593,Z593⟩,⟨(R u24 Z1617 24),Z6376,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u120 (R u104 Z2874 104) 120),Z4195⟩,⟨⟨(R Z957 u27 27),(R Z5434 u102 102),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6654,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R (R Z3313 u112 112) u124 124) u127 127),(R (R (R Z4476 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨Z149,(R (R Z4821 u72 72) u112 112),Z149,Z149⟩,⟨(R Z1197 u88 88),Z5988,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2339 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3722⟩,⟨⟨Z455,Z5077,Z455,Z455⟩,⟨(R u93 Z1484 93),Z6198,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5256 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6434,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2946,(R Z4278 u102 102)⟩,⟨⟨Z992,(R Z5479 u102 102),Z992,Z992⟩,⟨(R u106 Z2183 106),Z6724,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3375,(R Z4534 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4548,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,(R Z5512 u102 102),Z997,Z997⟩,⟨(R u106 Z2188 106),(R (R Z6779 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3412⟩,⟨⟨Z164,(R Z4836 u72 72),Z164,Z164⟩,⟨(R u24 Z1203 24),Z6004,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2383 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3737⟩,⟨⟨Z480,Z5088,Z480,Z480⟩,⟨(R u93 Z1489 93),Z6224,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2614 113),(R Z7500 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R Z695 u16 16),(R (R Z5268 u100 100) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1737 u42 42),Z6494,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u106 Z2989 106),Z4318⟩⟩,⟨⟨⟨Z35,(R (R (R Z4739 u27 27) u72 72) u91 91),Z35,Z35⟩,⟨Z1023,(R Z5572 u112 112),Z1023,Z1023⟩,⟨Z2225,Z6815,Z2225,Z2225⟩,Z3491⟩,⟨⟨(R u65 Z232 65),Z4915,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1304 u91 91),Z6050,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u49 Z2505 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3799⟩,⟨⟨(R u106 Z505 106),Z5125,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1505 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2743,(R Z7781 u64 64),Z2743,Z2743⟩,Z4080⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5331 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,Z6544,Z1833,Z1833⟩,(R u60 Z3055 60),Z4364⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4771 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R (R Z5661 u27 27) u91 91),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z2272 106),(R (R Z6932 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3585⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4973,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1357,Z6102,Z1357,Z1357⟩,⟨(R u49 Z2527 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3866⟩,⟨⟨(R Z562 u91 91),Z5181,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1553,(R (R Z6340 u16 16) u80 80),Z1553,Z1553⟩,(R u120 (R u103 Z2816 103) 120),Z4137⟩,⟨⟨Z923,Z5406,Z923,Z923⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6584,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R (R Z3181 u61 61) u64 64),(R Z4434 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4801 u27 27) u72 72) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R Z5855 u112 112),Z1148,Z1148⟩,⟨(R u109 Z2323 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3645⟩,⟨⟨(R Z347 u72 72),Z5058,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1456,Z6150,Z1456,Z1456⟩,⟨(R u49 Z2576 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3986 u72 72)⟩,⟨⟨Z605,Z5229,Z605,Z605⟩,⟨(R Z1655 u80 80),Z6394,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u120 (R Z2888 u88 88) 120),Z4210⟩,⟨⟨Z968,(R (R Z5448 u27 27) u91 91),Z968,Z968⟩,⟨(R u106 Z2165 106),(R Z6672 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3323,(R (R (R Z4493 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4582 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1001 24),(R (R Z5526 u27 27) u91 91),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2199,(R (R Z6784 u16 16) u80 80),Z2199,Z2199⟩,Z3427⟩,⟨⟨Z175,(R (R (R Z4843 u27 27) u72 72) u91 91),Z175,Z175⟩,⟨(R u24 Z1209 24),Z6012,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u45 Z2395 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3759⟩,⟨⟨(R u106 Z489 106),Z5096,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1493 93),Z6252,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2626,(R Z7565 u64 64),Z2626,Z2626⟩,(R Z4044 u72 72)⟩,⟨⟨(R Z721 u80 80),(R Z5298 u112 112),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1789,Z6510,Z1789,Z1789⟩,(R Z2994 u124 124),Z4327⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4752 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,(R (R (R Z5593 u27 27) u91 91) u112 112),Z1030,Z1030⟩,⟨Z2238,Z6842,Z2238,Z2238⟩,Z3500⟩,⟨⟨Z256,(R Z4927 u100 100),Z256,Z256⟩,⟨Z1322,Z6064,Z1322,Z1322⟩,⟨(R u113 Z2510 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3813⟩,⟨⟨Z525,(R (R (R Z5133 u27 27) u91 91) u112 112),Z525,Z525⟩,⟨(R u29 Z1509 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2756 u56 56),(R Z7829 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z4099⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5343 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1871,Z6552,Z1871,Z1871⟩,(R u60 Z3062 60),(R Z4384 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4775 u72 72) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1107 24),(R (R (R Z5693 u27 27) u91 91) u112 112),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z2303 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3614⟩,⟨⟨Z300,(R (R (R Z4993 u27 27) u91 91) u102 102),Z300,Z300⟩,⟨Z1425,(R (R Z6112 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u49 Z2531 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3875⟩,⟨⟨Z569,(R (R Z5196 u27 27) u91 91),Z569,Z569⟩,⟨(R u29 Z1567 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u120 (R u103 Z2823 103) 120),(R (R Z4144 u27 27) u91 91)⟩,⟨⟨Z930,(R Z5421 u100 100),Z930,Z930⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6596,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3206,(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4807 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1155 24),Z5964,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2328 109),Z7101,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3661⟩,⟨⟨(R u24 Z365 24),(R Z5063 u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1464 u91 91) u124 124),Z6172,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u49 Z2586 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z3994 u72 72)⟩,⟨⟨(R Z612 u80 80),(R Z5238 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1659,Z6414,Z1659,Z1659⟩,(R u113 Z2921 113),Z4247⟩,⟨⟨(R Z984 u91 91),(R Z5455 u102 102),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u106 Z2174 106),Z6692,(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3339,(R (R Z4508 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4603 u102 102) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R Z5533 u102 102),Z1005,Z1005⟩,⟨Z2212,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2212,Z2212⟩,Z3456⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4850 u72 72) u102 102),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1218 24),Z6024,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7406 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3763⟩,⟨⟨Z497,Z5104,Z497,Z497⟩,⟨(R u93 Z1497 93),Z6270,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u120 Z2661 120),(R Z7622 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z4060⟩,⟨⟨(R Z747 u16 16),(R Z5317 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1815 u100 100),Z6520,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 (R u60 Z3005 60) 63),(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4756 u27 27) u72 72) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1037 u88 88),(R Z5615 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2242,(R Z6855 u64 64),Z2242,Z2242⟩,Z3506⟩,⟨⟨Z264,(R Z4942 u100 100),Z264,Z264⟩,⟨Z1335,Z6078,Z1335,Z1335⟩,⟨(R u113 Z2517 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3821⟩,⟨⟨Z542,Z5142,Z542,Z542⟩,⟨(R u93 Z1529 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u120 Z2771 120),Z4114⟩,⟨⟨Z894,Z5367,Z894,Z894⟩,⟨Z1934,Z6562,Z1934,Z1934⟩,(R u60 Z3072 60),Z4416⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4787 u27 27) u72 72) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,(R Z5711 u100 100),Z1127,Z1127⟩,⟨(R u109 Z2315 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3620⟩,⟨⟨(R Z323 u39 39),Z5006,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1430,Z6128,Z1430,Z1430⟩,⟨(R u113 Z2552 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3879⟩,⟨⟨Z585,(R (R Z5210 u27 27) u91 91),Z585,Z585⟩,⟨(R u93 Z1582 93),Z6364,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u120 Z2868 120),(R Z4155 u102 102)⟩,⟨⟨Z934,Z5429,Z934,Z934⟩,⟨(R u103 Z2029 103),Z6636,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4470 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4815 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,Z5976,Z1193,Z1193⟩,⟨(R u45 Z2333 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3703⟩,⟨⟨(R u1 Z420 1),Z5073,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1475 29),Z6192,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2590 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R (R Z4004 u27 27) u72 72) u91 91)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5249 u27 27) u91 91) u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6428,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2934 113),(R (R Z4266 u27 27) u91 91)⟩,⟨⟨Z989,(R (R Z5464 u100 100) u102 102),Z989,Z989⟩,⟨(R u106 Z2178 106),(R Z6708 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3357,(R Z4520 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4687,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1009,(R Z5545 u100 100),Z1009,Z1009⟩,⟨Z2221,(R Z6805 u64 64),Z2221,Z2221⟩,Z3465⟩,⟨⟨Z194,(R (R Z4866 u72 72) u100 100),Z194,Z194⟩,⟨Z1254,(R (R Z6042 u16 16) u80 80),Z1254,Z1254⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7412 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3771⟩,⟨⟨(R u106 Z501 106),(R Z5110 u112 112),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1501 29),(R (R Z6293 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2708 113),Z7748,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4072⟩,⟨⟨(R Z773 u80 80),Z5327,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1826,Z6534,Z1826,Z1826⟩,(R (R Z3049 u91 91) u124 124),(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4763 u72 72) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),Z5641,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2260,(R (R Z6886 u16 16) u80 80),Z2260,Z2260⟩,Z3550⟩,⟨⟨Z281,(R Z4957 u102 102),Z281,Z281⟩,⟨Z1353,Z6086,Z1353,Z1353⟩,⟨(R u49 Z2523 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3830⟩,⟨⟨Z551,(R Z5159 u102 102),Z551,Z551⟩,⟨(R u93 Z1533 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2787,Z4130⟩,⟨⟨Z907,(R Z5380 u100 100),Z907,Z907⟩,⟨(R Z1948 u40 40),Z6576,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u109 (R u93 Z3151 93) 109),Z4427⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4794 u72 72) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),(R Z5738 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2319 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3637⟩,⟨⟨Z343,(R Z5027 u102 102),Z343,Z343⟩,⟨(R Z1434 u27 27),Z6136,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u113 Z2556 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3885⟩,⟨⟨Z594,(R Z5217 u112 112),Z594,Z594⟩,⟨(R (R Z1629 u16 16) u64 64),Z6378,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u120 Z2877 120),Z4202⟩,⟨⟨(R Z958 u27 27),Z5437,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6656,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3317,(R (R (R Z4477 u27 27) u91 91) u102 102)⟩⟩,⟨⟨⟨Z158,(R Z4824 u72 72),Z158,Z158⟩,⟨(R Z1198 u88 88),Z5990,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z7199 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3724⟩,⟨⟨Z459,(R Z5078 u100 100),Z459,Z459⟩,⟨(R u93 Z1485 93),Z6200,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2604 113),Z7490,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5258 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 Z2959 60),Z4306⟩,⟨⟨Z993,(R Z5494 u112 112),Z993,Z993⟩,⟨(R u106 Z2184 106),(R (R Z6733 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3384,(R Z4535 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4556 u100 100) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,Z5515,Z998,Z998⟩,⟨Z2189,(R (R Z6780 u16 16) u80 80),Z2189,Z2189⟩,Z3417⟩,⟨⟨Z165,(R (R (R Z4838 u27 27) u72 72) u91 91),Z165,Z165⟩,⟨(R u24 Z1204 24),Z6006,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7301 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3741⟩,⟨⟨(R Z483 u42 42),(R (R Z5090 u27 27) u91 91),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1490 93),Z6228,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2615 113),Z7516,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R Z718 u80 80),(R Z5275 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6496,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2990,Z4319⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4741 u72 72) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1024,Z5575,Z1024,Z1024⟩,⟨Z2235,(R Z6817 u64 64),Z2235,Z2235⟩,Z3493⟩,⟨⟨Z244,Z4922,Z244,Z244⟩,⟨Z1307,Z6058,Z1307,Z1307⟩,⟨(R u113 Z2506 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3800⟩,⟨⟨Z506,(R (R Z5127 u27 27) u91 91),Z506,Z506⟩,⟨(R u29 Z1506 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2751,(R Z7786 u64 64),Z2751,Z2751⟩,(R Z4083 u100 100)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5334,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1834,Z6546,Z1834,Z1834⟩,(R u60 Z3056 60),Z4370⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4772 u27 27) u72 72) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z5667 u27 27) u91 91) u100 100) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z6933 u16 16) u80 80),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3589⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4977,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1358,Z6106,Z1358,Z1358⟩,⟨(R u49 Z2528 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3868⟩,⟨⟨Z565,Z5193,Z565,Z565⟩,⟨(R u29 Z1555 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u120 Z2817 120),Z4138⟩,⟨⟨Z924,Z5418,Z924,Z924⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6586,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R (R Z3182 u61 61) u64 64),(R Z4435 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4802 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1149 24),Z5954,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2324 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3649⟩,⟨⟨Z354,Z5060,Z354,Z354⟩,⟨(R (R Z1461 u91 91) u124 124),Z6154,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u49 Z2577 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z3988 u72 72)⟩,⟨⟨Z606,(R Z5230 u112 112),Z606,Z606⟩,⟨(R (R Z1656 u80 80) u88 88),Z6408,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2893,Z4212⟩,⟨⟨Z969,(R (R (R Z5449 u27 27) u91 91) u112 112),Z969,Z969⟩,⟨(R u106 Z2166 106),Z6674,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3331,(R (R (R Z4495 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4599 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1002 24),(R (R (R Z5527 u27 27) u91 91) u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2209,(R (R Z6786 u16 16) u80 80),Z2209,Z2209⟩,Z3434⟩,⟨⟨Z181,(R (R (R (R Z4844 u27 27) u72 72) u91 91) u112 112),Z181,Z181⟩,⟨(R u24 Z1212 24),Z6014,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7400 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3760⟩,⟨⟨Z491,Z5100,Z491,Z491⟩,⟨(R u93 Z1494 93),Z6254,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2628,Z7582,Z2628,Z2628⟩,Z4052⟩,⟨⟨Z722,Z5313,Z722,Z722⟩,⟨(R Z1791 u39 39),Z6512,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2999,Z4328⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4753 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,(R (R Z5596 u27 27) u91 91),Z1031,Z1031⟩,⟨Z2239,(R Z6847 u64 64),Z2239,Z2239⟩,Z3501⟩,⟨⟨Z261,(R Z4928 u102 102),Z261,Z261⟩,⟨Z1323,Z6066,Z1323,Z1323⟩,⟨(R u113 Z2512 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3816⟩,⟨⟨Z534,(R (R Z5136 u27 27) u91 91),Z534,Z534⟩,⟨(R u29 Z1510 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R Z2757 u56 56),Z4100⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5354 u27 27) u91 91) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1894 u39 39),Z6554,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u60 Z3066 60),(R Z4386 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4782 u72 72),Z88,Z88⟩,⟨(R u24 Z1108 24),(R (R Z5696 u27 27) u91 91),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6941 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3615⟩,⟨⟨Z308,(R (R Z4996 u27 27) u91 91),Z308,Z308⟩,⟨(R u60 Z1426 60),Z6114,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2532 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3876⟩,⟨⟨Z573,Z5197,Z573,Z573⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6350,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u103 Z2829 103),Z4145⟩,⟨⟨Z931,(R Z5422 u102 102),Z931,Z931⟩,⟨(R u103 Z2016 103),(R Z6600 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3207,Z4462⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4811 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1158 24),(R (R Z5970 u16 16) u80 80),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2329,(R Z7106 u64 64),Z2329,Z2329⟩,Z3672⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5064 u102 102),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u29 Z1468 29),(R (R Z6173 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2587 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z613 u80 80),Z5245,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6416,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2927 113),Z4254⟩,⟨⟨Z985,Z5458,Z985,Z985⟩,⟨(R u106 Z2175 106),Z6696,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3351,(R Z4515 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4604 u102 102) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1006 24),Z5536,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2217,Z6793,Z2217,Z2217⟩,Z3458⟩,⟨⟨(R Z191 u100 100),(R (R Z4854 u72 72) u112 112),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z6028 u64 64),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7408 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3764⟩,⟨⟨(R u106 Z498 106),(R Z5105 u100 100),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u93 Z1498 93),Z6272,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u120 Z2667 120),Z7734,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z4062⟩,⟨⟨(R Z748 u16 16),(R Z5318 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1820,Z6524,Z1820,Z1820⟩,(R (R Z3046 u124 124) u127 127),(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4757 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),(R Z5619 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u60 Z2248 60),Z6863,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3545⟩,⟨⟨Z267,(R Z4943 u102 102),Z267,Z267⟩,⟨Z1344,Z6080,Z1344,Z1344⟩,⟨(R u113 Z2518 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3823⟩,⟨⟨Z543,Z5146,Z543,Z543⟩,⟨(R u93 Z1530 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u120 Z2773 120),Z4115⟩,⟨⟨Z904,(R Z5368 u112 112),Z904,Z904⟩,⟨Z1943,Z6564,Z1943,Z1943⟩,(R (R u60 Z3078 60) u64 64),(R (R Z4422 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4788 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,(R Z5719 u102 102),Z1140,Z1140⟩,⟨(R u109 Z2316 109),Z6956,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3632⟩,⟨⟨Z340,(R (R Z5012 u100 100) u102 102),Z340,Z340⟩,⟨(R u60 Z1431 60),Z6130,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2553 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3880⟩,⟨⟨(R Z590 u16 16),Z5211,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1593 93),Z6366,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u120 (R u104 Z2869 104) 120),Z4165⟩,⟨⟨Z936,(R (R Z5431 u27 27) u91 91),Z936,Z936⟩,⟨(R Z2107 u42 42),Z6644,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4471 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4816 u72 72) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),Z5978,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2337 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3716⟩,⟨⟨(R u65 Z434 65),Z5074,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1478 29),Z6194,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u49 Z2591 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4006 u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5252 u27 27) u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6430,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2939 113),Z4270⟩,⟨⟨(R u24 Z990 24),(R Z5475 u102 102),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u106 Z2179 106),(R Z6712 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3359,Z4529⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4702 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,(R Z5553 u102 102),Z1017,Z1017⟩,⟨Z2222,Z6808,Z2222,Z2222⟩,Z3467⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4871 u72 72) u102 102) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1278 u27 27),(R (R Z6044 u16 16) u80 80),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7416 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3774⟩,⟨⟨Z502,(R (R Z5115 u27 27) u91 91),Z502,Z502⟩,⟨(R u29 Z1502 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2731,(R Z7753 u64 64),Z2731,Z2731⟩,(R (R Z4075 u27 27) u91 91)⟩,⟨⟨(R Z774 u80 80),(R (R Z5328 u27 27) u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1827,Z6536,Z1827,Z1827⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),Z4361⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4766 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5654 u27 27) u91 91) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u60 Z2261 60),Z6894,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3559⟩,⟨⟨Z290,Z4960,Z290,Z290⟩,⟨Z1354,Z6090,Z1354,Z1354⟩,⟨(R u49 Z2524 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3854⟩,⟨⟨Z556,(R (R Z5160 u102 102) u112 112),Z556,Z556⟩,⟨(R u93 Z1534 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u63 Z2802 63),Z4132⟩,⟨⟨Z920,(R (R Z5385 u102 102) u112 112),Z920,Z920⟩,⟨Z1949,Z6578,Z1949,Z1949⟩,Z3158,Z4428⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4797 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),Z5741,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2320 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3639⟩,⟨⟨(R u103 Z344 103),(R Z5042 u112 112),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1450,Z6142,Z1450,Z1450⟩,⟨(R u113 Z2557 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3886⟩,⟨⟨Z599,Z5220,Z599,Z599⟩,⟨Z1639,Z6382,Z1639,Z1639⟩,(R u120 (R u104 Z2878 104) 120),Z4203⟩,⟨⟨Z959,Z5441,Z959,Z959⟩,⟨(R u109 Z2121 109),Z6658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3318,(R (R (R Z4479 u27 27) u91 91) u102 102)⟩⟩,⟨⟨⟨Z159,(R (R (R Z4826 u27 27) u72 72) u91 91),Z159,Z159⟩,⟨(R Z1199 u88 88),Z5992,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z7200 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3726⟩,⟨⟨Z460,(R Z5079 u102 102),Z460,Z460⟩,⟨(R u93 Z1486 93),Z6208,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2605 113),Z7495,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4013 u72 72) u102 102)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5259 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,Z6440,Z1712,Z1712⟩,(R u106 Z2978 106),Z4314⟩,⟨⟨(R u24 Z994 24),Z5497,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u106 Z2185 106),Z6735,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3385,Z4545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4568 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R (R Z5521 u27 27) u91 91),Z999,Z999⟩,⟨Z2197,(R (R Z6782 u16 16) u80 80),Z2197,Z2197⟩,Z3422⟩,⟨⟨Z166,(R (R (R (R Z4839 u27 27) u72 72) u91 91) u100 100),Z166,Z166⟩,⟨(R u24 Z1206 24),Z6008,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u45 Z2386 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3756⟩,⟨⟨Z486,Z5091,Z486,Z486⟩,⟨(R u93 Z1491 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2616 113),(R Z7551 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4042 u72 72)⟩,⟨⟨(R Z719 u80 80),(R Z5279 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1765,Z6500,Z1765,Z1765⟩,(R u106 Z2991 106),(R (R Z4322 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4742 u72 72) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z5579 u112 112),Z1025,Z1025⟩,⟨Z2236,Z6839,Z2236,Z2236⟩,Z3495⟩,⟨⟨Z247,Z4924,Z247,Z247⟩,⟨Z1310,Z6060,Z1310,Z1310⟩,⟨(R u113 Z2508 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3810⟩,⟨⟨Z512,(R (R (R Z5129 u27 27) u91 91) u102 102),Z512,Z512⟩,⟨(R u29 Z1507 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2752,(R Z7822 u64 64),Z2752,Z2752⟩,(R Z4084 u100 100)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5335 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1838,Z6548,Z1838,Z1838⟩,(R u60 Z3060 60),(R (R Z4374 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4773 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1091,(R (R (R (R Z5675 u27 27) u91 91) u102 102) u112 112),Z1091,Z1091⟩,⟨(R u45 Z2297 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3591⟩,⟨⟨(R Z298 u102 102),(R (R Z4979 u27 27) u91 91),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1359,Z6108,Z1359,Z1359⟩,⟨(R u49 Z2529 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3873⟩,⟨⟨Z567,Z5194,Z567,Z567⟩,⟨(R u29 Z1556 29),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u120 (R u103 Z2819 103) 120),(R (R Z4142 u27 27) u91 91)⟩,⟨⟨Z926,(R (R Z5419 u27 27) u91 91),Z926,Z926⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6588,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R Z3183 u61 61),Z4447⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4803 u72 72) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1152 24),Z5956,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2325 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3651⟩,⟨⟨(R u24 Z356 24),(R (R Z5061 u27 27) u91 91),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1462 u91 91) u124 124),Z6156,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u49 Z2578 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z3990 u72 72)⟩,⟨⟨Z607,Z5236,Z607,Z607⟩,⟨(R (R Z1657 u80 80) u88 88),Z6410,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2895 49),(R Z4219 u102 102)⟩,⟨⟨Z981,(R (R Z5452 u27 27) u91 91),Z981,Z981⟩,⟨(R u106 Z2170 106),Z6676,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3333,(R (R (R Z4496 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4600 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,(R (R Z5530 u27 27) u91 91),Z1003,Z1003⟩,⟨Z2210,(R (R Z6787 u16 16) u80 80),Z2210,Z2210⟩,Z3451⟩,⟨⟨(R Z188 u72 72),(R (R (R Z4847 u27 27) u72 72) u91 91),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1213 24),Z6016,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7401 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3761⟩,⟨⟨(R u106 Z492 106),Z5102,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1495 93),Z6256,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2648 60),Z7612,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z4054⟩,⟨⟨Z724,(R (R Z5315 u27 27) u91 91),Z724,Z724⟩,⟨(R u103 Z1808 103),Z6516,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u63 (R u60 Z3000 60) 63),(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4754 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,(R Z5599 u102 102),Z1035,Z1035⟩,⟨Z2240,Z6849,Z2240,Z2240⟩,Z3503⟩,⟨⟨Z262,(R Z4932 u112 112),Z262,Z262⟩,⟨Z1327,Z6068,Z1327,Z1327⟩,⟨(R u113 Z2513 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3818⟩,⟨⟨(R Z536 u27 27),(R Z5138 u100 100),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1527 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u120 Z2762 120),(R Z4103 u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5357 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6556,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 Z3067 60),(R Z4388 u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4784 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1111 24),(R (R (R Z5700 u27 27) u91 91) u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2313 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3618⟩,⟨⟨Z314,(R (R (R Z4997 u27 27) u91 91) u112 112),Z314,Z314⟩,⟨(R u60 Z1428 60),Z6118,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2550 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3877⟩,⟨⟨Z579,Z5206,Z579,Z579⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6358,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u103 Z2832 103),Z4146⟩,⟨⟨Z932,Z5425,Z932,Z932⟩,⟨(R u103 Z2021 103),Z6630,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3208,Z4463⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4813 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R Z5972 u16 16) u80 80),Z1167,Z1167⟩,⟨(R u45 Z2331 45),(R Z7157 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3675⟩,⟨⟨(R u1 Z408 1),Z5067,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1471 29),Z6178,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2588 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R (R Z4001 u27 27) u72 72) u91 91)⟩,⟨⟨(R Z614 u80 80),(R (R Z5247 u27 27) u91 91),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6424,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2928 113),Z4258⟩,⟨⟨(R Z986 u91 91),(R Z5459 u112 112),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u106 Z2176 106),(R Z6700 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3352,(R Z4518 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4615 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1007 24),(R Z5537 u112 112),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2219,Z6800,Z2219,Z2219⟩,Z3460⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R Z4857 u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R (R u24 Z1224 24) u56 56),Z6030,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7409 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3765⟩,⟨⟨Z499,(R Z5106 u102 102),Z499,Z499⟩,⟨(R u93 Z1499 93),Z6280,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2678 u100 100) u124 124),Z7735,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z4063⟩,⟨⟨(R Z771 u80 80),(R Z5322 u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1821,Z6528,Z1821,Z1821⟩,(R (R (R Z3047 u91 91) u124 124) u127 127),Z4347⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4758 u72 72) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1040 u88 88),(R Z5623 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u60 Z2252 60),(R Z6868 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3546⟩,⟨⟨Z268,Z4952,Z268,Z268⟩,⟨Z1347,Z6082,Z1347,Z1347⟩,⟨(R u113 Z2519 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3824⟩,⟨⟨Z545,(R (R Z5148 u100 100) u102 102),Z545,Z545⟩,⟨(R u93 Z1531 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u120 Z2775 120),Z4116⟩,⟨⟨Z905,(R (R Z5373 u100 100) u102 102),Z905,Z905⟩,⟨(R Z1945 u40 40),(R Z6566 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4424 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4789 u72 72) u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),(R (R Z5720 u102 102) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2317 109),(R Z7036 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3633⟩,⟨⟨(R u103 Z341 103),(R Z5015 u100 100),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u60 Z1432 60),Z6132,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2554 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3881⟩,⟨⟨(R Z591 u16 16),(R Z5213 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1606,Z6368,Z1606,Z1606⟩,(R u120 (R u104 Z2872 104) 120),Z4182⟩,⟨⟨Z946,Z5432,Z946,Z946⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6648,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u120 Z3305 120),(R (R Z4472 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,(R (R Z4817 u72 72) u102 102),Z141,Z141⟩,⟨(R Z1196 u88 88),Z5980,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2338 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3719⟩,⟨⟨(R u65 Z446 65),Z5075,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6196,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2602 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4007 u72 72)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5253 u27 27) u91 91) u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2942,(R Z4276 u100 100)⟩,⟨⟨Z991,(R (R Z5476 u102 102) u112 112),Z991,Z991⟩,⟨(R u106 Z2182 106),(R (R Z6716 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3373,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4703 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R (R Z5554 u102 102) u112 112),Z1018,Z1018⟩,⟨Z2223,Z6811,Z2223,Z2223⟩,Z3488⟩,⟨⟨(R u65 Z221 65),(R (R Z4874 u72 72) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z6046,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7417 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3793⟩,⟨⟨(R u106 Z503 106),(R Z5117 u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1503 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2734,(R Z7758 u64 64),Z2734,Z2734⟩,Z4078⟩,⟨⟨Z776,Z5329,Z776,Z776⟩,⟨Z1828,Z6541,Z1828,Z1828⟩,(R (R Z3051 u91 91) u127 127),Z4362⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4768 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),(R (R Z5657 u27 27) u91 91),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u60 Z2262 60),(R (R Z6902 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3564⟩,⟨⟨(R Z294 u72 72),Z4966,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1355,Z6094,Z1355,Z1355⟩,⟨(R u49 Z2525 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3860⟩,⟨⟨(R Z559 u91 91),(R Z5163 u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1535 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u63 Z2805 63),Z4134⟩,⟨⟨Z921,(R Z5388 u102 102),Z921,Z921⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6580,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R (R Z3179 u61 61) u64 64),(R Z4430 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4799 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,(R (R Z5759 u100 100) u102 102),Z1146,Z1146⟩,⟨(R u109 Z2321 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3642⟩,⟨⟨(R u103 Z345 103),Z5045,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1451,Z6146,Z1451,Z1451⟩,⟨(R u113 Z2558 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3934 u100 100)⟩,⟨⟨Z600,(R (R Z5223 u27 27) u91 91),Z600,Z600⟩,⟨Z1645,Z6384,Z1645,Z1645⟩,(R u120 (R u104 Z2880 104) 120),(R (R Z4206 u27 27) u91 91)⟩,⟨⟨(R Z960 u27 27),(R (R Z5443 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z2122 109),Z6660,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3319,(R (R Z4491 u27 27) u91 91)⟩⟩,⟨⟨⟨Z161,(R Z4827 u72 72),Z161,Z161⟩,⟨Z1200,Z5994,Z1200,Z1200⟩,⟨(R u109 Z2365 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3733⟩,⟨⟨Z471,(R Z5083 u112 112),Z471,Z471⟩,⟨(R u93 Z1487 93),Z6210,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2612 113),Z7497,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4014 u72 72) u102 102)⟩,⟨⟨Z671,Z5262,Z671,Z671⟩,⟨Z1735,Z6444,Z1735,Z1735⟩,Z2979,Z4315⟩,⟨⟨(R u24 Z995 24),(R (R Z5509 u27 27) u91 91),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u106 Z2186 106),Z6741,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3395,Z4546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21739 ok21739)
