import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s37185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 6125057704176870785044) (lf 57349)) (node (lf 95119232770189) (lf 86866653413406) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 900815588623450158) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 747682759824424974) (lf 7315497005) (lf 7315497005))) (node (node (lf 7305658333200028598407) (lf 107212987596830) (lf 7231871364596804927524) (lf 7305658333200028598407)) (node (lf 134702322458773) (lf 9150503881753393463326) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839151175) (lf 9298276004821570879540) (lf 5839151175) (lf 5839151175)) (node (lf 136905641205941) (lf 1130534359360454692) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161191059) (lf 107214061289518) (lf 1071986466035187820) (lf 14161191059)) (node (lf 4362575917) (lf 1135012667535654952) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 9298167925027583557696) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 1071971070926241872) (lf 2089211) (lf 2089211))) (node (node (lf 15033958558) (lf 112163272900684) (lf 15033958558) (lf 15033958558)) (node (lf 8412634141899923931268) (lf 7527136367765052981292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 9372062999808240975958) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 6051171644292049518604) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3457393) (lf 1062950677062189076) (lf 1204363)) (node (lf 34637770711055) (lf 9297933719155262193694) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 1144009971320078382) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735147) (lf 698140415546802196) (lf 8523735147) (lf 8523735147))) (node (node (lf 3020005381) (lf 95668450738216) (lf 7674737337554715590692) (lf 3020005381)) (node (lf 105015777091751) (lf 9371909846634584522782) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951382) (lf 9150503894947532996662) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975162455) (lf 1130534359494672422) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 98966046916740) (lf 1144013272338382900) (lf 9076734941847163109446) (lf 98966046916740)) (node (lf 1564735) (lf 117653516173352) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 9371954905720602493000) (lf 6375989279) (lf 6375989279)) (node (lf 17114783983) (lf 1099008061853302892) (lf 17114783983) (lf 17114783983))) (node (node (lf 125906229502117) (lf 136347495546947) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 918828887621337132) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 747682759421771784) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 9002749775282748817420) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 7231862349700968775702) (lf 9463472261)) (node (lf 532527) (lf 810734799982854174) (lf 532527) (lf 532527)) (node (lf 100949364644900102929465414) (lf 819754093462863924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976913) (lf 1130534358286712852) (lf 7449976913) (lf 7449976913))) (node (node (lf 43432789794823) (lf 123158389325864) (lf 936849888703545382) (lf 43432789794823)) (node (lf 9076653868811560468630) (lf 1008900880973791272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 991317) (lf 9298276005921082507318) (lf 991317) (lf 991317)) (node (lf 135805995245751) (lf 138005085356148) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782210711) (lf 105564055650368) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 1135043453861691432) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 9371954907919625748556) (lf 827459) (lf 827459)) (node (lf 139654890193088) (lf 7674512142180183867400) (lf 139654890193088) (lf 139654890193088))) (node (node (lf 127005338427527) (lf 138549404860500) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120437257) (lf 1144008871808499756) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1098963530357309448) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 6051198666989325418510) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543626759) (lf 136350381572163) (lf 1071957876451164182) (lf 1543626759)) (node (lf 64324987297813) (lf 864777995108745246) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 9371864822732938641460) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1098963531296833558) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171597) (lf 963864889196724268) (lf 9076861025044543668262) (lf 1171597)) (node (lf 1548459) (lf 918833285130780712) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 105558754050112) (lf 2056415) (lf 2056415)) (node (lf 16712130805) (lf 936857584546742342) (lf 16712130805) (lf 16712130805))) (node (node (lf 6241296397) (lf 1144019869408149568) (lf 6241296397) (lf 6241296397)) (node (lf 680003) (lf 810742496564248620) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1135043453861691470) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 936849886690279432) (lf 3178761) (lf 3178761))) (node (node (lf 7046766601) (lf 1135030259721961539) (lf 7046766601) (lf 7046766601)) (node (lf 128106595131529) (lf 819750794927980590) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080093896) (lf 891797947766325260) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457357) (lf 9076536752677232869390) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 7674584206371291693076) (lf 90119)) (node (lf 130303739076749) (lf 1116979577059868702) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 9371846805035894243374) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 882790748645785614) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490004103) (lf 1116982328389730334) (lf 8707610890496253411364) (lf 13490004103)) (node (lf 9002839869819446395028) (lf 963857187447881758) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986667543) (lf 864791189248278582) (lf 7986667543) (lf 7986667543)) (node (lf 1135043461982863540) (lf 138001058676774) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1220629) (lf 1135014320159031342) (lf 8560181070686570725444) (lf 1220629)) (node (lf 499765) (lf 109956800512040) (lf 499765) (lf 499765)) (node (lf 16980386013) (lf 9372081002112122585152) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 1107999867945271376) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 352291) (lf 1008918479804039244) (lf 352291) (lf 352291)) (node (lf 47834058006599) (lf 8265006130714777223212) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 9372081019704308629600) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 7231790286609372577804) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3228021) (lf 8560172037099036901396) (lf 7158066364012550996100)) (node (lf 131404458746023) (lf 7527055295275178770462) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 1135002771931168814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324303) (lf 138001058529300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11610988683) (lf 100066497314856) (lf 9002902910864219226148) (lf 11610988683)) (node (lf 135802102669479) (lf 9298275992726942973982) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272597) (lf 1135007169977630774) (lf 6510272597) (lf 6510272597)) (node (lf 113038991888536552793096246) (lf 138001864130628) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3691241495) (lf 100066497560630) (lf 8781695128555888640080) (lf 3691241495)) (node (lf 8523358271) (lf 117653516222504) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 1008918473160114252) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 1099009161364930670) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026919682631049378) (lf 139646433083459) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453701) (lf 9298077842039919706156) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 882790748243132424) (lf 7449927719) (lf 7449927719)) (node (lf 3391797) (lf 936849886958714892) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 8707601875600417259542) (lf 10000375941)) (node (lf 532521) (lf 9297969747952281223198) (lf 532521) (lf 532521)) (node (lf 53331750412365) (lf 7896071253637961613364) (lf 53331750412365) (lf 53331750412365)) (node (lf 909393) (lf 738675561106538518) (lf 909393) (lf 909393))) (node (node (lf 9961593105863866925062) (lf 783720896249823267) (lf 7305793449980110340134) (lf 9961593105863866925062)) (node (lf 136902151184565) (lf 864786790262095912) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691900407449786155080) (lf 900825484228100160) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 135805189939383) (lf 1130512371275055172) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963870386419851410) (lf 105564055699520) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581121) (lf 7527055302971760164908) (lf 1581121) (lf 1581121)) (node (lf 876611) (lf 117653516222542) (lf 876611) (lf 876611)) (node (lf 3162371) (lf 828752500516749320) (lf 3162371) (lf 3162371))) (node (node (lf 1035923583015338118) (lf 139648916504660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047094345) (lf 9150593961442522431532) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 698136016963354636) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 6124994650483552600078) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764917767) (lf 810737553727979550) (lf 8781532967083465801750) (lf 4764917767)) (node (lf 11363716799950764670996) (lf 9150449838557864919070) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14430134419) (lf 1116991671688085556) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415253) (lf 138001058660388) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1712271) (lf 1008913530458210348) (lf 1062957276547874884) (lf 1712271)) (node (lf 1564843) (lf 1116991671687872552) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1135012667535769664) (lf 1728667) (lf 1728667)) (node (lf 16712130745) (lf 1062958374113345606) (lf 16712130745) (lf 16712130745))) (node (node (lf 156136825651212) (lf 109956397858851) (lf 156136825651212) (lf 156136825651212)) (node (lf 1728707) (lf 9297969755648862617644) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1117010363385823316) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 7305793433487435923464) (lf 3178765) (lf 3178765))) (node (node (lf 11611234443) (lf 1135043456478969976) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 9150404811357684154414) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 1044920335097200652) (lf 16040960235) (lf 16040960235)) (node (lf 3178833) (lf 936849887092932622) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 828753600833699860) (lf 1138821)) (node (lf 1062944631225090188) (lf 6641602572536254922782) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 8265060175009817395246) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 1130517865209397262) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2885787659) (lf 1135014319085289502) (lf 936849888569327652) (lf 2885787659)) (node (lf 65424633258007) (lf 963857187447930910) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 9150449851752004452406) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 1130512369261789222) (lf 2023543) (lf 2023543))) (node (node (lf 696341) (lf 98966985932852) (lf 9076734940747651481668) (lf 696341)) (node (lf 1024061) (lf 1135017065582231592) (lf 1024061) (lf 1024061)) (node (lf 6510338135) (lf 1144024264971239496) (lf 6510338135) (lf 6510338135)) (node (lf 16980484317) (lf 1071984265065775208) (lf 16980484317) (lf 16980484317))) (node (node (lf 1400995) (lf 1144026466477916236) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 7527172396562072010796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 130852286586990) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 7674521151578461880332) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3211639) (lf 8560226080294565445652) (lf 2483101701)) (node (lf 1071952929991475342) (lf 8264925058224903012382) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806791) (lf 9298122879135705120814) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203773485231) (lf 1130512368053829652) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13758472325) (lf 112163272884264) (lf 8781587017975575740452) (lf 13758472325)) (node (lf 105015642742935) (lf 810742494416699432) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967255) (lf 1135007169977679926) (lf 8120967255) (lf 8120967255)) (node (lf 136905775538359) (lf 138002669437008) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47830836371475) (lf 1116992774085738550) (lf 9003074071839315427408) (lf 47830836371475)) (node (lf 4228243487) (lf 139646433132584) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 963882476215369804) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114800353) (lf 1108019659154571380) (lf 17114800353) (lf 17114800353))) (node (node (lf 1368103) (lf 117653516222531) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1008900880974069804) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118569510) (lf 936833943771676680) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424567) (lf 8560172032700990390284) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 7231871356900223533078) (lf 13221666949)) (node (lf 12282405043) (lf 7527091324072197799966) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 9371810779537410097204) (lf 5436448841) (lf 5436448841)) (node (lf 860241) (lf 882790749182656534) (lf 860241) (lf 860241))) (node (node (lf 11745222795) (lf 900814488306286627) (lf 8560181054193896308774) (lf 11745222795)) (node (lf 136352328261812) (lf 95663149137960) (lf 136352328261812) (lf 136352328261812)) (node (lf 12765696389844770111562) (lf 9298059838636526469184) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9150697582724241866934) (lf 1130531062973005892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 188437) (lf 1008911880586788928) (lf 188437) (lf 188437)) (node (lf 12953559225) (lf 8264925065921484406828) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 139646433132622) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 8707601867903835865096) (lf 3227907) (lf 3227907))) (node (node (lf 22542605918217) (lf 1008923977362178134) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 9372080991117006307372) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 698140415009931276) (lf 7047028777) (lf 7047028777)) (node (lf 3342661) (lf 828752500919402510) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 900809546275553310) (lf 8707800033984021921814) (lf 11208302727)) (node (lf 134702322573477) (lf 900806792530427934) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852433491) (lf 1008905279020630068) (lf 7852433491) (lf 7852433491)) (node (lf 66528305913909) (lf 1130512369127571492) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1712265) (lf 1144008874291871788) (lf 1044949475108126800) (lf 1712265)) (node (lf 1466523) (lf 1008906378532012072) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 1116998268757901376) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 1098987171132375110) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1288081174635470870) (lf 109964249694280) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 97926681079912863791333380) (lf 819749695416352812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1135030259721961556) (lf 7315726437) (lf 7315726437)) (node (lf 3211535) (lf 9076680864566774104072) (lf 3211535) (lf 3211535))) (node (node (lf 15771984011) (lf 1144052852273938499) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 864786791201767470) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1071941932861472780) (lf 16040943787) (lf 16040943787)) (node (lf 3211609) (lf 7674737325460087685134) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 9002758786880050085908) (lf 1138823)) (node (lf 3154436111) (lf 774706002963824670) (lf 3154436111) (lf 3154436111)) (node (lf 130306960662733) (lf 963865983540903982) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 1071941932995690510) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7453250302387237781643) (lf 94568939094056) (lf 7305793448880598712356) (lf 7453250302387237781643)) (node (lf 11437512780695877238806) (lf 1144001175227105310) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976533143) (lf 7896107283534492270646) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440148023) (lf 1130531060959739942) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 98966046916740) (lf 1008905283517022260) (lf 8560226107782356140102) (lf 98966046916740)) (node (lf 12685058221) (lf 1008918473160097832) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 1135017065582329928) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544902529118) (lf 1108013062084804712) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274378863047984037892) (lf 117658683621454) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118210990497927) (lf 8265042159511796252716) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 1130484879457419272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 7305649320498383061004) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3342711) (lf 9003056024455457079316) (lf 4630618117)) (node (lf 4362461229) (lf 7084360459103108497438) (lf 4362461229) (lf 4362461229)) (node (lf 43435743043599) (lf 9371954891426951331886) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407344877742) (lf 1130531059751780372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1171471) (lf 117660831105064) (lf 9003056033251550101540) (lf 1171471)) (node (lf 9076653869361651925158) (lf 918828887084204072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510256201) (lf 9298122883533751631926) (lf 6510256201) (lf 6510256201)) (node (lf 136905775440055) (lf 138004548485228) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118208171532435) (lf 1144021519950659638) (lf 9076870070726705397868) (lf 118208171532435)) (node (lf 12953575599) (lf 1144031961552699432) (lf 12953575599) (lf 12953575599)) (node (lf 1843421) (lf 1144026463994544204) (lf 1843421) (lf 1843421)) (node (lf 16980582593) (lf 7231763262812585050120) (lf 16980582593) (lf 16980582593))) (node (node (lf 88859811120682653817520134) (lf 123158389325908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528713) (lf 963864884029325356) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 1062934733338279944) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 8707800028486463782924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 9076545764274534137878) (lf 1006706695)) (node (lf 16308953267) (lf 9297978755151535980574) (lf 16308953267) (lf 16308953267)) (node (lf 14027432137) (lf 9298059832039456702516) (lf 14027432137) (lf 14027432137)) (node (lf 7852679251) (lf 1044920335768289302) (lf 7852679251) (lf 7852679251))) (node (node (lf 96217938911371) (lf 94568939372588) (lf 9002947947960004640806) (lf 96217938911371)) (node (lf 1007679) (lf 1135002771930857512) (lf 1007679) (lf 1007679)) (node (lf 2056413) (lf 8265060184905422045248) (lf 2056413) (lf 2056413)) (node (lf 66528440393833) (lf 1130534361507938372) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302683) (lf 1116998268757762112) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 7084360466799689891884) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 1144031961552699470) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 8560036922513145774088) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241161) (lf 1144031966183538774) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 8264952088618760306734) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425608) (lf 1130494775330652172) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260743) (lf 8560027918612425900046) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 89620801503262) (lf 8781695096670051434518) (lf 13355835527)) (node (lf 101716973625493) (lf 9298059819944828796958) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 9298122882434240004148) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028083) (lf 1130531060825522212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 900815593925050414) (lf 1107999869891428432) (lf 3422724115)) (node (lf 2056347) (lf 105558753935400) (lf 2056347) (lf 2056347)) (node (lf 794717) (lf 9150548936441364922432) (lf 794717) (lf 794717)) (node (lf 1040507) (lf 1044949473161969744) (lf 1040507) (lf 1040507))) (node (node (lf 1581215) (lf 1135017070347386952) (lf 1581215) (lf 1581215)) (node (lf 112713432342661) (lf 9150404810258172526636) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 1144052852273938516) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 8781587002582412951560) (lf 3375389) (lf 3375389))) (node (node (lf 7315234853) (lf 810734797835272222) (lf 7315234853) (lf 7315234853)) (node (lf 13758980235) (lf 9298023799943902789678) (lf 13758980235) (lf 13758980235)) (node (lf 8389501035) (lf 1107970729880502284) (lf 8389501035) (lf 8389501035)) (node (lf 3473755) (lf 9076861011850404134926) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 828752501322055700) (lf 90117)) (node (lf 130303739125925) (lf 86867056066590) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 7896107279136445759534) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429645) (lf 1130494775464869902) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1122313) (lf 963859941058854942) (lf 7305658340891777351716) (lf 1122313)) (node (lf 6936804533563976614036) (lf 9298077834343338311710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7986667603) (lf 9372080995515052818484) (lf 7986667603) (lf 7986667603)) (node (lf 139104664461493) (lf 1098968479434702884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 107214061338670) (lf 1099008063799459948) (lf 12013723795)) (node (lf 532541) (lf 1144019866924613672) (lf 532541) (lf 532541)) (node (lf 761933) (lf 9371954901322555981888) (lf 761933) (lf 761933)) (node (lf 2056435) (lf 1130534362313244752) (lf 2056435) (lf 2056435))) (node (node (lf 1335331) (lf 112163272949836) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 864785691690139692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 9372081014206750490710) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 7674485122781442850828) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1071957876316946452) (lf 1597579)) (node (lf 61026049777679) (lf 9371720695450234617886) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 963865983540953134) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 738675560972320788) (lf 8523735119) (lf 8523735119))) (node (node (lf 5167489029) (lf 107214061027368) (lf 8560181053094384680996) (lf 5167489029)) (node (lf 105015777091735) (lf 9150593953745941037086) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 9371864823832450269238) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975031351) (lf 1098969578946330662) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12080816260) (lf 1144013269854871604) (lf 9076843028238220197958) (lf 12080816260)) (node (lf 4362592311) (lf 123151745400872) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 9372062992111659581512) (lf 8523603999) (lf 8523603999)) (node (lf 17114783967) (lf 1130537662727225452) (lf 17114783967) (lf 17114783967))) (node (node (lf 125905692565637) (lf 136352529055822) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 7896125292435443646508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1130494775062216712) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 9076536751577721241612) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 7305649325995941199894) (lf 10000343173)) (node (lf 4362444841) (lf 7896017198347805163550) (lf 4362444841) (lf 4362444841)) (node (lf 100949364644900102929465358) (lf 8264961099116549947444) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909421) (lf 1130537656821645332) (lf 909421) (lf 909421))) (node (node (lf 43433863667727) (lf 136350381572136) (lf 1044936279760633894) (lf 43433863667727)) (node (lf 106115288719541) (lf 1135001672419213352) (lf 106115288719541) (lf 106115288719541)) (node (lf 794697) (lf 9372062982216054931510) (lf 794697) (lf 794697)) (node (lf 140204310323415) (lf 135252279517302) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782145159) (lf 105558351306816) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819226783) (lf 1144052852273938472) (lf 12819226783) (lf 12819226783)) (node (lf 942183) (lf 9298276018015710412876) (lf 942183) (lf 942183)) (node (lf 139654889996480) (lf 828744803935240200) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 127005875298439) (lf 138546787287107) (lf 127005875298439) (lf 127005875298439)) (node (lf 7047028805) (lf 8265105209906579554348) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 1130537656016338952) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 7674512145478718750734) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 774708756708950046) (lf 1107986673470193686) (lf 2617368583)) (node (lf 11363464594523139899412) (lf 864777995511398430) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5839167571) (lf 98961684283444) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 747687708499165220) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026924173) (lf 963877534184423468) (lf 891820490707484740) (lf 14026924173)) (node (lf 1548443) (lf 98961684070440) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 963875879145553984) (lf 1826971) (lf 1826971)) (node (lf 136905775554793) (lf 1130517868967493702) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 156134677839884) (lf 1144019866924638272) (lf 156134677839884) (lf 156134677839884)) (node (lf 1614019) (lf 7896017206044386557996) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1144050653250650190) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 1044936277747367944) (lf 3211529) (lf 3211529))) (node (node (lf 1400875) (lf 1135030264486920288) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 819750795330633774) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080077512) (lf 1130512367516958732) (lf 136355080077512) (lf 136355080077512)) (node (lf 3490125) (lf 7674593210272011567118) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3539297) (lf 8560027921910960783380) (lf 548875)) (node (lf 130304812884109) (lf 1134993975837786142) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 918829986730311726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 891797947900542990) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490004101) (lf 1116979577060089886) (lf 9002758795676143108132) (lf 13490004101)) (node (lf 9002857884217955877012) (lf 1008893184392675358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003847) (lf 864791189650931766) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117027414004498612) (lf 882796796832153638) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 172051) (lf 1144021519413788718) (lf 8560226106682844512324) (lf 172051)) (node (lf 8389107765) (lf 963880277192015912) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 918844280381472840) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675216444) (lf 1130538760359821392) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 417827) (lf 1117004870861127756) (lf 417827) (lf 417827)) (node (lf 56630151012359) (lf 9150449846254446313516) (lf 56630151012359) (lf 56630151012359)) (node (lf 15638241445) (lf 85221547401228) (lf 15638241445) (lf 15638241445)) (node (lf 3473695) (lf 7674512144379207122956) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3277173) (lf 8781532965983954173972) (lf 1089541)) (node (lf 131403384938639) (lf 783713201815928862) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 1144009971320127534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030076637231) (lf 882790749048438804) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 13758472331) (lf 105564055535656) (lf 9076689887159191650340) (lf 13758472331)) (node (lf 135802102669463) (lf 9372062969021915398174) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120885333) (lf 1144014369366589494) (lf 8120885333) (lf 8120885333)) (node (lf 113039213253971785714155574) (lf 108864000450630) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 5838725143) (lf 100061195821110) (lf 9003056057440805912656) (lf 5838725143)) (node (lf 4228309039) (lf 123151745450024) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 1117004865827618892) (lf 14967038111) (lf 14967038111)) (node (lf 17114833145) (lf 1130537662861443182) (lf 17114833145) (lf 17114833145))) (node (node (lf 1026915284114751620) (lf 139651063988302) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528773) (lf 9371864818334892130348) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 1130511267736879112) (lf 7986798663) (lf 7986798663)) (node (lf 3424565) (lf 1044936278015803404) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 8781388851895389683734) (lf 11074117765)) (node (lf 1466419) (lf 9371756724247253647390) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 8265006135112823734324) (lf 5436465229) (lf 5436465229)) (node (lf 7315726417) (lf 747682760361295894) (lf 7315726417) (lf 7315726417))) (node (node (lf 9961593105864873598986) (lf 783720904101576748) (lf 7674728331454972461094) (lf 9961593105864873598986)) (node (lf 105565532897460) (lf 900815587817930792) (lf 105565532897460) (lf 105565532897460)) (node (lf 778333) (lf 7896107289032050409536) (lf 778333) (lf 778333)) (node (lf 9372063017957968363734) (lf 936856485035114564) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 963870385950048390) (lf 105558753960000) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 175926223028284) (lf 783720898397323308) (lf 175926223028284) (lf 175926223028284)) (node (lf 942147) (lf 123151745450062) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 7231862342004387381256) (lf 3187075) (lf 3187075))) (node (node (lf 1035927981061849222) (lf 139646433132611) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416009) (lf 9298167914032467279916) (lf 5436416009) (lf 5436416009)) (node (lf 7047258153) (lf 1130481581190922252) (lf 7047258153) (lf 7047258153)) (node (lf 3227973) (lf 7674521152677973508110) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4765048839) (lf 819744752982736926) (lf 7674737329858134196246) (lf 4765048839)) (node (lf 101716973740197) (lf 9298023791147809767454) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 1135006070466002996) (lf 16309182611) (lf 16309182611)) (node (lf 68727329415221) (lf 882795697320525860) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1155209) (lf 1116987276527599660) (lf 1098986073566904388) (lf 1155209)) (node (lf 1564827) (lf 1135006070465789992) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1144019866924728384) (lf 2056395) (lf 2056395)) (node (lf 136905775456441) (lf 1130533262130511942) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302559) (lf 109962102161480) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9371756731943835041836) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1135024762163740756) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 7674728314962298044424) (lf 3195149) (lf 3195149))) (node (node (lf 15772000427) (lf 1135043458626453624) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 9371765740242601426990) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 1130531059214909452) (lf 15906726091) (lf 15906726091)) (node (lf 3260753) (lf 7305793436785970806798) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 7231871355800711905300) (lf 1204357)) (node (lf 1062952877763674252) (lf 7084324430306089467934) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 112713566560397) (lf 9150503890549486485550) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 1044920335231418382) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9597722763) (lf 1144003926154002462) (lf 1044936279626416164) (lf 9597722763)) (node (lf 65424633159703) (lf 1008893184392724510) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 9298023804341949300790) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511283) (lf 936839992360697894) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 5704687637) (lf 98961684193332) (lf 8781695121958818873412) (lf 5704687637)) (node (lf 12953559221) (lf 1144024264971190312) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 963880277192114248) (lf 6510338127) (lf 6510338127)) (node (lf 16980484285) (lf 1130534363923857512) (lf 16980484285) (lf 16980484285))) (node (node (lf 1466531) (lf 1144026468625399884) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 900814488709169196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 698134917183275016) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 6125057699778824273932) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 8707800032884510294036) (lf 4630585349)) (node (lf 1071961176664260750) (lf 9150368773764572102686) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523106831) (lf 9371909855430677545006) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773452463) (lf 936833944576983060) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758734477) (lf 13086867496) (lf 9002947946860493013028) (lf 13758734477)) (node (lf 135802505322663) (lf 819749693805658152) (lf 135802505322663) (lf 135802505322663)) (node (lf 794711) (lf 1144014369366638646) (lf 794711) (lf 794711)) (node (lf 140204444672215) (lf 127555698122856) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832446984211) (lf 1135007172595253302) (lf 9076861048134287851600) (lf 47832446984211)) (node (lf 8523341871) (lf 1008923970718318632) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 1008918473160163404) (lf 15101321425) (lf 15101321425)) (node (lf 17114800321) (lf 1130538762775740532) (lf 17114800321) (lf 17114800321))) (node (node (lf 30239724216359) (lf 117660831105108) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 1116987273641574444) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 1130517864806744072) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 7674737324360576057356) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 7674593214670058078230) (lf 13221798021)) (node (lf 12148170899) (lf 7896026205547059920926) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 7527172400960118521908) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479568) (lf 891797948437413910) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10671480967) (lf 900827139401121836) (lf 8560226090190170095654) (lf 10671480967)) (node (lf 516157) (lf 963865983540641832) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 9371846814931498893376) (lf 1827037) (lf 1827037)) (node (lf 9372063017957162926262) (lf 1062957274601717828) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 188425) (lf 1008911876090257472) (lf 188425) (lf 188425)) (node (lf 12953559225) (lf 9297942734051098345516) (lf 12953559225) (lf 12953559225)) (node (lf 1925349) (lf 1008923970718318670) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 828753600028393480) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241189) (lf 1117010366271782998) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 810743595673223214) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 738675560435449868) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162439) (lf 7231862345302922264590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 900827138461597726) (lf 8781587010278994346006) (lf 13355786375)) (node (lf 103916265447589) (lf 7896107270340352737310) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158293) (lf 1135006070466052148) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329300565) (lf 936838892849070116) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114358739894408) (lf 1144021519279570988) (lf 1062963873617641552) (lf 114358739894408)) (node (lf 2056371) (lf 900825483422728232) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 1135012667535818816) (lf 6510321749) (lf 6510321749)) (node (lf 16712016057) (lf 1130537660177088582) (lf 16712016057) (lf 16712016057))) (node (node (lf 1288081174635470862) (lf 1008916274136809507) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 97926681115941660810297348) (lf 819749695819005996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1144037459110920276) (lf 7852597349) (lf 7852597349)) (node (lf 3244303) (lf 7674737322161552801800) (lf 3244303) (lf 3244303))) (node (node (lf 8633859947400709554314) (lf 1144052856904466556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 864786791604420654) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 1130534357749841932) (lf 15772246187) (lf 15772246187)) (node (lf 3277145) (lf 8560226076996030562318) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 882806691967041556) (lf 1204359)) (node (lf 7449468967) (lf 7895981169550786134046) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 1008901980485697582) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 1130534357884059662) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1155085) (lf 94562496643112) (lf 7674728330355460833316) (lf 1155085)) (node (lf 11437512784544503480342) (lf 8265105202209998159902) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116066455) (lf 8265042165009354391606) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260759) (lf 1062940781927301158) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10000416900) (lf 1008905279020490804) (lf 8707800060372300988486) (lf 10000416900)) (node (lf 16980091061) (lf 1117004865827602472) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 1144024264971288648) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902398014) (lf 1130538761970434152) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274414891845003001860) (lf 117660831105102) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007083520135) (lf 9150485875051465343020) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892455) (lf 698140414741495816) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 7674584201973245181964) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 9076861015148939018260) (lf 2483200005)) (node (lf 385069) (lf 7379508364282998194206) (lf 385069) (lf 385069)) (node (lf 61028197556239) (lf 9372062977818008420398) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654017663150) (lf 1062934734143586324) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 25840603750411) (lf 123151745089571) (lf 9076843009546522525732) (lf 25840603750411)) (node (lf 9076653869361651925142) (lf 94563234840616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967253) (lf 9150593966940080570422) (lf 8120967253) (lf 8120967253)) (node (lf 136905775308983) (lf 130854233006190) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782145171) (lf 900825483422728227) (lf 9076897092324469669996) (lf 118209782145171)) (node (lf 17114341567) (lf 1117015860944044072) (lf 17114341567) (lf 17114341567)) (node (lf 1843409) (lf 9150548943038434689100) (lf 1843409) (lf 1843409)) (node (lf 16980385985) (lf 6051198663690790535176) (lf 16980385985) (lf 16980385985))) (node (node (lf 88859811120685952352403462) (lf 136350381572180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 1008900880974118956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1130533257969762312) (lf 16577847527) (lf 16577847527)) (node (lf 3375425) (lf 9002947933666353479692) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 3539327) (lf 936849887629803542) (lf 1543577607)) (node (lf 16308920467) (lf 9371765731446508404766) (lf 16308920467) (lf 16308920467)) (node (lf 15101206733) (lf 918833285667848244) (lf 15101206733) (lf 15101206733)) (node (lf 7986896979) (lf 1062934734277804054) (lf 7986896979) (lf 7986896979))) (node (node (lf 96217938911367) (lf 107213927071788) (lf 9076734924254977064998) (lf 96217938911367)) (node (lf 11585104751533025017898) (lf 1144009971319816232) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810587) (lf 9150503900445091135552) (lf 1810587) (lf 1810587)) (node (lf 8121147509) (lf 1098986071620747332) (lf 8121147509) (lf 8121147509))) (node (node (lf 1269907) (lf 1135012670153392192) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 7379508371979579588652) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1117015860944044110) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 8707610875103090622472) (lf 3514795) (lf 3514795))) (node (node (lf 2751766537) (lf 1117015860944044099) (lf 2751766537) (lf 2751766537)) (node (lf 128106595147913) (lf 9371756733043346669614) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355080093924) (lf 101165472776204) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293511) (lf 8707601871202370748430) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 107212987547678) (lf 9076843001849941131286) (lf 11208417415)) (node (lf 134702591025317) (lf 918821190637289502) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433429) (lf 9150593965840568942644) (lf 7852433429) (lf 7852433429)) (node (lf 136905641320629) (lf 1062939682415673380) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570207763) (lf 900815587818102830) (lf 1062977067757174888) (lf 5570207763)) (node (lf 9224227824150015983770) (lf 963875879145439272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 9298122889031309770816) (lf 6241820749) (lf 6241820749)) (node (lf 1007731) (lf 1130531063778312272) (lf 1007731) (lf 1007731))) (node (node (lf 1843359) (lf 1144024267454660680) (lf 1843359) (lf 1843359)) (node (lf 125907840311429) (lf 9297978762848117375020) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693637) (lf 9150593984532266614870) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 9002947931467330224136) (lf 3391773) (lf 3391773))) (node (node (lf 4094009357) (lf 864777994169024542) (lf 4094009357) (lf 4094009357)) (node (lf 15772246155) (lf 9371810776238875213870) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478797) (lf 698139315632504846) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490139) (lf 828744804740546580) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 7231862348601457147924) (lf 286725)) (node (lf 103915460010125) (lf 963857187447570462) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 8265042160611307880494) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 101165472792590) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 4899282953) (lf 1008895937332641822) (lf 7674593222366639472676) (lf 4899282953)) (node (lf 9002857885867424759972) (lf 9371864810638310735902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667591) (lf 7379562420672666271798) (lf 7986667591) (lf 7986667591)) (node (lf 1135043461982863588) (lf 1107975678689460260) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161207443) (lf 1008901984982138926) (lf 1108015263054217324) (lf 14161207443)) (node (lf 8389140541) (lf 918844280247222312) (lf 8389140541) (lf 8389140541)) (node (lf 1024093) (lf 9298276011418640646208) (lf 1024093) (lf 1024093)) (node (lf 2056427) (lf 1098992668690514000) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 963882483530252364) (lf 303139) (lf 303139)) (node (lf 1026932878448541828) (lf 864785692092792876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 9298276029010826690656) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 6051198665889813790732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3178869) (lf 1098979474081218580) (lf 1335443)) (node (lf 131403384971431) (lf 7084333437505344225310) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 1008901980485746734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 747682760227078164) (lf 8523735087) (lf 8523735087))) (node (node (lf 5167751181) (lf 98966985670696) (lf 8707755005684329529380) (lf 5167751181)) (node (lf 135802505339063) (lf 9298167906335885885470) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553853078) (lf 100061195911222) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113039213253971786519593046) (lf 1107976778201088038) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1237015) (lf 1144021519816441908) (lf 9076861042636729712710) (lf 1237015)) (node (lf 4362592303) (lf 136347495546920) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 9372081006510169096264) (lf 15101321431) (lf 15101321431)) (node (lf 17114718431) (lf 1108015261108060268) (lf 17114718431) (lf 17114718431))) (node (node (lf 125906229436549) (lf 138549404860494) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575395639430) (lf 8265060173910305767468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 101165472743432) (lf 7986864231) (lf 7986864231)) (node (lf 3309867) (lf 7674593209172499939340) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 7674584207470803320854) (lf 11074084997)) (node (lf 368681) (lf 8264952079822667284510) (lf 368681) (lf 368681)) (node (lf 1712209) (lf 864790089736650804) (lf 1712209) (lf 1712209)) (node (lf 7449944145) (lf 1107970730417373204) (lf 7449944145) (lf 7449944145))) (node (node (lf 9961448981879698046982) (lf 138549404860456) (lf 1062950678270148646) (lf 9961448981879698046982)) (node (lf 136901614297269) (lf 1144008871808172072) (lf 136901614297269) (lf 136901614297269)) (node (lf 991329) (lf 7527172407557188288576) (lf 991329) (lf 991329)) (node (lf 140204310323383) (lf 138005219573878) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 819742003734659206) (lf 107215269249088) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325167) (lf 7084333445201925619756) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 9372062994310682837068) (lf 843843) (lf 843843)) (node (lf 139654621561024) (lf 7231799291609604079624) (lf 139654621561024) (lf 139654621561024))) (node (node (lf 819750800901554310) (lf 138551552344148) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899512329) (lf 9150548925446248644652) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 1107970729612066824) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 8707529813608332689422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 878296495940796446) (lf 7674728322658879438870) (lf 4764852231)) (node (lf 11363716799950764785700) (lf 7896071241543333707806) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 102158438002440724053245970) (lf 963869282075787316) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 1130494776941264932) (lf 2007157) (lf 2007157))) (node (node (lf 1171593) (lf 1008900880973791267) (lf 936856486981271620) (lf 1171593)) (node (lf 2056381) (lf 963869282075574312) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1008911876090347584) (lf 1728715) (lf 1728715)) (node (lf 136905775554745) (lf 1044943975603830854) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 156136825323532) (lf 918844280247222307) (lf 156136825323532) (lf 156136825323532)) (node (lf 1630403) (lf 8264952087519248678956) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1144052852273938510) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 1062950676256882696) (lf 3293449) (lf 3293449))) (node (node (lf 90068884478223274941366282) (lf 1144037459110920259) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747652) (lf 7896026214343152943150) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925227) (lf 936833944040112140) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 8560036925811680657422) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 9002749779680795328532) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 1144001175226744862) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 918829987132964910) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 1130512367651176462) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 109960357789828) (lf 1134996726899245086) (lf 882806693040783396) (lf 109960357789828)) (node (lf 9002857885867424645268) (lf 1116979577060179998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 7896071254737473241142) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041812513980596) (lf 1130511269750145062) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5704425491) (lf 819754099167117364) (lf 8781587035567761784900) (lf 5704425491)) (node (lf 499757) (lf 1008916274136809512) (lf 499757) (lf 499757)) (node (lf 138553499295948) (lf 1008916274136858696) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050138345532) (lf 1062977065811017832) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351843) (lf 1135019267223158860) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768226848834) (lf 9298023798844391161900) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443613413) (lf 90170356359204) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 6051207673089068548108) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3309941) (lf 7674737328758622568468) (lf 872488965)) (node (lf 855780147877691534) (lf 783713202218582046) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898083468) (lf 8265105211006091182126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291535) (lf 1130511268542185492) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835723) (lf 112155286634531) (lf 8560226089090658467876) (lf 112711552835723)) (node (lf 100617327796375) (lf 9372080983420424912926) (lf 100617327796375) (lf 100617327796375)) (node (lf 712789) (lf 963870381587464246) (lf 712789) (lf 712789)) (node (lf 140204444672243) (lf 138001998348358) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5838921751) (lf 963870386754863158) (lf 9076843033735778336848) (lf 5838921751)) (node (lf 4228309023) (lf 136347495596072) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 1135019264605536332) (lf 17114587295) (lf 17114587295)) (node (lf 17114833121) (lf 1108016360619688046) (lf 17114833121) (lf 17114833121))) (node (node (lf 1026919682161262724) (lf 117653516222499) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 94563637772332) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 891797947497889800) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 1062950676525318156) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 9076536757075279380502) (lf 13221601413)) (node (lf 3691421747) (lf 7084369466302363254814) (lf 3691421747) (lf 3691421747)) (node (lf 5436465225) (lf 9150449850652492824628) (lf 5436465225) (lf 5436465225)) (node (lf 893033) (lf 101165472858134) (lf 893033) (lf 893033))) (node (node (lf 9961593105864873598982) (lf 878297596391964716) (lf 8560172046994641551398) (lf 9961593105864873598982)) (node (lf 136351858475188) (lf 918829986595848232) (lf 136351858475188) (lf 136351858475188)) (node (lf 761931) (lf 8265042170506912530496) (lf 761931) (lf 761931)) (node (lf 9372063017957968363702) (lf 1130517868833275972) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 963870386419851398) (lf 107215269298240) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575609) (lf 783720898799976492) (lf 12953575609) (lf 12953575609)) (node (lf 548899) (lf 136347495596110) (lf 548899) (lf 548899)) (node (lf 3195139) (lf 7674584199774221926408) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707295297670) (lf 139651063988308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 9371954890327439704108) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 698139315498287116) (lf 8121032777) (lf 8121032777)) (node (lf 3260741) (lf 8781325797102559870990) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 864780749256523806) (lf 8560181045397803286550) (lf 9597689991)) (node (lf 101716973740181) (lf 9371810767442782191646) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771729391762) (lf 1144013269854961716) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867093) (lf 891802896575283236) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14026907785) (lf 1116999921515298860) (lf 936857586492899398) (lf 14026907785)) (node (lf 2056383) (lf 1144013269854748712) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 963875879145603136) (lf 1663131) (lf 1663131)) (node (lf 16712114409) (lf 1071965573368102982) (lf 16712114409) (lf 16712114409))) (node (node (lf 1288063580368977934) (lf 109956397858883) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 46734412161093) (lf 7084369473998944649260) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1144031961552699476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 8560172030501967134728) (lf 3244301) (lf 3244301))) (node (node (lf 11745452171) (lf 1144050655733727352) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747592) (lf 7379562416274619760686) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726059) (lf 1062934733606715404) (lf 15906726059) (lf 15906726059)) (node (lf 3293523) (lf 7674728318260832927758) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 7674593213570546450452) (lf 1335429)) (node (lf 1062952877763625100) (lf 7379472335485979164702) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323589) (lf 9371864819434403758126) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 1130531059349127182) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624270987) (lf 1144001175226966046) (lf 1062950678135930916) (lf 13624270987)) (node (lf 11437260579116744491030) (lf 1116979577060229150) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 118211661586583) (lf 9371810780636921724982) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827109511255) (lf 1130517866820010022) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3556941829) (lf 963869287243235380) (lf 9076843027138708570180) (lf 3556941829)) (node (lf 12953559213) (lf 112155823800360) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 1008916274136907848) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 1099005862830047336) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 5637783619) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 900814489111822380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 698136016694919176) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 828752500785184780) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3277175) (lf 8781587009179482718228) (lf 1409392645)) (node (lf 1071961176664227982) (lf 9297942726354516951070) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 52232238784527) (lf 9150593962542034059310) (lf 52232238784527) (lf 52232238784527)) (node (lf 139654017663206) (lf 1130517865612050452) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112711552835717) (lf 10939433000) (lf 9076734923155465437220) (lf 112711552835717)) (node (lf 135801968320663) (lf 864785690750451752) (lf 135801968320663) (lf 135801968320663)) (node (lf 712777) (lf 8265105215404137693238) (lf 712777) (lf 712777)) (node (lf 140204444672183) (lf 138004280049768) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447049751) (lf 1144014371850010678) (lf 8781713156148537688168) (lf 47832447049751)) (node (lf 8523341855) (lf 1117010363385823272) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 1117004865827668044) (lf 1843423) (lf 1843423)) (node (lf 17114603713) (lf 828739306377019400) (lf 17114603713) (lf 17114603713))) (node (node (lf 88858040197222780681601030) (lf 123156241842260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 1135001672419491884) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 1044920334828765192) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 8707754992490189996044) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 8707610882799672016918) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 8264961087021922041886) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632502292552) (lf 900818887158333492) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1990771) (lf 936833944711200790) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 918828892922937388) (lf 8707800042780114944038) (lf 11745222791)) (node (lf 499763) (lf 1008901980485435432) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 918839882334961728) (lf 1810643) (lf 1810643)) (node (lf 9372058511608756486326) (lf 1130533261996294212) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 172041) (lf 1008913531800387648) (lf 172041) (lf 172041)) (node (lf 1581245) (lf 9371729710346070769708) (lf 1581245) (lf 1581245)) (node (lf 1990885) (lf 1117010363385823310) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 7231871349203642138632) (lf 3318163) (lf 3318163))) (node (node (lf 2751782921) (lf 1135024764781297750) (lf 2751782921) (lf 2751782921)) (node (lf 110514274869385) (lf 810743596075876398) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 1130493675819008012) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211591) (lf 7305649321597894688782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134610055) (lf 918823944785068062) (lf 9002947939163911618582) (lf 10134610055)) (node (lf 103916265447573) (lf 8265042151815214858270) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241820741) (lf 1144013269855010868) (lf 6241820741) (lf 6241820741)) (node (lf 68727329169461) (lf 1130517866685792292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 864786796906020910) (lf 1071971072872398928) (lf 1204243)) (node (lf 1400987) (lf 918839882200645672) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 1144019866924777536) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933496) (lf 1107994370387132486) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671546511) (lf 1008916280780783688) (lf 10671546511) (lf 10671546511)) (node (lf 97926681115943859833552900) (lf 7896026213243641315372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1135043453861691476) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 8560181037701221892104) (lf 3408153) (lf 3408153))) (node (node (lf 1417261) (lf 774706000279437342) (lf 1417261) (lf 1417261)) (node (lf 5302214667) (lf 7896071250339426730030) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023324234301610) (lf 1098963530625744908) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359067) (lf 8781587005880947834894) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 936849887495585812) (lf 1335431)) (node (lf 7449468943) (lf 8264916051025648255006) (lf 7449468943) (lf 7449468943)) (node (lf 130306960629957) (lf 1116988373153202222) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 1098963530759962638) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3020005387) (lf 107213926793256) (lf 8560172045895129923620) (lf 3020005387)) (node (lf 101717107957927) (lf 9150548917749667250206) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951430) (lf 918834384776822838) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975260727) (lf 1130533259983028262) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12080816274) (lf 1116991674574110772) (lf 8781587036667273412678) (lf 12080816274)) (node (lf 16980091053) (lf 1135019264605519912) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 9150593976835685220424) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544365527102) (lf 1071986464089030764) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274414894044026257412) (lf 123151745400899) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575462789314) (lf 9298059827641410191404) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 738675560167014408) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 8560027917512914272268) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 6125057705276382412822) (lf 4630683653)) (node (lf 4362461225) (lf 7527082316872943042590) (lf 4362461225) (lf 4362461225)) (node (lf 52232104501263) (lf 9372080992216517935150) (lf 52232104501263) (lf 52232104501263)) (node (lf 139654017630382) (lf 1130533258775068692) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 43432789794827) (lf 123156241842216) (lf 9076861023945032040484) (lf 43432789794827)) (node (lf 9076626847213796245654) (lf 94563637493800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794709) (lf 9298167919530025418806) (lf 794709) (lf 794709)) (node (lf 140204310421719) (lf 138004682702958) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488007) (lf 900827140743299136) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292335) (lf 1135030259721961512) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 9150593979034708475980) (lf 843877) (lf 843877)) (node (lf 16711950529) (lf 828743704423596040) (lf 16711950529) (lf 16711950529))) (node (node (lf 100617059360903) (lf 136347495596099) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416069) (lf 1116987273641623596) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 1071941932593037320) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 9076734909961325903884) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 13086867491) (lf 1044936278686892054) (lf 2617319431)) (node (lf 1482805) (lf 7379562407478526738462) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 8265060178308352278580) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 1071941933532561430) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206178758790) (lf 94568939421740) (lf 9003056034351061729318) (lf 783713206178758790)) (node (lf 1564861) (lf 864790088797028392) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 9298077853035035983936) (lf 1827027) (lf 1827027)) (node (lf 8121147497) (lf 1130537660042870852) (lf 8121147497) (lf 8121147497))) (node (node (lf 1269899) (lf 1135012667535679552) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 7527082324569524437036) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1135030259721961550) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 882806691161735176) (lf 3547567) (lf 3547567))) (node (node (lf 7046766629) (lf 1117015865977405536) (lf 7046766629) (lf 7046766629)) (node (lf 128107132035269) (lf 7084369475098456277038) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 138001058463756) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342663) (lf 8781388847497343172622) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 89620801552414) (lf 9076861016248450646038) (lf 13355901063)) (node (lf 134702591025301) (lf 918821191039942686) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 9298167918430513791028) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 1130533259848810532) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 918829992434565166) (lf 1071984267011932264) (lf 10134659219)) (node (lf 1548349) (lf 1008911876090232872) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 9371909865326282195008) (lf 8389369941) (lf 8389369941)) (node (lf 1007723) (lf 1062963871671484496) (lf 1007723) (lf 1007723))) (node (node (lf 15101075615) (lf 1144024269602144328) (lf 15101075615) (lf 15101075615)) (node (lf 1026932878649893058) (lf 9371765739143089799212) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693605) (lf 9371954913417183887446) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 9076734907762302648328) (lf 3440925) (lf 3440925))) (node (node (lf 7315234829) (lf 900806791724859422) (lf 7315234829) (lf 7315234829)) (node (lf 1053954476615417994) (lf 7527172397661583638574) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389501005) (lf 698140415144149006) (lf 8389501005) (lf 8389501005)) (node (lf 3539291) (lf 7674521155976508391444) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 7305649324896429572116) (lf 548869)) (node (lf 130304812884133) (lf 1008893184392364062) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 9298059828740921819182) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 138001058480142) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9740205152082650513412) (lf 1008893184392585246) (lf 8560036937906308562980) (lf 9740205152082650513412)) (node (lf 9002857885867424759956) (lf 86867056377886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839052823) (lf 7527136373262611120182) (lf 5839052823) (lf 5839052823)) (node (lf 9298276040563618513076) (lf 101166211096614) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7748434236364146507923) (lf 1135002774548742190) (lf 7674737355146901635140) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 109956397858856) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 9372062987713613070400) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 1130537660848177232) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 1008918477656555596) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 7896071249239915102252) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 9372063005305799114848) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 828743704692031500) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3195253) (lf 7674728321559367811092) (lf 1597587)) (node (lf 105015105872015) (lf 7379481342685233922078) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 1116988373153251374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 101165472841748) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797121270128132100) (lf 100059182333987) (lf 8781541981979301953572) (lf 9887797121270128132100)) (node (lf 101717107859607) (lf 9371954882630858309662) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1008906378532208694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113039213253971786519461942) (lf 107764488822852) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 2080563219) (lf 864791194952532022) (lf 8707908152260916215888) (lf 2080563219)) (node (lf 4362592287) (lf 138546787237928) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 112155823816780) (lf 17114603743) (lf 17114603743)) (node (lf 17114718399) (lf 1130538762238869612) (lf 17114718399) (lf 17114718399))) (node (node (lf 810742502000967812) (lf 138551552344142) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 9150503889449974857772) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 138001058430984) (lf 7449927751) (lf 7449927751)) (node (lf 3309875) (lf 882806691430170636) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 8560027923010472411158) (lf 13221568645)) (node (lf 532525) (lf 9150395795362336374814) (lf 532525) (lf 532525)) (node (lf 44535523156041) (lf 864790090139303988) (lf 44535523156041) (lf 44535523156041)) (node (lf 909417) (lf 1130538756333289492) (lf 909417) (lf 909417))) (node (node (lf 9961593097067773902854) (lf 139648916504616) (lf 1071957877524906022) (lf 9961593097067773902854)) (node (lf 136902151184567) (lf 810743593928343592) (lf 136902151184567) (lf 136902151184567)) (node (lf 991305) (lf 900825483825446976) (lf 991305) (lf 991305)) (node (lf 140204310192311) (lf 891820488761327684) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963857191810515078) (lf 105558753935395) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114325151) (lf 7379481350381815316524) (lf 17114325151) (lf 17114325151)) (node (lf 843811) (lf 9372081008709192351820) (lf 843811) (lf 843811)) (node (lf 138555109933248) (lf 7674521149379438624776) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 1035927981531652258) (lf 139646433132579) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 9298122878036193493036) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1130538755527983112) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 6051207674188580175886) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617434119) (lf 878297595452440606) (lf 8560172038198548529174) (lf 2617434119)) (node (lf 11363716799950764785684) (lf 8265006123018195828766) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16309215443) (lf 1008905279020580916) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867123) (lf 101166076878884) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14026924169) (lf 1008900885470511148) (lf 1044942878038360132) (lf 14026924169)) (node (lf 1564851) (lf 1008905279020367912) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1116998268757852224) (lf 2056403) (lf 2056403)) (node (lf 16712130793) (lf 1130531063107223622) (lf 16712130793) (lf 16712130793))) (node (node (lf 156136825651220) (lf 918844288233209928) (lf 156136825651220) (lf 156136825651220)) (node (lf 1663171) (lf 9150395803058917769260) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1008923970718318676) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 1071957875511640072) (lf 3326217) (lf 3326217))) (node (node (lf 11745468587) (lf 1144037463741677664) (lf 11745468587) (lf 11745468587)) (node (lf 936859236700815496) (lf 8264961095818015064110) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 1130517865075179532) (lf 7449976939) (lf 7449976939)) (node (lf 3457359) (lf 8781397854696597929998) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 9076536755975767752724) (lf 1106053)) (node (lf 1062952877763674276) (lf 6420241643651337650206) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 7896125293534955274286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 936833944174329870) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739467) (lf 1134993975838007326) (lf 891813892295540772) (lf 1006739467)) (node (lf 1499191) (lf 1144001175227056158) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 8265006136212335362102) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135043461982748852) (lf 891803996086911014) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 434197) (lf 864790095440904244) (lf 9002947964452679057476) (lf 434197)) (node (lf 8389107757) (lf 1117002666804314152) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1135017065582280776) (lf 1826911) (lf 1826911)) (node (lf 16980549869) (lf 1130533264412213352) (lf 16980549869) (lf 16980549869))) (node (node (lf 1368227) (lf 1135019269370642508) (lf 1368227) (lf 1368227)) (node (lf 98530627489893313900199942) (lf 9371810775139363586092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 129752774959212) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 828744804203675660) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3162487) (lf 8707754996888236507156) (lf 1409359877)) (node (lf 1071961176664260774) (lf 7895990176750040891422) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523139599) (lf 9150548926545760272430) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438094895) (lf 891797948303196180) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11610988677) (lf 112161125400616) (lf 8707800041680603316260) (lf 11610988677)) (node (lf 135801968418983) (lf 783720896249823272) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510272585) (lf 1008906378532257846) (lf 6510272585) (lf 6510272585)) (node (lf 136905775538391) (lf 114361558589520) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 30238650327059) (lf 1008906378532118582) (lf 8781713142954398154832) (lf 30238650327059)) (node (lf 8523341879) (lf 138546787287080) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1144026463994495052) (lf 1843297) (lf 1843297)) (node (lf 17114833089) (lf 1130538762373087342) (lf 17114833089) (lf 17114833089))) (node (node (lf 8412526040113556504708) (lf 117658683621460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 963864884029276204) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1130512367248523272) (lf 6912794663) (lf 6912794663)) (node (lf 3408183) (lf 7674728317161321299980) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 828753600967917590) (lf 11074183301)) (node (lf 92487031301390908245950482) (lf 7379517371482252951582) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223439) (lf 9298023803242437673012) (lf 6510223439) (lf 6510223439)) (node (lf 893009) (lf 138001058545686) (lf 893009) (lf 893009))) (node (node (lf 10671480971) (lf 864785697394393132) (lf 7674737338654227218470) (lf 10671480971)) (node (lf 136352328261814) (lf 95662746484776) (lf 136352328261814) (lf 136352328261814)) (node (lf 778315) (lf 9150485886046581620800) (lf 778315) (lf 778315)) (node (lf 9372063017957968232630) (lf 1044942876092203076) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1543675913) (lf 963877535526600768) (lf 1543675913) (lf 1543675913)) (node (lf 1581247) (lf 7895990184446622285868) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 138546787287118) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 8560027915313891016712) (lf 3219847) (lf 3219847))) (node (node (lf 2751782949) (lf 1008923970718318659) (lf 2751782949) (lf 2751782949)) (node (lf 7047028745) (lf 9298276000423524368428) (lf 7047028745) (lf 7047028745)) (node (lf 8121032745) (lf 1130484879725854732) (lf 8121032745) (lf 8121032745)) (node (lf 3293509) (lf 6125057700878335901710) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 864777994370547742) (lf 8560226081394077073430) (lf 10134560903)) (node (lf 99517816152213) (lf 900806792127774750) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933445) (lf 963869282075836468) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867061) (lf 891802894427799588) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1712269) (lf 1135014320024813612) (lf 1044943977549987910) (lf 1712269)) (node (lf 1466539) (lf 900819985864507432) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 1008911876090396736) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712114361) (lf 1130534361642156102) (lf 16712114361) (lf 16712114361))) (node (node (lf 1288081172555022350) (lf 109964249645128) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 97926090784102505085681668) (lf 7527091331768779194412) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1117015860944044116) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 9002893888271801679880) (lf 3162383) (lf 3162383))) (node (node (lf 15772016811) (lf 1144052854756982908) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249731208) (lf 7527136368864564609070) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 1130533258238197772) (lf 16040943819) (lf 16040943819)) (node (lf 3342675) (lf 8560172033800502018062) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 8560036929110215540756) (lf 1597573)) (node (lf 1433647) (lf 7527046288075924013086) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 95663149400110) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598572) (lf 1062934733740933134) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624500363) (lf 1144021518340046878) (lf 1071957877390688292) (lf 13624500363)) (node (lf 11437512784544503578646) (lf 1134993975838146590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653068487) (lf 900819986669961270) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827109511223) (lf 1044926383417786406) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5704687637) (lf 1008905279020367907) (lf 9076861041537218084932) (lf 5704687637)) (node (lf 16980123837) (lf 963882476215304232) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 1117002666804412488) (lf 6510338079) (lf 6510338079)) (node (lf 2089087) (lf 1130537662458789992) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 13086916686) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 7896107278036934131756) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 698139315229851656) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 7231862344203410636812) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3309943) (lf 9002947938064399990804) (lf 2483134469)) (node (lf 3154485289) (lf 9371729702649489375262) (lf 3154485289) (lf 3154485289)) (node (lf 61028331806735) (lf 9298167915131978907694) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983726) (lf 1044920335634071572) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828891447050372) (lf 13086916648) (lf 8781695104366632828964) (lf 918828891447050372)) (node (lf 7010591510958326464662) (lf 900814488306286632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 991319) (lf 9150548930943806783542) (lf 991319) (lf 991319)) (node (lf 136905775440087) (lf 129754721378412) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 100615985488019) (lf 1144014369366499382) (lf 9076861061328427384936) (lf 100615985488019)) (node (lf 12953575607) (lf 1135024762163740712) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 1135019264605585484) (lf 15101305041) (lf 15101305041)) (node (lf 16980582625) (lf 7674476113383164837896) (lf 16980582625) (lf 16980582625))) (node (node (lf 88859811084653856798556166) (lf 123151745450051) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 1144008871808450604) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 1130531058946473992) (lf 15638257863) (lf 15638257863)) (node (lf 3506491) (lf 8560226075896518934540) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3473791) (lf 8781397859094644441110) (lf 1105927)) (node (lf 12282388627) (lf 9150404802561591132190) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 8265042163909842763828) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913395) (lf 1130517865746268182) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745353871) (lf 918841537910636588) (lf 8781587019075087368230) (lf 11745353871)) (node (lf 516147) (lf 1116988373152940072) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 918839882737614912) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 1071964473856475204) (lf 2039929) (lf 2039929))) (node (node (lf 153933104447496) (lf 1116998271643877440) (lf 153933104447496) (lf 153933104447496)) (node (lf 1581241) (lf 6715425585324827770924) (lf 1581241) (lf 1581241)) (node (lf 1876163) (lf 1135024762163740750) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 7674593206973476683784) (lf 3326211) (lf 3326211))) (node (node (lf 7046766631) (lf 1144031964036055126) (lf 7046766631) (lf 7046766631)) (node (lf 128107132035271) (lf 7896017207143898185774) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 747682759690207244) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227975) (lf 7674584203072756809742) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 918841536971112478) (lf 9076734915458884042774) (lf 11208351879)) (node (lf 134702859493557) (lf 9150485867354883948574) (lf 134702859493557) (lf 134702859493557)) (node (lf 7852433477) (lf 9150548929844295155764) (lf 7852433477) (lf 7852433477)) (node (lf 112434528969722038816768052) (lf 1044925283906158628) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1543675923) (lf 900815587817930787) (lf 1098992670636671056) (lf 1543675923)) (node (lf 2056363) (lf 105558351282216) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 8265105220901695832128) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 1130538759688732742) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140077751713934) (lf 1117002671837872200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 8264961094718503436332) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 1144050653250650196) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 8560226073697495678984) (lf 3424537) (lf 3424537))) (node (node (lf 3020201997) (lf 783713199668396062) (lf 3020201997) (lf 3020201997)) (node (lf 15772262603) (lf 8265006131814288850990) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1130537656284774412) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 9002947934765865107470) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1044936278552674324) (lf 1597575)) (node (lf 25841409253391) (lf 9150359766565317345310) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 1135002771931119662) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1107970730014720014) (lf 1957999) (lf 1957999))) (node (node (lf 5167489035) (lf 95660598951971) (lf 9076680879959936892964) (lf 5167489035)) (node (lf 135802102669491) (lf 9298122870339612098590) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 8265060179407863906358) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 65428660084791) (lf 1071947981182058534) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 98966046916740) (lf 1135006073083625524) (lf 9002947965552190685254) (lf 98966046916740)) (node (lf 1135012671898681516) (lf 1144026463994478632) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8523604047) (lf 9298167929425630068808) (lf 8523604047) (lf 8523604047)) (node (lf 115457101795695841518534718) (lf 1130534364192292972) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413499013) (lf 123158389325902) (lf 99517413499013) (lf 99517413499013)) (node (lf 963880284776317062) (lf 918828887218683948) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 1130493675550572552) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 8781388846397831544844) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 828752501456273430) (lf 4630814725)) (node (lf 385065) (lf 810734799580200990) (lf 385065) (lf 385065)) (node (lf 61028197523471) (lf 7084369478396991160372) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696983726) (lf 1071941933398343700) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 25840603750407) (lf 123151745310760) (lf 882806693175001126) (lf 25840603750407)) (node (lf 9076653869361651826838) (lf 963864884028997672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696393) (lf 9371954895824997842998) (lf 696393) (lf 696393)) (node (lf 140204310421687) (lf 134152767889524) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532423) (lf 918839888039215168) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292319) (lf 1144037459110920232) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 9298167931624653324364) (lf 942181) (lf 942181)) (node (lf 139654890193120) (lf 7231790284410349322248) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 127005875364007) (lf 136352529055828) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 1135001672419541036) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1130534357481406472) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 9076861010750892507148) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 13086916643) (lf 1062950677196406806) (lf 4764803079)) (node (lf 64324987412501) (lf 7527136360068471586846) (lf 64324987412501) (lf 64324987412501)) (node (lf 123159329734856) (lf 9150503893848021368884) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662547) (lf 1130534358420930582) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722761) (lf 107213927120940) (lf 9076843010646034153510) (lf 9597722761)) (node (lf 1548467) (lf 900818886352863272) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 9371864829330008408128) (lf 1827019) (lf 1827019)) (node (lf 8121131113) (lf 1107993270875504708) (lf 8121131113) (lf 8121131113))) (node (node (lf 4093812749) (lf 1135014321366990912) (lf 4093812749) (lf 4093812749)) (node (lf 614467) (lf 810742496161595436) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1144037459110920270) (lf 1892547) (lf 1892547)) (node (lf 3383707) (lf 891813890416492552) (lf 3383707) (lf 3383707))) (node (node (lf 57727112224777) (lf 1135030262339436640) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 7379517380278345973806) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 882790748511567884) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391821) (lf 9002749776382260445198) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 86867056287774) (lf 828753601907441700) (lf 13356032135)) (node (lf 103915996881045) (lf 8265060166213724373022) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 9371954894725486215220) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 1071946881670430756) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013707411) (lf 918841538044854318) (lf 1099005864776204392) (lf 12013707411)) (node (lf 4362575925) (lf 1116998268757737512) (lf 4362575925) (lf 4362575925)) (node (lf 761941) (lf 9150593972437638709312) (lf 761941) (lf 761941)) (node (lf 2072827) (lf 1130533262801600592) (lf 2072827) (lf 2072827))) (node (node (lf 1843393) (lf 112161125417036) (lf 1843393) (lf 1843393)) (node (lf 918844288368394372) (lf 7379562415175108132908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564549) (lf 9298276023513268551766) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 9076861008551869251592) (lf 3473693) (lf 3473693))) (node (node (lf 59926403915789) (lf 918821190502776862) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 900815588220796974) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 738675560569667598) (lf 8389500973) (lf 8389500973)) (node (lf 3318163) (lf 8559964871516177481748) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f222a1c6ab0a861a9a95dc03325011b4e01992812166161c36952b9830e16b414981b8a5574aac85652b7830e16bc0dc52b58b7247e2959d0b1256316cc31c52af843206da956c35d030e16bc0dc8393051e11fc36852aba1224a6c9509085254e1bac15582cf02aa05e48e09008a553085c06e52a7a14216bc0c3805f216a4a5c3ed87d30ffe20f43cf87610372021c1498155005641149079008a54b0aac94d52a38fb64a1c0db52a18b724a7e848929da3f24a6e0a99044a5330124907529786ba16ac2428392a52b195c3545293801e006c08d5291825a0e4a947c373251b46ac3ea528b8f721f72944c27d023d4a1e3ff879e8ae315c42e9400580f6421403e90a10b5e01d47eb800300020014003821924da06dc0b587a10f721f741c9847f090a052415590b4a50b086c0db52838c2e158c342528186b615fc23b8372a44f3f5c0ba8148894b0d941ea92268947128c26e84a4a39301fc8e4527f8cba164c2b6527d88f20dca8aec36322b949ee1499270a4f316ac2488392a4ef1ffc3b242bf80de023215ec2bd05ce0afa93ac5870de2177a939c061011e0032938c18724c5172e41b879f030e14fc2e586a5036e1c5c937c2170c7549b60c38219036e0314935c79b24d320cc3b952678026003c0a25265801e051a931c5a300ce06e2930c65d0dca1b421cec36507390a3603c83a085130a3416f8288a4bf453c0b851a980fe46a2347c3dd060316242ec414d829a313c1878b58829b0c1417f830116d105260a6801b02911a260c6804b034d187634785550d11186e30e85530c35497622b85070859496e2d085d2a4b30cf415b525781fa051a92ac58f2329494e41e87d3072107fe2d085a3219d06660c2803703fe0662928c65d2491493e07e811e8da7197434546cf8d9e157436941cd8b860732926c3392379492e1b185070709215614b88550f6320ec3d852498b761c8436652478d9a1b2c15a849e904f1f5441f882684db09b408c5245832207a4014522d80be48b2921c01d0ad949062d7839186ba0e4291fc35d00d60e4a415c81f105548f612882faa4770b8c17a820ca473014408d5237831e16fc2b652358c7a1d82919c5bf00e20722918c0870f231e44917c83f0ec51fa690d87e8a45b0d741c8922b810e1f4c41e8760a453079c1165227808e0e0a330c56d0e06198427752258b66176a911c18523420672910c3250695487e181834a8e1313dc384521d86b60dc21c6c35d0719486e41e87d2a433136c2768424a42f06140cc5215845a18e2909c35b0aea0efc1b8465f8e4a13bc32f8684a42315d41e185d2a41f03f408d520d865a04a40b8520b8662030c0b94605861e18143865209900e20243e0411d823a004c0915207831a01142ca827b03591d3e006874f0e99480603e9200a40b14c438e9203909e20023bbc83b0eed48061b2849b0b820e928ffc3450e5147f62c4837ca3f7162c2ee51f9831e0a9c0e551f78aee06628fac6a90a7e174a8f9c5870bb547c612c82faa3df094415c51ed80a2047a8f5d0f10dba43e28f4c0fd02951ca63808728a3cf0d8c0c68053005147961e991a2905b079c10647558eaa20b28f1ce1b1c3213ba8f0d1db1031477e2cb8053070147763ff87cea3b720fc3c851d987ae468e2db91d68133057404c47f3903e1fca3c2d1a30f090e7e1b2839ea3af0d941d051d58b7a474e2e2822ea3a3063c8e851c986ca47228e8c1cb0b7217141f551cf8a2e14845d851bfa37e1e128adc61f04651e2e3ac878a8ebf1d7c3c247098dee1c223f3d15b0fcd47362f48634a3971c040e685bf0b861ca28e4c5c50741471e2e181caa38b063c0e651c3820605128e0c0fd02891f963f291bf90a220028dec1e7046546ee1b283a4a373469429851b786ca17141d251b5831e17140e651b38a0e115c21251b18f961db6419876c9a871cbc3998d42a35f21443f251ad8a0e10928d5c83f0f9146a62e281caa34f1dec40147598eb21f9a3afc75f100214c28d2c8431005468e4288840a3431f3c3ff8794a33f142c215519d862a45fa3f8c7c9107e1fc28cdc7ab10761df28ccc7c9107e20628cbc66f06161c2a8cac5e90c2d464e3d5883b108d46462dd86348bc7079c11745e18bc215442f1518f8aba158c31a518d8aa2154c31a518b8eb6212a8c4c09b0bee45fa8c3c5bb0d9920863ac8820a2d70c348b55185909e21028c1c6f90a3e188c38c5177861245da8c0c19103260bea8bec6f90a3e0ca4311917d069545fe0f38212a2fb452438e517b87f213ba8bcc6ff063a184c38a515f8dee457a8bbc6f70a0a19bc3855175a2c60d2a3d1c7bd0ef721143bd474b8e961e8c0f25173863208323d4c8450f5145c61b3836909dd45be1359166a2db01f41d0516b8a0a17fc386516984a2459e0f3831905f545962828166a2c7210c3de5161849a0a5a8afc5050e1545762c983828f871e3c31ec83d0f2d18ee31d855b0c791d763ae87c2901b1d2c406854ea2b7208c42b5159868a0ce43a04843908a210a8a9c6f922a5455e3dd915590a21e128a9c5210c460cd438e915182e6453e42c878d90121e32427c851109d453604d8212a2970c641075149909e21443dd47818a26145c546475b8eb61e028a3c44f0a2614c28a2c4f90606059a8a1c517064e05c28a0c3f7084544fe22784531a5544f62fa82f509dd) (ReplayFast.packedGroup 6 0x1d9414791c102d605d47eb926d0006021a3b2c5a3030e06e43d087b9103a20e48fa45cb800a168c0f087670eca1ee43ff881d0ba6191c2e590b0a53746a494d530580a200a2981c0050dae1b7c859865d2493492497a46d1800a0f3c0f0835d0b42017c1c987db0fa61ffc41e881b0ec247b436890b2a3db15cc36f925a874b00147a683cf03c24c2484892fb02a6411403e91a9210a168c1d287a10f7220740aa900901fa47a415590b50dba48442e9909b0ae642cc13e91eca353063c8d443a5800a168c1b281e126064c141d25309800a3d342e483ed000a07841e78b0b095a2c22983c48707254c162e285bd210a42c4942c18725094c0e002807f00f2421497c8fd6a5f7017497d818f21094c0600286d921664bfe13e835705a14bf62de92f4a5f7017402d9085208a46a615391a8a5f3168c95752f780f246ea94ec65d0b264a7297ac64721611a7e2e1869ea5e700143268647215e42c4978c5e90e4218d2961c051241d45b63ff8765010d42b603f91b6892f17a43878614800b4b0c00283a7215a16dc1b2916d258600141d381512012054c7a680730bc9124e24b8492a5df16dc963c365258d45b68b69044a5db0d9403e849b07454b1e1d383a0a40b145490252c3a15a4284963805725da1b5c9618f4d00de01c40369045210a3f5c0c385af21221bac37890b52166121c14986570d5220d440f879d043206ea976d0ad000a0e9c2f052c3a58e003c00f90a1000a0e9c85683af2586426a975c57f08fa19da973c16b028d4b1e8508005074e0ee41d58f4d0f67426c023808c8edf20f43b745e5808602321b8c175028d0c0642887b305b500161b8800500e63d3403e929a859b16dc2f2400586e2015c85690a1212200140378071208a421416685af0dae1bac37890b52166121c94b865705264b1a166c071210a01b47eb821900ae01bc82285af030e0d7424383930faa1f6c41f87ff0f921e7c0dd828f05260b3485a85b50602426c0a8900904fa42cc940803901d63e6a972c357059d00161b890a125ca42142d78f4d2122001497352e986320a2a002c0751fae015c0ea92af0f2e20f43b08005010d4abe0c381d5255d4b9e94d8f4ca5cb3d3403d9045001e006c0a7811b20114b262c292a4a583169c21f8390a51f158c31c474d82a241121b8c3711e9a42b43a6928b86ca16dc1ed83a0a4e7063c8d448338d524b243d0474da15a4b043a647738d76128a3a6d0a106e23d3485690910e9a411495a90850ee60f8484d80eb1f3600e494547738e9a411495a9085011a00ac020928b1f351d361ae8069251e0f8484d8151090e40240758f9b007203947eb808f0ee642142d7874d04320e4c09392730fad1dce034835d1cea39cc0c785b90396072415482a1053a085c85a92790faa1f5c41f88330f921dcc94080c9216610fc13e90b105a208941a882faa51f01a41ae808d002a00ac02380430082426c8048f9b01ee03947eb874d210a16e40e585df24ea0aa42b790b3216a11f49479278a51716bc035818706ba03947eb808f04324b941678179028a052407a847f001a0e4c9458756a5cb16bc0c3828f055606ec85a87a125164a5a939c8330ee603123a6c5af00d6061c1ae808f043249cc3ab87530e9a1ee43ff883f0fba1e7c3b88393037604d4062438386c60e0a971c39125c3032496fd2690fad4b762a98638a5b716d42ed52d989ca137c24e52d785c208b2180c3e106014b562108384a5430d8c02692a0a58f1f6c96386a8a5a709d416852d184fa0b42967c2ab059d4b3613e811ca58b157c2b08028a5670d741499279256e4a1e94387daa55b0d942c2804d07a64a8621083808bcb16249504493892613ba1b8d0ad06e24b042f292c50ade4a9e2dc85da8bcb4b042f246ab80be4a5a2f2c5e525661aaa159c70f0e810abe15782b305f51aae953929f0bcb42bc2bd909b06c617942db86aa8bcb42842f292a78b7216d495390848bcb017c857857921661b443b387b90fba4a5c85a865d0bc91b46043815302aa00ac8489045201209f492745e58a8214f43b387650f721ffc3ee879f07264ab423f84870da242121b8d0ad0bca0dc2965c3d30bb94b263dc8838901f20fc407854ea58f1ffc41b47cf831e072a3aac7550f9d20be41e882e8bcb42442f292c583aa421294ec27d0d1517962dc929c86e342b41b885e525664b063799090a56716dc94f52a58bd21862950c3d30bb11a7e15481ca8bcb42b495090850bca1b9c95346558bd218e22f2d0a1212217940179009254e4a940a99045238205e416745e58b5e061c02f835d010e48b43b187670eca20fc3dc87ff101e1f743cf8393256e06dc10b8655216a1a7c2a785e50c564aca32ac5af030e06dc10b835d0ca94aae23f828f02954a8695090aca53f16142ed46558b6a4ab42b186550a9e18ac31c90b08da7197438786848da31b4415a904486e342b485792ab253e421402e9091258a1bcc3b1883f0f924b048d183d321360d6c019837306e24a0423c86d3081242cc80490b51f3609f41498049249e4112369c35b0da54b161b28087005600cc84d83d3258716241c152c180ba061c3b18765107e1ffc3e4879f037215142d690b523460f4c84d86d380660dcc94084790da642cc13e9008a57f1c8431d529f8b6e4a7a95ec77b0f0d48be0f782fa8d570f4c1d046a7a45e)) (q (ReplayFast.packedGroup 6 0x6da858c7dd261a06da857c5bf039121461de83b12131211632890a2907f0a3c0a4483d87920ec485143a38b8a0e8a41dc5b7074520d62e19246904701b48eb481f80c649b2369c5a70da520560c791ca90271c1489e412386c6048a408c3b723d9202602c92f8900f017495747ff86c649fa3fec06b25651fee1ae927884db03fc13647f9830a47da302c6f70c0906760c2819c833706140cd436f86b60dba1bac35b06e906ee0c381ba836b061c0da439386ba0e4a0dbc187036d1c7e37c871e8e371be438d47198df21c623fbc6f722d51f1637b91968e171bdc385438f86ba0e3a1cac35d07291c3637b870c8e3b1be438e465f8786197a1d2c6e107491e0e3e287828f4f20243d347e39012201a3dcc8090fc51d5e3dc87568ecf1ee43b347518ffe1d423a9c7ff0ea51f6e3ff87da8fc3208c3f047ab90761eaa3d2c8450f490b6e42282da8fbf21143ef47b590a21ed23d6c8510f591fd640f88348ed720fc3b54749907a1d222d8c8150b61153e409854e8fdf20442a744d18ffa13423f6c7f909a11ed63fa84d08f4f1fec26847a58fee1342232c7ef08c91d463f6846485b71ed416d424f8f4e093a0f2c7a503c900363a8800c8e931d2400647538ea600323abc75700194286387858d2505426e2b18616a12316bc03584330721421603292c0a08b01ac95b46ab87721aaa146c365051906662be8198a01301ac9204fd78a42482a7cdc36323f93d362dc91fa820f056c08346638e06198a0f9c19103e507260c781c8838f063c0e343fd86ce0ff20d7c18d035d06b60c681ac835306340d441ab831a06aa0e2c18f03890dfe1b1837e870b0d8c1c245f58e0a17d21d1c365074511b61b4846c834f06340d3417782b205da38ac6ff0e292076188915e87030d8c1c0437d86c60df23e4c07b238d1e862e092ec8f2f01ec95a44a580fe46d224dc36323bd0e862859178837301940358fce8247105c1c0400585de0ba415c4001800242840dc80650f41000624d8123000246a48484001a10a00140eb8000842b1dbc3e34001800a05d41d083d521360e9c84285a3030e466490890091032205c41f883d0f921e5c8488215000200e40db8f9b0432037c7eb43a1a10a0d940ba812300de00141d085510b7a42c40eb84a50f43489c7eb44a582ea00142d1818700c6088c0db87a10f72207490884a5213539ce1e191988937048c00286dd0dbe424485a90b3093617041559260842b048c07e817500863d32108c21105c20852091c1231ce539d61ea91d69ce741140ba8005210a061c03381b900e6075c85792630f421ee440e8e75000a075c0dc85a302ea0f5484d92110dba42d473992f2a15f00140ba8067037201cc0eb85a3030e0a3c14990b50b82489c7eb8219036e1e843dc881d23ae05d400283d52606484484d4f4da5024a2485947b789a20b6c3db87fa9ceb475c739d2fd0009048e00281752122411473a8e7302a2402402186472162048c9194837808e0f54046474d80e6475a372c08f0191197e01e8f4c839716f48eb41b9839606e436b800521221b7436f90b521660aac32e92488b9717a430a41cba08a072c0a890088ae34a341c841cba14200141db904503964214850800503ae4acc98790b4839706e484886d702ea4c4498090b48373001485083b70396168473a8e7303ae191c85885cb2012466484d9091037220f440b85d30ae247b42b790af21661c3c1ab85e90dde18543a0841d0822197a0dcc1cb000a075c0dc904521420edc0c385a106ba1d322e5c175039600140eb81b9208a01bc85085a1076e191c858804301fa4aac41e88170ba615c490891ed0ade42bc84d90b30e1e17a41b18617023e172c97a41b9800a42841db81cb02a206e49599009212215cc2ba90b521661b9484d47d38b1e4a820dcc1870b420d7492d8817107a1e5c3e9929103711ece19e9168839700148508175210a01c40e583a7075a1eca3dbc8090f6d072e0ba9085000a42842d081cb20124244988929d216a1f6c3ff8837090a4b540ba9311216a01c40c780050dde42cc32b86a90c8e0a3c98490b0a5ab05d498880431cea39cc969923325aa483c82252d5a162428485a848502ea049425180e51fae10fc6aa523380e2063c91985bf044a08a496a52d386a64b4a97ac319248a0832352c25d023d072e0ba908500e2063c00290910d4a072c2df92f4a53b05d498890b500e2063c00290a10b420d741c9927908fe411415381cb038a16fc94e90b0a62301c434f530f8c8e42c42dd92f2a61b1ee43d0530b8e421b3a955c18706ba1e5c3e981b925560e4a984c5bf03954c1e021920ea5f70fe421452d583964a8e14e82faa4934924002522781ca05d2368c5bb0da11d363cb87d3037206dc1c9828f043211fc91346a5854e1d3229fc53f0d494a7610b814902d6035c7eb92c1087e1f5c93480cca53714a48ff5199807a48448cc8f4ca38f063c15a91c6a4fb063c15485c3038d048e13a81228d3f063c34f51f580fe475a372c6e525393d361ad857524f920e61ae930686e70d6c1b94765830e06e22e5c04d0b951b4e0c392c104464a8a368c7210d95073603d818f056a07322e5c363000a168492d85710ade4b5485743a58b1a1b4a0bacf4d000a07841e783a508fe1b44850909125f64a6c84285a302a6411403e849b216a1b742e581552012) (q (ReplayFast.packedGroup 6 0x4a423dbc357259d15c67c98065086642048fe80390f6e05ac92b900108f23f4c1b785470ae1420e1d1806501f20e9c00090910fba4c342d78219037610cc3eb9269019a04a41d1806501f20e9c00090910fba4c342d7821908661f5c93480c9011e420c9094127824e1d3a841d1df01990e8e07c80010746420c1ed9290a36315ec047803903fa423e05391b124390e8e00080f924920e8c9208845211e193c85292638de6465a924c00101f20e8c42283e121320e9c92480eb1f31492610c806324910e8e1d383db07aa03ac03986510432018c1d1909d1f3a49260478039080a03243b891ab0ed64874053853d048a20f2913c52f0301482e8c69224a3bf05ac41f81baa32f16cc94f517988f20dba371c5870b6a1b8c2ed516986820bea85ad18f0da9423613e900d8dde0b42805c58f07093f8603792569fab16f48dd4fd386b6023c2028fd31fa93f7e3da87789fab1f1c1b74fd38ede1d2406380f525cd3f3e03191689f8f1ba49854f818cba1b843684a738a0e108a428c5e90bbf1c3c30b43a3886e46ec2de90b681f3000407c85df10a201c41d18a731f8e3f5404680470082010c7e98f811fbe3f3c7ec4fdf80d2498c2488fe10d3e3f42539c85100e20e8c2ef80f9000229cc2dc808d039200ac02380410086085c1108fdf086605448034fdf800203e42ef885100e20e8c539808d0056011c02085b90392085c11080431f9e3f7a10ac0c9042a0dba7e7c5b91f9e402c93a848702a2344c23b900ca01705448014fdf80c242647cc9007211e023c8469275019242a43b8847d0afe46ac1ba4221a08641047c6843300ca023c2028221019129ce42880710bbe03e40008a73011a010c328815120153f3e0a89004999700e48cb4a7380e20e8c046804700824922428c5df01f20004428920b23be3f1c7e78fd514e642d42d98fd124ea3f7c2d78067090e0e4c3ec87f50bc21b5c3758fe105264a52539d1df10a2482c7ea80f91f8e177c5839179051e04b41248a7302f2332a8efc5df01f200048ef843300ca489c81e8b0701d63e4c04792ab018e4abe93487d7090e0e3a955c08f00ca10cc095838f253b1f5c9349279847e0322913c00101f2177c8ef843324f2489c84887dd261a16bc032812925394a862bf8372a4f342443eb926900ca10cc10c80c9011e484e0758f8ca3bf2144905908f19331bcc2f04a73a3be29cc0948c98a3bf04b40958a4e90a300048ef85df01f200041cf927901d6214421990a321063e6490985a3011e2c2c095881e90a349e45839213252201844289091244e1f74094930d253b08640dd52918ca2421a944c08f107949e6821843324f147ee585812b13f9471e10c81b6801b0034064508d87fe101484c8fc1808e16241c048518b4616bc851483d843242ca2efc001107a177c8e3920b07623f5241ec851008e1e76038808c8bbf0004428804701f242341cf883d1f8203ac8fd808f0762162494680612106086494490ab23ee0a4c0dd879b0f3a49a43fa80c9248216cc8ae85df21521b5c94a528d8b6a1bac2ef52898b3616b42ef86eb21554236000908d10a24a0e023927f80e6023293cd03d00c6410c82381d722d52f8660c813517c149b684981d720fd49ae29e921c801b49a40065263807216848cb9261a51a0e4a924cf8d208e410c82085a10866019401c8571232d47de2438489215521464288073107647da923c4871f19490621b8433214d0e7e039839ea41701cc41d51fb87623e628dac52d02ed42361d8908e9f830ec4821476587f202620b0ce6d1ce213ba0afc7530f3d03e6000806f057e004c01580470082010c07c815f028e052c0b5828f02c225b47c08fd31f8210148da81b91f9e45e42d790b50b661d947e892751fbe15fc90e87c70c7a42323b2c76502221e648d5836ea36b1e5c7e8517983723f3c8da90090b5e1f74986908d847e06ea4b6c43300ca489c3db87c90b72072410b80cd0ee249a48d587d7072214f42d5909f1f4625a6202921c8f6f01942198f93210247f404780c704431dc493491ab0fae487429e839082c30afc009806f028e05ac0a5815f01f220ec0218041008e00ac0008fd51f324264803808f080a05842dc847906de1f2c3b680a703fa429410fc5850bb905867ea8f99011e0a3c841908f00c6086415580c5215649a42d6920a82bf01bc07c883b057e011c428800081f30afc009806f000247ec0a3814b051e25a407c82a71fa210cc84740f982d6010c02080470056000407c8fd91faa3e047e98fcf232e1f1c31e81d7208903e6219842f086a428c7378f992132401c841808f06b6465c0c380630f8e1d243b780fb01f203140b0815f043e08843db49698002477c03782bf0026052c0a3816b23f60004023804122f2010c015896912da2c1c92382a7211e3e548469003212601949205247a42601949138f93210240048439241811e465c08587490f8d489e03290910fae49a410c80cca427428c0eb9082a2f301bc8bc520b8f3606ea8fecf93080a42028fdc06f073d45e61cf917921460efc84c51f787920ef484e51ed8f760d2a8efc6511fb1472e03182190b4606da8e3c3c91fb146d68049199a50e41128cbc405242545e61d983a9213945ae2d78219216342c48045169a12216bc10c90b0a2bf463c368513d8b66473285ac43308623f72859c0c924d6) (ReplayFast.packedGroup 6 0x16480787610ed2021c9238fbf011e42a49238fbf074e0e547bf928b078a445a945d2890b1201449418381217a0ffc0fb80a6a48f0e9c1ca8f7f213240ec024928b222e0f2c2c49246a5170e547bf83c101de44ca944c3951efe00ac018802f217a40ec941c58b249309e40d65247824644ca920c5a9100d484e2c386ed0bb147f603e91a2a3ef0ffc8efc5832439427e2db909e92d3160c4b451798b4e00b484145f587ee17d28afc251057542ee3e88767010d25b61d3896ca16f16241c150b180f2468a855c589222d42a684c903aa14f021c91a81b6a10710c4916500fa01e420c89b83951efe07540ed90e1220a42f43cb804f200f401c83e509f87ae0a3284cc39502aa3dfa820c3951efe3c9c792858b035a423c83e904100f620e2847c3951efe053c88282792075420e1ca81e11efd412e1e98380a08717140e4500f872a3dfc80781db2179403e1ca8f7f220a403c820c1d521c1403e1ca8f7f03c244dc2c58797035a41f413c9007829e40ea7eec7490ed2029a7d0c06325113e1601b81f7242d21162ca81ac89af094419e82ba872b0e5426b83d91f0a211489b44d7872a01cc26b90bd1f3b01140464f97863245fa7c2c6a5072912be0598426872b03ac7d084d7217a01147df8395035a0c642574395a24a0e5489b83b70b423e1426b90bd008a165c2ca9117227600e494087c72436085415f907c895f3e848bf9125072a44dc1db8f8509ae42f4022879d21c23e740eb821915950e567d08f85224a135c85e80451e4e3c942c581ad06323f7c87085af00d63e5c1d583b1222e44cc24d80e701da116c7fc8fbf22fe177410c808f0b6644e421f80c9183649a425787d707293e5e7ce8f9709ae42f42c58f85224a03ac7ee4fdf808a01c441c4fdd88663efc047908122723f4e2d985dc9f43135c85e804501e244cc32891371f3f162c0d54f859f2e44947c2808909ae42f40228f271e4a11141f288390b1643840d691051f0a445c1d384d7217a481c13c913b207615fc01e8f8d0f8e486c8488f9d81ca3fe27c2c3a709ae42f40228f271e4a165c1f083df035a06ac89b9133063216840728ff900ca10cc1c887db103603ac7c28fbf03ae023c88290e1210248cc89c4f8589ae42f4408913b240e441226bc0e51f2e3e7c83e8f851ff23e740378fa11fa610cc21b84d722493f4e7d0806f0ca244dc8d1912507622c1a7d1c0eb08513e7e0758f9e9f430f847d14f9f81e23e740ca8fbf042207dc7cf913325063e827d1c651226d3e8609291250946121c1d88b969f3f3efc0fb8195042204947ce83d507c244942519137090e077455f4f9da22e00fc2c180e501e203ac7fc91331f7e0ef40fb8405011e423a7cbc0f122653e3623c83729f0b07740e791371ce343843cb91049cdf16cc2ec496d8b06485c8d08372908b194489948398b72162c418c7cf039206b43d981aa8e27165c0d646e585d2084a354c59703551a96039928a8ae301140d344d7839644e223ac03f0d4a066a216c5a303b206da213c42709ae10b2237c72122bd10d62d7806b043610c4858442f807a45e21d1c22b0b7e47121a9c22b215d088612e811c842b01a441c40cb819615c20fdc16b030103e632b92810d521fd43e640cb8746211407c83e107b60e9c00081fb0196085403885b90392085c0758433085e019411092471f1a374c6ea838f0faa1f5c8d59269019205440018f8525023e847ca86f104fa0d4c919422180ca10cc047803901924abc110442f80ca3e7437292df071d085606581fb00020e8c422807101d616e40e4821701f20e9c21980651fa61f5c93480c9011e19247cf40cb83f600041d1884500e203ac2dc81c9042e03e41f083a70f2e1f240328433085e085492b816b019625b493480390fae4a5c7d142159f2a0194219808f0072032410a926908f21f5c94b900e885f01947cb909f011e4b8494b41fb8746211403880eb0b721f3c14781c901f20f841ed83a7000239bc84c8f99011e101401c9041085e10d47ee8225236242942f491970c6a1b5c38b86b521561c4c82191f702a2150c41891ab0ed60dbc053847508de07ec7ef81668e27161403880eb1f3239c473685b903921f3c19e82ad05f6401c0218712a0830f841ed909900e203ac7cc80390002101404785b90392085c1d39041044a46c485285e9232e412c8218061042a11dc37690a8a097161403880eb07b63e641f090991ce239b42dc81c90f9e0cf41d38001055a0bec04590070e2703f408c87130f66185a803c039080a401c23c836f0f961db438980a703ea185a820c0010c92429a7cec4872081031e09480c6842b023c2028214908b2114032800108660e8c03880f9074e412c0758f9d011e420485b85bf03921f3c10b80c924d21f5c1c79297090e42ec15a9046a1030194842821d25c1412e3288000a00309441414f938b860722422c0011f262112372d0411f2e018437240cd83de15b2065c0cd0012032a7eed1b724813f6e24486a89fb31a041c24fd380ca42141c7848720953f462ad86149f270e8c03891b686a70d4c16843a3874615c600086510c9e19247ec8fdb1fba465c3798fd08747000484183a300ca10cc07c83a70ae240f4243838f0faa1f5c3b592691fa60f8407590811f2647f40478039014e08ec0644fd38002420c9484571874e01bc075857107c2)))) (q (q (ReplayFast.packedGroup 6 0x4d46280870ca69f0a9c03d91c0a2b702e48ad534d80f607129a5c591035109961268264a69306a42ca85910e294d1e42793268c0b140430247e78cea1f9a207c3f3081d4d162938728a4b306f492c46958a361a529a1c3290e354c9e28f9326a6832134985533f861619d43855337815e4cda99ec1e7068a08ca99dc521066a4c9a99cc6250e394cde0548028a66b137c21453338b1e0e0a981c52326054cc62728428a65f17f41f987b98e1a102e3dc840a8fcf0c2c3f3870aa65b1ec43c4532b80ee08ca994c1bd01aa08b2993c6230e391a5634a871aa64b08342c881aca6470c4428285f70e194c86332828688870fcc221531f80ee00a298ec78b088542d62dd90b4a6370cd48a8871aa63318bc38e5193821e059a3f3d19304cd17ce38e87e70885025e10980970be60ff298bc2ef041d4c5627e866d0e154c4e267840ea61f147c981530b8cda20723d3c7a710b14c26351871aa6070cbc34b871aa603035c11952f9a31a3f4a97ac5b9038d1dd63ba8156a5971f843bf47b98f72212a950c59503514a2e1fe84ee909321243f0840e8eeb1dec3ba516d841a44ee0f58614a26f013c0d35133824a1a4415d51258b1606a288bc5831f0943862c590bd808a06aa855c589259542662c39104a07716bc0db500fa4623e127dfc07707450dc603a83709eff04b48224e71806248c496a456f874608ac0a080dc872b017404341d9a1320e547bf8e7103b20884870805d201e40ec85e8031010e1d8c8ed856f215242ac7df8f8525aa160c89b83d3222d15be892856f1ce2076411090e10b5e42641ca8f7f207642f4018805d201e021c3b1876123b618f490b823b036d15be81d90bd0aee44dc738856f0b0244ec882c5b30dda176a855c0e103b142660ec8e71072a3dfc1d390a9224a0eec84c9136a15301e40e550999ce216cc855503ba13240ec882904184f204727fcc10f15c11fb623e92a087eb45b43cf4353a35601740c380330aea1d3c1b9921d07ea13ec22187590fd9088603b835283b30e547bf822921c242a411081d103b2013c85e4221a2660e547bf8ff900b2410488b8033010e1d8431e822921c2471c8829133072a3dfc7fc80592082445c01980870ec6476c854822921c214f42d1913723f2088485e5289811e06d4941c0c5025e1d3a899d041222e0e541e28f7ea08342a402881d9208141f63b0863d10110766854822921c20e547bf81d103b242f48829283226d41068208fbf251244dc8419133251641f2944c3951efe0f3c83ed2f5215201441ca8f7f1ff201640438153006241f4882928921794bd611490e1072a3dfc7fc87610c7a4bd44049136a5eb1d8490d90411f7e08a48708ff9072a3dfc84191332516424489283d325e9410682091372152014497c915d227615cc11490e10b460e547bf81d91ff20e0c2cb90bd26021e644035301872a3dfc01692fda3b6088297cc3a725f14a3e2ae928ea5f308a487083951efe3fe482091370b46076495787610c7a201a820cff9072a3dfc01690a900a208a487092f9224a16bc1dc92fd07ba44cc219922d03a2410485e52fda15216240288382a5f30f4c1ca8f7f25eb468c03e815320f94bce01783c51f194bb602581aaa52b165c94a51f58f3e0e9c8b64229845244dc882879723e947e60279282a3eb41f41ca81531efd0886110819a88eb160c23a508f809603ca803c5870de24892418c59700a620c2793c1c90f661f3a114ce710b7e3c9c1ca8f7f0452401a806c07b23f108a673885bf04523c9e03d87cf054e4412114cf27072a3dfc7fc805920fa08a408e913b0ae60e547bf81e104ba47d43b191db211e066c806508f872a423c7bf51f5872a3dfc043908f8062403684790bc9e4f39c42df839523ea3dfa114c22904fa4412114cff906a242f47938229023d3c9e1ca8f7f03c201240288fbf222e4b541e3879524ee4aba1a8c04f0b2a0a040d642299ce216fc7938f25003603fc0e487cf0452089415d82fb04fa0d4480652e7809a0dfa96fc59307094b562bb8f84a583165c0298384a56f1b5c16852b583e60bea855c3951efe0e9c1d790ab0bb947d61d383bb23ea4492959c5630aa61a2a957c02d00b2021a94ac053070544e61ff921c9ce344e47388647226d048e1e88122a51303f4923c2790231420e2c483dd024539c692383951efe39c48929083076a4a22841d1391ce244942d383951efe017c8079295222e162484190e1043610d40db91330f3e0f7493b8123010e00b47df5083a52a445c89c8e71224a169c1ca8f7f248e403c7938f2500ee4acc85e92af0062420c89952b380a620e2957c58907ba048c7df90bd042207dc55b52ab80a24572091c04d02454a5689c8e71224a169c1ca8f7f248e403c019922d08624a26074913288c70dcc90e84fb08c6103c3f087ec9ce30e547bf928900b60174738907ca5134a2485452918b023e12944d247213e44cc03c83951efe4a2c944803323ca445a945c39507963dfa944d139248e427c8998079201e0e547bf80870ec61d848d5863d250a438494592891f7d4a2e945804f00a242f44b49116a5173c9c79291a307a6445c4b4883921794a162d49284a5130384923d139072a3dfc7fc8059043a491c31e876f2482438494480c9011e3efc077864922654a2621b843f2266449403f91d8a48f441494483951efe) (ReplayFast.packedGroup 6 0x42c3a44b61a77a020c01593c3074e03cc8548b60a787076c2be8f850f2a49dc3c9876d03fa403c9578009014e101c9cf8e0f1dc20f4c85453af8ea6076c2be8f850f2a49dc05f8865005605740ac91d92786403c957805f00ba382c9d78e8ea7874ef41dc8b6185c607f417a82131de2065417182f1078a3b1c028828b1c5e098423d8b60a77b076c2be8f850f261db42d981fd00564ef40538009201e0e9c90953c187720f2c77053bd83b615f40158407277a4efc1d383dd07a6403c02f8ee0a77f0ffc7cd53bd881215f42d9939f2426076c1d383d7201e017c76350bb821e389a5a4d0bb24391d4e5a481fd010602fc17182f504261d4c9cc90990b6613b417184db0e2a2b0c32785fd00022ae421584590b1217723a9c1fd10ca0b8c17a821309da056c26d815d23ce013c2c5842b0ea64e2438a93bd03aa3a2c7128ea3081211f45d053bd957217f4561475383fa3a1c75381d50ea54eee0ae8159275f08ac06e4b49817e16cc17182f50426056c0ae82210f9e2d248f3858b224a176c7a682c5074e381475391b1881246c25a4ce670f2e054c724481385e213a434f93ba817f219400a801705c60bd410984ed09c60bac26d82f109d2204c05f822f16924ebc0ed81e10c8639fc7888ebb0b1616e434f856d27774e2433153af85ea0bac05f82330c864eba9dcc0e504654ede23e826116c14ebe0728dbc96930bd443282e304264ebc3218b48a7634ec402980471b394ec66d480451cd52d2627684db1be236f40fe804716914ebe17a82eb017e08cc432802b27624ebc2be864d0c86193c7888df11e02427c776805f0772403a9d8c2f505c6084c276815b09b605748f3842b02ba056c8f3864327614ed6715814f1ca23a9c9d9c2a724cd4ec66f88ed703fa1d4a9d7c6431cfd4e8e0ad8159029e399c72482a7028902fe43282e305ea084c9d18643017d4e460288e229c3303a46ca489b9b9a053c6e840bfa71a13b426d8df11cfe02fc6de804708563b5c2048ab903ba073c9c840bf830a37c401584ed09b605640ed819911362abc4fa87930f2a1db405f8e3f00a22d262158ed70ea7102455c40bf9be22d240748e19011e02fc0858752969337c427684db08523c0420384ed09c6136c274815d02b22d2450b80a701764eb606e91e2a747219417182f5042613b40ad84db02ba479c022842b0c863b5c6f88dbd081207f455c81d503c24e4674f8f11255316e40e4486585c60bd4109925310c9401e3238f0c919b03a41194865a00e0b8c17a821302b60bac0ae92a9271a23544328233045e063c014836327460d8c6f68e7b1da6101477e80e72722076c6dc4865a71a056c0ae88cd10ca3c7410d8e9b031e00a42af81c890cb23340ae815901ba056c0ae93ab031e00a41b18864a71b4eb49c68deca553401c17182f5042613b40ad82eb09b6057421583630052063c11793a9275623349d692a91bd94eb60fb81fd1cf54eae9d5821d04323a7a9d5c4ed09c6136c2748e010436478a9d4c15d02b203729d3ce8b04323822954cdd71b92374c10c81f91199494e0ad815d255144161d39252a00f441417182f50426056c0ae900703f207f49548dd2a74b193c6f2521585ea0bac90a539d82ba056406e8217214d4aa60d5818d0aae00a2803c2e305ea084c80391052552136c276842b273a23549d1c0e9273d4e86193834a91ab056c0ae88d511ae00a29cfd39f080e100c6ef539f9bca1024765539d85ea056c175815d02b208b4466886500522364431939d11a921960ac88db11ae21949cec0c31c1210246e452a985c60bd4109900702b605741b191e700524aa444c939ba72e0f849ccd399039e076c6d053999cc607546ce5397a72e07740eb8e62a72f39dc0e78e96a5530b8c17a821302ba056c1b180290ab2401c27684db070210a40ae815b06c600a42b3856105ea0bac31c80e90459441617182f50426401c0ad815d1bda3a6c8828029031a39ec0fb81cf1131441617182f50426401c74d8ded02ba05641b183651da63ba401c85af00d64aa473d81f70b06073c90b91050f1d4aa62ab81aaa20b18f48e381b72552385a803c4ed02b6136c0ae818f00520d8c2ab842b200e37b488281ab1cf544161b18ed30aae16fc0fb88d7080a3bf48828f0d2722076c2ee83e31b714e460fb889ca20b077444e500789b613b41b1842b272207e446b9105200e4e563268de8a00f136c2768363085607e446b910505c617f44778715200e376a882c1f90aae0d8c17184db0812193476785fd11de441438a53918aae0d8c9c881fd11ae10240d58e6aa727193476753918356374a9c7c6471be123360ad815d119a232c014538d83f2374a9c5c5c500fe20c29c4c27b03514e1e0528168a70b112427a80a502d24b2c9b8538389ee45d4386538186460a541a587b10f7d4dfe38285ef09dd4df60c8818f04594dee27c9192a6f304e409f8028a6ef145437c84f90f494dd60f68232a6e70d8c1b38422a6e313d4207536f8cfa1a0c2b6536d8aba1544345536b87de0f9c2db91baa6d3469c2985367872e0f929b2c4e509be12829b1d10b1eee0ebc88c4235909e4cea118c23505d208c29b0c005045d06be2c581aea6bf19bc3388d18a6bb0ce4117535b8b86071a9acc469020d4d5e3129355866a148c38e4269860e065c13453538b2206aa990c1092641)) (q (ReplayFast.packedGroup 6 0x2fc17a815b05c6057409080091b2636a42c791e7041a36740ee92d50c8e476c6de88190bd20e5436f85df1b810e560ae815b23ce36740ee857724b619446d683a31b61002605f81e1072a00246ef87930c8e194476b8ecb0bd238743b0921b105e387c76385bd23764bc431a847f1dbe1c5c2cf853f2789387e2d086ab1022167476f8edb08fe3e0270ed2af01d238223c9c02d03c2206c93b808702a6017c02e8ea71ca23b1c8d48e8a8013078405f82f502b60b8c0ae91e7041a00246e9857700621e4c40c91db033609740a981551ba23734028924e8f2705740ad91e71ba615dc323925b0ca237c46f08de507470f440e540098b1e07843c983a300111e4e0ae815b23ce163c32386511cfe00042b7c41525490e8e2bb92d523c24f12004c02d03c207dc96a8e710c8e1e4c3ca800900be01743b69277014e0ffc30c856f0bd23bb21cac1e1017e056c0ae86df0dba0e548f38e1f074a37d475f8e831ce2191c02e80591e523a8c70e82a90745387e0f08df91d0a39c4323805d00b23cb475293bb1c3d125e1558144872b3b6c1d28ede824302fc09086df0dba125c0f08394892f37041d28dc4872b02fc09086dd0dbe1b5c0198497259a1f1c90d864724220e542b78ef1096e1672778d34f1de14f369e685bf0b763a929e6cf2d0b863a7a2b7c56f0b7a17047965211817e048424b86470dba1b7c2cd85a10b4648429a7c4e309d23bb477a8e8f0e42197441a5211817e15bc9e6449780661b7436f85750ec646ac1b98647095648442cd8496a423191c9a787612436167490893cca69f3cb41d28f28a42316f432387632356125e2ba84968b3b017c1c94121824207849a7876324ee46ac40d859d24214d3e09081e10aea4b348d588190c8e48449e2925b0b36168c9a7856f1bc23bb477a8e8f255e0aa47df8e0a8adf138c274815d23764f4c75284a11e5a37e42b792af1c3d4f4e90092f127a3054c72e534f9d764bc476152cd83c200cc32f9281259a376c9578ccb1c0a03a475752cd810e4d3c02e8ea3259a38929a7c159010e054c02f93d1269e047413e8e60a7a338bc8d48e209e63056c027811a8243364c6d28039024207740eb8d9d1b423cc432f92811b2e0d446e04f318d3e37142cf84e309d21f1c90d86471b7a16fc8068d9b094208548dd8dac824304842cf85a31b8a1a7c6d04121807215d40ad85d31ce620646cb91ab23b64a0488b8dc11b3a09f402781208b3b167c2ce859b0aea125c6de92f11b89125e01992bb243a0ffc24b8f2925e23cc224bc58d074a125c79653cf8bd248da9e6cef5074a3bc29e5c0f107c94f261b1836507d54f1e2c793b0a78b167c36e85d2a77f10541be53bd833e08329dbc15b02354ec620a8380a73f109430c52c587c20e0a93ac15b02ba4b12803c4590bb9219611780dc904711e458a47538e1e186a05fc86505c60bd410984ed09b602fc6f6875308563b4c93a8db9008a4e34411808b1dd2401c70b80e71dfa10141d48b90a00f03c47748efd075210cc5c94823817e219493a8db91046022c0e54823817e3c7480380bf10ca49d46dc80451cf61d4c7698ded104600ac977939e90470bd417581cf03ba3a6c78685b903920f6c4118232a73f445c3ca91dd12d24e560788efca4eb02fc43287531da600ac6f692751cf606660278198a4eb076c88b879524ee4e5478692751dd2017c1d78086a72b076c88b879524ee0f1c95780870c8e385c02e8f1d275208ac74d527583b6445c3ca91dd24ee4bbc95789691c2e427c77e4e19833236e23a9c0471b7201440ccc1551c7502fe43282e305ea084c05f87530332022c26d804709da10ac9ca804703fa03c49cf8b91097e2e820ccc2e305ea084c43280bf0ea64e5493a8199081236a49df93b683331d4c05f886505c60bd410993950afa49d40e58dad03fa00ac9de93b11b5201446cb81990f261db470c93c3811e029a9dec4ed09b60dac1d5842b172149d643280bf0ea60b8c17a8213272a15f427684db277a0dac204842b24e94ef66d483dd276f19346da5275874e219405f875305c60bd410993950afa07f40748d95236236a402893a51b2d15f63278db0833315f40ca81fd033206749cc81dd04c236942df8db524ea37029d2c11117414e5627684db1b26011c022804308564e343268de9272a4e949cf8dcd1bbe11e45d053a58b660f8c90953959b9a374c6ef82e305e237d414593b68ea71d4c9ca8753277a37848ec93a4a77b1d4c05f88650c9a37a42d993c3077200ac02f80870ec646ac8ed93c51ba615f49de53c582b605748f3804f1bbe37342bd92f2a78737a417182f5042607540ed8dd71ba6376c3e7858b03520b142ed53bda71a485c6e953af80be05740ac80dd0456375c9c9c1d516bb16bc9ce4753817e2194015875316ba4e4c02f93af0c9a384c9d4821704563a5c0ea85af036e4e743cc83af23b63b3c0cc80531ced4ebe02f835d0056023c32693af1d9e014c0288e771c6e06140ed819927861e3a9d7c3af23614e4e9c9864d1dc94e4e2de91d7074e0f449c980e9275d4e4e8d89392a75f19347094b61874e0f348548ee496bb1d4c327864d1df11d4e0fe80bf10ca00ac17182f5042613b426d82f10ea606540c2857d03b63e143c793bd275e10a45b0835d00be403c1d783b51d963c14028828b1c6609845ae809f2787) (q (ReplayFast.packedGroup 6 0x48d66d88e1f8c9236f26fac42f1b4203e46d88d93074616dc05f836509da0bd40ad82eb09b605749cc8da5031a479c8fc84251b52365c2028479114608bc6de821b1819228e2c282f109d217a48cb856d0de21bac331442f874610bc0ea93991d0e47e4796442f81f20e8c2db80bf0b0a0d9427682f505c6136c2178dd700ba387c45184250f86377c04387630ec246ac31e92851be217a430c8615041a0634940856d1bea19e48cb48a39c3e10bc6eb805d0746056c0ae91e707a6228c9528df123b3021c91a92849c3f10bc07c83cb1bc910be1d192ef085d228e07c8e1e885f03e41d185b7017e16141b284ed05ea0b8c26d82f109d2228c212842f0bd2186430a820d031a15b48cb8ef18cf21b9c331442f805a0d940ad815d1de20634014804f23b2017404387630ec246ac31e92851e023b5c71f8405085d4766778815d02b60d940c68029009e3cb60aa8e249de300b47788e931d16398c88b8969a34225a2778c02d00ba021c3b1876123b618f49428e7f222e3b5a751ce931d16398c20281f71721228e8f283a28ea70f4c70f43a3870e03e4004815b02ba37a46da8ef91d2e00b40ea805d0c923c441d18ecf23ce39dc0798b61201e14f49ce43a380ba075401684050782021c3b18761235618f490e853d100e06dc7518e1281f300241d180f91bd23c446da802d0ea63cb44518e9703aa017494287990f3e476c93b8087074e3bc470991d924ea01440278ecf1d0639da451c36502b605740c785c5005201440278ecf1cee076c88b879524ee228c8ecd2c7255d3cb600480f91b6a23360aa8e368ea7002407c83a305ea0bac77288cd0ea52b1e9d98e588ea7002407c8db507461d4c78848a381d2384a3a9cde902ba05641dc85df01ba384a07cc3a3017e0bd417185850ea608344518d93158e4eec6d68dbd0b4e05740ad91e71b5200e417a82eb0bba176c1d385df1b2a4ea411787cf051e03e47968dc481f3176c36b85dd074e121407c8dc127ae3692563cdbd02ba056c8f382f505d616e42db85b524ea3684117804f0436365c6e28dad1b52138c274849d08f2121461148a3a3b203a417a83a305d608cc0ae815b05c61d4c10691e70f8613b427184db09d2228c2cd85b90b6e16d49d593db0e5207549df8adb159e188c8f148a3a3b203a417a83a305d608cc0ae815b05c61d4c10691e70f86063405f8585277607249d588a30052067c02793db03aa0174563808715a21d8408b863d1c7e49046fd53db9bae3a7c74785df1c01228e9d588a31202075474f8e8f087e38029ead209228d4eee1eb85dca3b305740ad82e305ea1d4c10691e7017e16141d38e1d0b6e1772803c22f27511f0e01680331bbd1d4e1d182f505d623349d483a325524eac05f90070f861d4c22c845b23b23874602cc05180312f46004753817e161430c855b10261d4c9dd82e305e21d4c14280bf200e05740ad85850c3215942b393d500514f660ed8e66a7af1bc42ed47538ea602fa9eac11d00a94efe02c88070f3e49dc8ec8e1d010d401e2c2841507ba0df23e1c3a3017e16146c987c30c36185c2ad90068f8736a46de858505ea0bac3e18f151b4208bc10d8da5271247e46e08d9708fa2d341228ad0a7770b8c178912524a6013c1434f1585c60bc42dc85db224a494c3e7867f009e0b1414347c39b7a161478a8d9d0b3616e42db8da1273236b410d806b222e1f0c0db4f159b4a204e37985da874702fc2f483a31e2a204a952c031005a374a78ac585254a185c2d9863508b21cac2ec4e8383b6445a409c0bf074615bc0048de91b6a3b3c01688131d0639dc88b85830f2a49dc78a900f255e017470993bb1d2d3c561d383af03963b92741cdb51d0616449528813277e3c5402c93bb1c253c562c892a507fe17a430b88130ade3b3c0438763235648742bf870f1e294efe74b845900ba072c0438ee50ec203a42d788b98c7a201c70948138bd207540ed8e971cee3acc0c785bf0b22494c40980170ad90e8e05f800905ea0b8c10688b9277e37a41d181d51d2e3acc2df900d02a639621d1ce83005a0e8c2c8818d0bd20bc42748f1924563b941b285bd039615b4331870f08b21852915c05f24561aaa9e9c5b30c694efe05f82e305ea08349df85b3017e17a431a85b3017e0b8c17a820d0b2217a439590070c294efe2d985910bd205642ec84590c2a18d4396934f8e5e0602966c6e70bb5484635686349173002405f82e305ea08342c8815d02b6479c0c68da91b6a16cc8ec88b90052013c0cf8d970bb611e47968dad09c613a46e2849d090a043c63748b9a3b222e24a7c147057522e600b8dad0b66164427184e90bb606b47968dc5093a121445c8249129e0b246d24f2d8dd63692741c15d02b6479c1d381cb1c3a36b41d58da89c3b0f141dc8ec6801302fc17a815b05c605740048e1d1d063cb48f3820d0add3cb61d381cb079e36b41d68da89d07387400483a71d0636c41d98e1f1b593a0e0048e1d074e0f341dd8e1f1dc1387679680091c3a0f347414f2d80120e9c05f8e1d078e191c7968ed6a3a73b1c796c58f277d3bc617a82eb02ba056406e91d305193b7e3238eec9d4b377c2b7c58f0add3a8e10b93a89d07191c7804e1fa15203ca70ec6471b791e4e0748db08bbf023c21f90808a7f11fc0a343a38b764bc21cac1dd25a904861bc80288013) (ReplayFast.packedGroup 6 0x1e5c34f84a71caa3c242488abe90cb03e400483a3013a04846d88ee110ca23342dc889b1e02169c02f815b02ba479c76587cf075e021c3b0921b0b3a11fc46c88e30f92085472a48e382b60bac1788159129d23663cb869f1caa1fec78448cd83b6000475791f90f2e38cc0a78e54913703e40908db100120e8c04e815b02ba226c0ea81db1d263814000489b913602fc2f4800901f20e8c04e85b30c7204846d88ee100be219417a82eb119a08b45ae8e92919b02fc2f4800901f20e8c04e85b30c7208ac079489b81f20e8c09093c11b611f460ea85af24590dbe763805f086210cc76b8e090bd216cc31c822b27263a2a090c12106de219422587d08ea71d4c6f0486582b6057495291e70f851f461b783a30fa237841da80f90012027443285a71be24ebc0794865a45a07540ed8dd71ba6376c8fc879711351f4600480f90746027409084050fa20ffc05f85850c923b5c2f485b3104718d430a872b232d1f461b7802d01f204841ff80090746027405f82f502b60b8c0ae91e7041a4b2432484511cfe3bb40ed805f245a14f4807436f82420ffc00480f90746027405f82f502b60b8c0ae8d93080a36a48f3820d2592387a090c0bf001203e41d1809d09da056c26d815d02420dbc6ce91e7084a387c2d9818d0b0a1f442f486350c2a0bc4274844f0e1e4bc43968663131215b23e8cdad02ba056c8f38da907523aea1b7c1211b260e8c6d6800901f2027405f82f505c6138c274819503ee08341b793991b4a063c2dc87970d3e366c2538dc50922238c4518baf086236f21b7c2e305ea065410681211b2607dc05f800901f20e8c04e815b06de365c3e892c9247248623e8cdad02b605746de8431173e236446d930524310dbe17182f5032a08346c981f7074636b41b78dbd08622aea3b3c86501e50dbe17182f5032a08346c981f7017e002407c83a3013a16140ad815d0bd216cc964861724320d8c2ee83790052237423d870f1b81048607c83a3278203e400483a3013a056c0ae81211bc20dbc0ea81db1bae38146e94753886237c21b7c05f02b605741b78dd323ce1f0c6ef80870ec646ac90e86490a7a37c49168433275e37221b7c05f017e161417a82e3032a00c410680870ec61d848d5921b23be377c3248df10bd24b2430b89651bae42442d7939d1b91048607c88cd06de076c17182f5032a08340ad815d11322ae444e8ab7024248621b7c8cd01f200241d1809d017e13b417a815b05c6138c26d84e902ba0dbc10681610ea64e649ec818f0f2e1a7c72484a71d0a12444718ba3274600a49c892188ea7017c016858522f2021c73f87610bd24b2490d8617243225944b4436f919a03e400483a3013a13b40ad84db02ba479c212836f02ba056c0c68753157222c4014804f033e3fe4717475383aa208c747436f89da03e426d815d02b6479c21288cd005a00241d1809d00be1d4c3ea87dd23561dac3b393c3010e075477884310fa20dbc0888f311bf51f4676b87d11c1137ee0868e25044237ea778c15d02b6479c75dc3e71a151d4e27680f909b605740ad91e7084a233400483a3013a1d4c05f47d184423a2a3a9c05f02ba056c8f3802d0ea61f4475d8ef120120e449358e8a9de310c4219926309da0bd427182eb09b613a40ae8159045e4eb23e8d1f900be1f443b3808703aa3cb475dc15d02b638168f383e71e991d4e02f802d1d7607547438ef10f961db49e18e0504421d4a778c15d02b6479c7538159243a14f42ce8f3108fe389c0a3814f1c993aee0ae815b23ce3a9c0c68087157222c43b180292356013c0cf836f1c4e045c57048cd805a03e405f8009074602742c284ed02b6136c0ae81f503ee23343b187612356486c77891e7084a4b240ae815b23ce192476b810d1d761fb49c48f289de313b427184db09d20584733805f12d21e5c34f8e490ff63a124b4c05f2732398c84885af273a37fa4b2c3630b66056c17884e902ba063c91b802906f23bc42ec48cd81f200241d1809d119a017c02e805b1d1e394c3cb8eaa919b00b4122808690473aac3cb91f91ca6053c717410d9cfe3aec8fc8e3e813b13b40ad84db02ba05646f48db51df23b9401683b506ba017c41188cd03ee39dc0c691e7084a0fa4767896512ce0274014804f1c6e04343b1808703aa053c74b8ac71d6504368d5874f021a0dba466cde91b6a3be47728823076a13b40ad84db02ba233473b818d23ce10941f48b9112ce00a4027819f1c6e043c62948cd9046017c1da802d02ba05640ed9179010e403c78887630a7a1dac9e18e13273a03741158e969047017c1da802d02b605742028ecf23ce39dc0ed900f0a7a112c91643a380120e8c4118db512d205740ad8365031e00a402888cc92d3002407c88231df236d46f4815d02b60d941d1818f005200ac76789691cee013c71b8e8323523aca741c14f1cb125a61e089691d05208e1d180f9017e208c2c283650bd248dc2e284ed09b60bc427492732156465c35884250cc619e430a483b831e228a411c3a301f2138c27491e5104646a434f84a126d620ea6fac3c507963b2a411c0f91d5e1d4e3248eba885f083430d43a39bea03e42178db11b260d94276815b09b605741d1818d23ce00a42128da9009e10144118d96874702fc1d192410bd203e42c284ed05ea0b8c26d820d0ea64e7a920c42f01f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e407980090d1e368403d8d9b090e138c2748387093e364c17a82e302b2070410b821d1b7a0e241098db903fa286c0618bae871316fc32a41c180121a3c6d0807b1b36138c2748387093e0e240de81c1090e364c17a82e302b2084c6dc81fd16ea04a450d41c185ea02e41758233001201ec6c98057001e070441e81f726a6367241ec56f1b520eac6cd848709c613a41c3849f172e20f496483ea83830bd405c82eb046617a400481c100f6366c2438d9300ae0074007801f05c60bc427481f5041a164491b81ad107a18549b792f10cc520f61ff84151b5200e41d593c30ed21db490d87cb24d60e4a1c4c00900f6366c24384e309d20e1c24f83891b7a10fc60c43898b7e0e246da86550c9a36e21c4c5bf09c613a41c3800900f6127c6cd84871832366c24384e309d20e1c24f8d9307122354601468f86ba364c04780b90012015c00782f505d6061c0d88219045a1a3c9cc81d71b6a36942c591f9035a365c13d80351b8211ec085874f0ee20324124843f17e636f416492248d1f02e400481b105d60bd411682190b5e364c0478057238e20f43cf8433087e1f6c6d88dbd07124a5c95f8dc487130e1c6c982f505c6138c27483b707560e246da8da90b6618ec3478655042636e40fe8b4f11b31acc24e48d587ba36a432a91b11b7122760ad802f254a491c6e6482382a238923a9c58f008e0f7c9d8400981f203c400443a3959609145a340f9801202fc27684db01f2063c4a784250ea623541d188231df10e8e00480f9031e253c46a8ecb0ea616fc05f815b09c613a40ae87cf0746164402281ad00520d947708eaf0d3e40349038279058a3c2472a84a71e0a38cc24886d908fa35a21d1c8d501f200240c7894f1d9613b426d842505ea0b8c106889d000207741d18ab901162adc1b68abc91ab194405f80f909da136c004818f129e10943a988230442235417a815b05c60574767840511b20d9401480450086083473b8e3703ee4e9246cce13129e3b3c0ad815d1dca0ea421989811206342a411c5bf0bd2208a46ac0f90ea616fc05f85e909da136c004818f129e10943288de910471614411475391b21d4c78086471df11d4e00480f905ea0bac3a9804524ea23523a9c00901f2236447f84ed09b6063c4a78425017e0bd4171820d19961d4c2e2808b23ad1d4e27684db084a1d4c5cf8abb1bbe10146e981dd1bd1377e76781dd1cd51d4e3a98ddf080a022c5c883a9077e3b926efcec708623b5a665c15b02ba00a42ab85650c3123fe0fa8ccb11fe2272665c04524a523fe0c7894f10ca23fc1df89699bd207dc73b48ff831e138c27488ff024217144b481f71cce46a45aec69f12ff12848dd49698ca237a24b2c117033523fe0ad815d070e23fc6e98de90ea607744598b071207022c01448ff83ee192473f48d9801203e417a82eb0b7223569dc81c8913b37940fb800090cb23646ef40f990ca03e2090c4ed09c6136c2748de103ee058207cc2e305ea227410680f9001202fc175822d11aa04849d581b9272e232c0fb88cd072a1e548ee88ff19964e9a47fc0470745233670982191d2d232e73182191bfd06e62f492b08243235417582f5045a06e4171889d041a00240908561119607dc0528e6d11fa39d490c412181f2235417582f5045a06e4171889d041a0024276815b09b605744a7842511fe04841d38029119a4e5c55781f71cd60efc73b48cd89da138c26d84e9119a468c481494f82b605741b18047005123fe07c88d505d60bd411681b905c62274106800909da056c27184db09d205742128121005223fc9cb894f07b6240e4818e8e929f4e5c27684e309b613a48d18ea31207073c0b048ff81162b2a46ac2eb05ea08b40dc889d01f200246f08dd71b92374c0e7821906ca056c0ae88cd114200a2466c4ed09b6011c212808b159e2b2c2238acc8373227407c82f505d6219411681b91bae37246e981cf0866086456741b985d60bd4432822d09da2334171889d041a03e400480bf09b623fc4a784251206101446a81b903ee022c5c841b99cc606e46ff85af0866023c10c92e291ab056c0ae802911aa25944bf494f85d60bd411688ff02b6057402392750052159c4a78639275525960fb84331bfd253e47c939b114123fe1d48903008e23fa481ce6b1c123a2c0fb843304322d2a47fc3a72665238e17a82eb200d23660fb8e6a919b159417182f5113a083405f855709da136c1b1939e913b03e400480bf09da0bd40ad82eb09b605740c691e7008a109493a802902422194116889d119a19549d548cd91fe240420284331c1122766eb8dc9113710cc10c890090cb0394004412186ca00246f08ec7080a03941b28e8f05ea0bac1168e0b043223fa07cc00902b6057407c8ee106ca04843b3c18d008a00a2090ce931bca002417a82e305d6083400081f7039e03941168e0f04322aba07cce930012056c0ae80f90242075c0e78ef900023abc0c691e7008a47e490380291d9638cc782847d120608640728e0e824337940048121017d0e8e0ad815d1132227401441218b5e01ac0ae815901ba383c04791c7107a1e6421f91db1e0217a431c85b324ea3be402292d5000103e617a82eb013b0394116400985ea0bac0ae815901f2226c3b380f9024236c41d18de50012027417a82e310ca083400081f71dc2233427184e91d5e) (ReplayFast.packedGroup 6 0x396c03780290aae26fc0d68287087b0b140a24353826636e49038eb6826706340ad815d02663ba41b2802900fa3a12099c1e100be16841ef8ed3006615d42d483a7087a026c09992af245a1d8493b843f0c7a486c40d8f1d0b3a174c23f86d7100e3a6c05f807b1cb611bc3fd81d88267026c2d483df00be1684769803306b60e9c1148d8f1c2e021c91680090ec61d8403a80770c7a486c72d8e9b0b3a191c938848d0a3204cc1a9443d84523bf46f6843d01c6385a21ec3df1da616a41d382291b1e10e602f8033010e48b43b18761087a10e48d5921b08c616721efc3df1c76014471283df84523bf42d483df02aa36e22d4cb5d0b521d9c72d806f00fa37ea3b3c2291dfa03c43b34e25a76e38ea6fdcee9077236e25aecdfb1da616a400782291dfa0bd41718b5d01de084c55b86a9271904be097876096bb08a477e8b5d03c23c346fd8ed30b52003c1148efd21060bd4171821303b63e7c73d4dfb8b5237ec038807b1b72396c75181e103b63c347128e7a9d4716a46fd80711b7200cc03f8ee91d46015c00782f505c6057404387632356476c75d853d0b42487478683ff1e9a39ec1079217016e4e3275dc5a91bf601fc7748ea300e236e40198057010e1d8490d807b042a396a6fdcea30b52015c74d8dfb1b7200cc0ea8ef11dd216bc75d82291dfa049407480809de33a6c6fd8db903aa00cc75185a900ae08a477e807900fa385c72d8219010e1d84077812f011e37b275dce5b00ea385c1fa88069d4737ec1e28db89bf708a49ca4b5d81e236e22d4c2291dfa0b360778008845308a42d480eb1bd908a66dc83cb1d6e08a41668ee88fa3056c0ae818f00fe00a2166c7d10ca23c3437982cc845308a473d803103b637ec70b8059010e1d8490d843322d648b4842838f1d3616ac78e847f1e4a0aa47e347d19bf6385c1148e7b0b5237b422284ed05ea0b8c26d815d1da6108c01f8b5d1dd210cc1d4820f016e3a8c0078db903b61f4475b922d1d3616ac34f8f2496bb08a473d8ed30b0600fc22284db09da108c6fd8e170b5237b40ae8ea31b720f0402c8b5d010e226c3b181f5235602dc02492f31c753a8e17a82e302ba010410780b696bb08a473d81d103be3a6c7868b5d1d6d226e2c1803f092348c490b42298b5237b40ad815d031a012c1148e9b09223a8c8f380291da60d94774806b0b5e226c06f8db9006607549ce489b8b5237b40ae804b02b63a8c0c6802906ca3ba41148e9b05ea0bac70b822d11353a8e7518ef11cb53a8e7518ee9092208a474d81251bf63aec70b4ef19d463ba424882291d3601d40378e171b7207547e74ebb85ea0bac05c843304320204116808917fd3a8e03e8e5b00e61d9e0a98db8892312441e58db8892312441d385a91bda012c0398ee907660ea47868ed31f3e02cc7e044918b5237b4025818d02b605748f38ea3005108a60ad815d045212446dc80710ece479c751c3651da60ea477444918452056c0ae83b507823ba4769807f23cd08a6114807700e201fc03d8e171cb612446dc8e259d6e47e40a78e3a892336e478681e11dd23c342d08db9086648b401792931c7508a62d48ded009606340ad815d00520d947748dfb1c2e10cc4b7815d02b606342d48ded009600a41b284451dd2385c21991e701d63adc34f822909221e5c1f4449186ca3ba427184e9094e396c248899a9bf716a40708dec8b53026c7128e170b523a8c6fd8db903aa37ec6dc8e251c2e111404d80bf005a01740438761243618f43b1818709da136c04d842902b201e403a8ee91cb60d742d79045072604d409989ff013e1d3a751ce9b00ee00222d4cdfb1b72026c2d44dfb9c4a385c04d8dfa8ecf056c0ae87669c4b026c7518db91c4a10cc7748073017d389675d8e9b0172111427684db013610a417a82e305d6084c11682191c4a302a75dcea31b72026c03880be9d4702e4222809b010603ca742c1531cb52d763cb85b909c613a403f8b5c9ceb01ec15381c48b53111427684db08520ed41e683c11dd23c3476985892096003c05f41b5844616a421b90b2825f061c3b7863d036e06d40628545025e1d22712c0a51695387e06a80089c0b148c0b94dfb80da02fa5b0c3b516c1377e02792529b8b3c049428e929b831414188870c9b27455c1a54d0b97ca10dc2198eec999701fc8214c038a0a1c325f2c4ed09c6136c2748e0f23c610c470548cd919a3a3c0eb8ee4968f384c0eb8e00919b2d1c77c843311992d1e0eb86511d2523364668e370222305a4a7c1d503c23a5a481c783109a1c322bec5232606453c90641c18382365448180e90afa36e2481c94f001207046ca807900ee368403a82f505d616145a38dbd045e086c4818b4f8b6a4b325a3c94f001207045a38d949147007400f85b311452d1e2d985e901aa18e24a7c1c11b2a36d432887929207366c6d08dad09c60bac17884e91b8a0b04253849111ff0a4c5f241c1801207046d6807f05d602e417a822d00fa138c27488ff0b6e240c6dc80f307ae190c6de863b073a1c842504903838236b447f85b7001201fc17580b905ea08b448183d70caa48d2481c8ff0b0a07046d685b7001201f42ec85b709c613a41ce86e7094123fe00481c11b5a01fc17580b905ea08b46da864d1b72191c6de88d58b7a195241ec41504251a3e4fa80c315750e2605c80f28383)) (q (ReplayFast.packedGroup 6 0x13a43fd8ede8d1f0f3477083a7078e326476341318242088c0048057001e04cc09883bb0b421a3c03d86d3005a021c91687630ec21dac90d880700f61d246fe4807801201ec05f8591003a003c00f82f109d2023c21f87491cba1fee2f485bf246e18d40d681ab03ea029c1ff861526de1c8433147498b420852369c5a1077604cc6e48dd10da61d8490d82148da72b446ed468f8b420eec0048057026602fc17a82eb045a1a3c0168dc91bae2024369879f1be21f6c2f4839306a612146fc468f8106002404085a10776015c0998159010e1d8431e921b072611fc34787491c011a3e1dd800900ae04cc0438761243618f417582f5045a42143474749907e4112347c133077602fc8e593db0bd218e491593cc887315d490e41318012015c0998de91c2600b41dc80870ec218f40988e5900f63a5c2d788068263384c6f480090446020c0928131010105862f487210c6d04c61dc85df1e2216fc02b80bf005a04cc043876124361fec9788f188243088c0048057026602fc17a82eb02b248ec952856f010e1d8c3b091db243604841ae8161042e08b40de823300f610e473b8de91c2639640c2900f03ee023c3a7853d13ea04c41c9443986ba002402b8133254a021c3b0876f243648ec2d08393087237fc6e98e49011e03140988135114e1d2221cc00900ae15dc09985a1017e39c43288d8b1b9210e47528de482433b9409087f91cd915be1dc83a71dca0f341e391d31dc1058691d8223026605640b083b90242382c3478aae82c304cc11192a50ade13b4271808301e648ec004805709b613a404387612436228c55d8ab312d2058255dcaaf1596117422c830d15aa4e145664ab38012015c95280870ec6476c313823b0ff23c424b4cdff210a39fa451cabb04762b3a432c43f245915be041822301e602fc91d856f0c3e04cc4518aaf061a04844328247075e2b24565817f08b22b545669385159d228e222923b02b2090411d89f5156a0cc40bf8ac109f205644fa851709c613a4298880122aa213c906817126aa2acc092812b158a2afc36384a684470024041807901e6002403f88a305d601e417a822d00ae003c09980bf11aa0f441118e971cc6375c4b48e8a87a30f449e342238012015c1118f111cfe37c476b8969878e39c2111d2a52476002402b92850f3e49dc0438b4704462abc43283c712d136e674b86471d3d36761e88c98968f384c1e38e0895b301e4079412f9c1e39546f28e9315a200b40478219025d2b4604392af1139228e004800f017e16440d582eb00f20bd403f822d010604cc4518b47275603cc56c8ad09b1f46e43864ad1826614ec22f8ad507322b4c2548ad095b3184c22d8ad915aa14141889147234a1c3264cc41509352d1e175800900f20bd403f822d11aa02fa451c0bf00120bac03c82f500fe08b409988a311aa4eaa4a7ce930432383a451c2eb001201e417a807f045a2b3a099c0bf010b021409988a30b221d9c004800f038e06b413c894f00f607847418e36914707840ed8e768267021409981c11b6a1d9c0ee8d9c838f0784759408599321d9c09981c1038e02145a341c7838e16d45f041c7838e02160998c990ece0704004807b00fa01d46c788a3010a07549ed41c7838e0bac2dc84e30b661ca46dc8c990b0a1d9c004800f035a04cc0e08d8f04f616dc7cf85e106ae1d143a083a1258214ec1f34db999321d9c09981c10b721bcc6c741c797c2161464c87670012003c0d6801f026607040c682f505d60bc427482bb253e363c03b81c7046617a42b6867b0cc5363e0ea8e868ecf012c3b34c9982664e642dc8c9917c2369264cc13327324f642dc8be18b0a204a5aec2f505d649f4995869e968f054c72648cd9aee188c6a648238d8e0b023aac75525d51d9e2c88209035504ce099806f01f104ce0998043276d04ce0998e4d02a2389a2d4c0df001108a65f08a2a82670bd4175813301f2003c036807100e601bc1168e4b1bfa394c0eb81cf0432396472488a323f2481c72e82291c42398421f8e51092f11f460b448d8dd64b6a237c2d10e1e0a2a099c133001e010400443df82b605742b28567005104ce09980f101f201b40388073024a138c274849f276e208c0e780ca81f303c407580f8826703c42c881ad026606aa1a9c5bb0c7108a61f093328267082400482790266022464c4133801201cc038806d05d60bd411688cd168d02fe1148efd0b5204cc73d80bf1b720f8c78681dd0b5208a477e80bf1b720f6477483e31e1a16841ef8ed3026639ec2c183a702b605641a987c72356486c40c8215278a396c792806f092e3ada1a9c5a9017e36e41ef8ed3026639ec2c1803f074e056c7c68e3b0333010c08d40bf87be3b4c2d483a703321d8c8d58761243602fc774808307d64aec3558f210dc63c920ccc0bf1dd2017c1ef8ed3026639ec01f85a9074e076c04340bf87be3b4c0998e7b007e16a41d382291dfa0f5c78681df017e021c0aa8e3b026639ec1148efd0b520f5c78681df07be3b4c2c1803f25fa1d8a05fc1551c760d9402b805d1d361f4402480be826704cc02281991b7104ce0998f0d06a647e475b43538b5204cc78682291dfa0f8c70c41339e6208a477e85a9026636e41a98f210dbe0f7c769847707b23ba42d08575031a0e9c0ad82e305e205740ac8e3b007a3e343e3921b042a) (q (ReplayFast.packedGroup 6 0x151c2d38df123c63974807808f0e9e03dc086476b80be021c3b0921b245a0e4c3b584871cb91dae21f84871bf91ab602f80870ec2486c31e800900ee01d435683930ed64a142438e4a8ed7017c04387612436002403b86ad072601d431e8e9f1efe3972356c5a70b5e3a7a2d1c38727b64eac81d4463803a007c2c285e90b6615b42ec863505e213a435692130cc50f7690e91a1242d05861ee93c6816b0ffc3fd402b801e016c17a82eb005616e405a8161046607221e8c7630ec2476c90d83910a7a169c90b8e7e82c3003c090c0e1001102d602d802b0b72003c0048017017e16142f480b5246d00ae1e88121001e002400a8017017e016c2c2813302c2003c004804d1d163a3c1d7802b1d3e238c2d388651c010f46090800f0012013402d8133017e06c402e8e1d07a2238c9d584630ec218f494281b70b5e3bb2231c02b010d0f460078009002a005c2c281618bd216cc2b680b5816a048e97886d28243003c004805b017e048c090805d0b6e012c024804d005602fc0998df5100e0584711808711361d8c3b081f5235618f48ef928507fe4b2471f4161809a37d402e802b0266021c3b18761235618f494292f3009604cc05f853d0b0606dc73f8217002a005c2c285e90ada058405ac615016a185a091c155024504c6274800f0b6e005c05f84e30261048e02d800f0012048c05f80490b6e005c27184e91c4e04c63cb883b16ba12848db4123801e00240248f2c824316dc1eb821e80b7016c1e7805b024202fc1d387d31d9e0f040778ef880b70484099812307a23b3c019805b1d2e168c77284630b5e0174043813111721d82231c12300b63a5c02e8121017e118c3b38e768b47048c02d8e9700ba04841e88ecf006604cc05f815d0b46003c03c84631c26021c73b87630ec208248d5863d016e471c3a4c3ff24d5168e1b281230242056c0ae85a31cee1bee0c6804b0051168e090805b02463a5c099805d07a23b3c01980870ec6476c8d5858308c60dcc0cd8049022638da02dc123024205642d183650fa21bec759805b158d1bee091812107a23b3c2d183650fa2012c73b8583009238dc03f80330266021c3b191ab23b61dac1b945a387a23b3c0198133017e0574772805f0b4639dc104804b016e0ffc20d80871df21d8c8d5921d01c214f4709868f886648b22d1c05f07a23b3c23180491c6e160c02f80330266021c3b191ab1f19118e1e88ecf0b0600cc099815d010e226c3b181f5235644e405b43d1817e0d4e2c7804d0df5048e0908083017e05741a9865107a200ac01980310e92118c05b8123041205d21e8c65106a6048405f879107a21ff42d183650d1d201e0aa8e2a8ffb04841a9879106ca1ff4347c7d1009a012434741238b1e048a1e8c0bf0266003c02b807f00f220241e880871d1641f470447918ca20d4c0908133017e0bd4175815d0f22201c007805700f208b4404841b11aa02dc0fa8209010e226c465883e9013202474948078f2219441a98121017e201c2d1c89d1d2601742d1489d85ea0bac46a80e30459168e2d1889c9013383c1fa8808913b04cc05f82f505d623549ce822c900f1e443fec651024204cc40393ab0ffa0164043883f8ec218f42168db8900f02e43fec6470ff91e46090835306ca1f4402580490b8a15d409980bf0f2205543238e3f278a4bc472247fd89da138c26d84e923c6038c7804791801e056440c881b2356476c93b8373010e016c3b58e212766389a3b5c96527451a3e0ac93b488c71d9c735435382420d4c231802b006600c432880bf02ba1d2405b82090f21118e328868f026602fc3b5805f010e1d8c8d5846307fe10e43a444638266017c043876323b646ac05f809b02ba02dc0fa82090ff2118c3c8d00b1cd51dae09980bf02ba3b8420d80e3016e382c0fa820900b239b404387910ff11bf602c80e11c151bee21083848d1f02fc2f480af0162012c024804d013604cc0ac868f0ec6021c02f805d00b63a3c72993b31d551a3e09980bf23b61a3c7158e6b0aee066c30c82610b1a3b6a347d1db235604cc2ba837308c638bc4b28e6c88c715d41ad813300be1684043922d0ec2486c1c984630df61bf46c6818510190d4e090868f1dbe026c09980bf02ba017c2d0922d010e1d8c3b091ab23b6486c1c986471b221dac2318ed706a610843fc87fb83ea02da231c5190aea1944231921c8ed7364428c809b009a012c76b8e7f0aea477c328846387e6118a3a4c41b08423b2a347c0bf005600cc018864706a7057476b83531cfd15be0ae8e091bfe0d4e2108223841202da098c05d001e00ac9ce41218012048403b81311b7204cc004812100ee04c405f82230ade0d4c347802d271d1a3e00480570266021c3b0863d085a086c004807527a10d4e00480571bd23a5c788802d23b104c609080e9017e17a4004812100ea01dc11181330d1e387c0988ee51d2e39643fe83531e3104c611181210d1e002402b800f02661d243cf92770262021a3a4c133044604843478e1f017e17a4004807500ee0d4c3a48e8f1ca649ec77a47498012048403a8077026619447498e550ffa3c22347cb611df20eec7704131805a22746ed412184460484098868f1dc905860b086d385e213a438786628d1f382c0998de1017e1a3c95787610c7a472c74787630ed600b4047859100120074007801f05e2) (ReplayFast.packedGroup 6 0xcbc20e43d186220f4237ec03f23bd1bee035903a89fb13f499f46d3878a4aea354c03d0fd91a3e0eb91ca8cf30d943e845a980a61aa22d1c3e11f8115be19a9155109e15ba2ced33b2406451a2b7c52308ea05c434881250941151e27a84530a6114f6281938689f7140c1a587a3270d11d619a871a88c70c44282877b1086059c990881c885b13f4088831102cd107628d930888370ba416e820e87eb1474095817087bf145c37c8531240a200430f9155249a02e40b943dd87e613ec2684093845e08cc049931e87af0c6498b828487a314140b4436f868e46d214dc411083a13ba14cc58d279d088e2d080330aea088c92d84c1096e49841b942238066206440b91ab24360dcc0e0c4ad0b3906d614d82d7053105d602e842c82c3476c23a413180a20e12097c06f23d1049e03885c31061048e0ad815d0df504362de8634818b167c36c85d280b7003c8eb4059882a185202bc07501b900ae05f82f505d600ac02b80591b2a016c6d880c5021a36b42db8123045a049c21b86551b79049e0158057021a36b406281c1017e4ab4175805905ea048c1168d951b42086409793b7024e36a2097cd951b42086417582f5045a07049568da90092049e6cb8479182d048e0158057018a04346d683650fa204c46d2410d80ae00ac02d8db100b236540e0813302b6138c274815d070e10cc1d88fcf1b42063c0868da906c60134014807b1b36127c2438b20821b36c41d8838706d60f9c58340c580ae00ac02d8db10ca236d202dc05700b50166015805900af015c03685a880af031407c807100de01cc07884e309d2127c17582f5045a0e9c09980bf01c61f4c02b8ee1129e39542438ad280af015c1d38133017e0ec41e48e0b1bc23a3c772808f08c606d477640e381c63b841de8ec681c70eac1d88eca818b04cc07c82f509c60bac274815900e60224038806f045a127c56591fb1c9608646fe40b58b0602d205bc0b30c2902d601f83dc80b700ac07781c080b303840e0402b817e00ac02c80b500b638740b093c0816b020c05a800900f203cc02d8059005602d4004807d017e05842c285b7074e176427184e9016e1bac250839c816f0f1475340b580b20e9c05f87d301de37d202cc02b017e016c2c2813305ea056c175815d024605d402c83650b6e1f441eb909f045a176446a93ab11f200a402b807d01de0bac17a822d275623dc47d82f1010e1d8c3b0863d0ede02d49428dd71c02392c2a386f3056e2f7a05ac4ed09c6136c2748df11d3e478c9448e5c80b302fc02d802b024605d40b0810d0b0a04cc76380590012007c00e8057010e1d8c3b091ab0c7a02d403b8e8f250a3bb42f485b30c6a15b431c8679042e18543a481b6816b043405f805b0056048c0b08ec700b237840ba81330012015c04387630ec21dbc31e835b05ea0bac70585a3011e3bb41199285043a3a3c062807b113e049c7294059826602fc0ae841b01c602dc705820900b202d47364123821a0dbc770822306de043405f805b025e0f443b38e6d0b72063c0158585026617a41ef8ec706c610842b681230c290f7e37e80b487a304bc05f876706de0434747805d025e02fc02d81331cda00c404387610c7a4a1477685e90b66038490a40b58062021c3b191ab02ba226c05a91de86df04bc070836500561f441b7805d00b238021b7c2eb06ca00ac3e882f5045a05740ad83d1005206341ef812f00b602fc95685b7026618e41b743d1825e016c05f92ad06ca00ac3e8813305ea0bac02b8079045a0f443b3836e87a316dc32a436f86de19247658dc500660fd21b7c15d1cfe3b5c018889b010e07d43b180b7235647da097c08300122b64099802b021a002409783d100ae007400f80bf00b616140418de1005a021c3b0863d01e601dc74792851dda17a42d9836e825f015c00f8ee10fa201f403c812f1d5d0f46004808307a22b64004810d00b602fc231822287a34864086802b00b602fc1e985a304471924776410d80b60434016802f04464a946e691f91bb5088e05f805b005604340ba80310066000c2c28133044600047358363084203842b78fcf086642047318e7f031e16e42f4836f8c6a185433c856c84471d9c05f4175806200cc0ae81610f8639ac20d8222821b017c015805b026602fc0ae810d02ea0dbc0b0841b01c602dc0fa8209010e1d8490d8969113638248428ed686df05d4086805f070e00ac09980bf0ece03840438761243625a41b78be51a164214780436f80be04cc0438763235602fc0ae922d07a2169c0fa80b707fe10848ef8ed682eb043405f805b0b0a17a40ba86150166185a0bac05b0b6602fc2f4810d00be00ac2c2808302660bd4175815d02461ab40438763235618e4070822d246e1b4c05b8f1507fe106c1b791df243a37fc0ba853d0d1d0dbe1b18133017e16142f485b30d5a0e1c765836f11651b4e05f810d03ea08240778363070e016c04186d31bfe05d421983e712dd1b4e02f8133010e1d8c8ed8387017e485c44d853d1d960dbc91646ad803e490a091c5b3024519e639086d2821b02fc02d802b021a168e004801d0b0a16cc00f85e90ada0bc427491970b46198c33d8679035a48ec30b45a3803a16142d9801f0bd248442b64547811e4a0a086c05f0266021c3b0863d0ec600241ae805b09da138c26d84e90d5a168c03d876b0a7a)))) (q (q (ReplayFast.packedGroup 6 0x49861269380a4bf45544278de4a4b30bfc91a4f118a363c42185c30b101d494e8e3918b09f9491e74b87629c97490c7258c38a2d7045c8b552438c4a188c60d52418aa218da917c12d245d48ee429877b0ec548d6194834a82bf0d740af523186460ca465f4dfb868237ea784c5b70ad93a9e19f8ea68df70bbc784415f80d6057c37d47ad865a1eb48aa829502da06c405c822ca3a7474c8e5522f865e1a8c42a841ca45b0834915c59123ed48660de822ca42b0ab4116521384ae0bea908c1e722fe4816107804b23f7162c0d651f7808a06b28f4d155109e37b41778de4a3cf079c8c488530f0e37928f2c58b0421477e320870ca3b317dc21351d38f0621348bb51cb8a0a1d8a568c5b915a1471e18484ff022e059a3f3c505022e1f9a8c4c3110a0a1dec42191889bcb0cd46f251b98ef21d8a41fc32d107d46261e891890e1946de1979326a36b014c38951938efa1eac13151798f561e228b7c5870d0d45ae8cd8266a2cb20748adc50522af212c3ad8762a273084c107913380962112859c1dd03b63d8a855c04b00920a0a84fc329264d22e631888b8a12316fc31a508586363b4c38a5081a41e3c7283ec287009e0a12825c523066a05c2702c3351c09410e0238426a0773c740228282a01f0e9c37e500b9bda1eea709ce131a2a130468e50078b0e1a147fcc55d0bb53f3e1a591571c1d3f1e1cb83ec9f83162c2c382889f7f04b40948a9a9f1b187c05c8230827b04f492c4f7f8b1a185a42dc85b0e393c263908f089e6306440c7822e9e5b06f492c807504613ca629487289e4b4cb414a4f21a6aa0cd429191509e3b0a0c76d81aa9e3346340d54e1f9c3e383a78ac5910c2d3c46351871e8cf70944340867b100d3c36382922e9e13089415c4f058b0a176c73dc55b0c2d0a464278e7b0df20cb48aa884f1c0a0a4405c830103c608ca77ec13d026e00a277acee91de301ec1164291865e148c23a829102e12b363818acc9dd308cc11687bf8b7e1f3a0abc1570f7d3b962608d668ccf199c4064e1788d213ba4c4c33f1c2d261e4c3898900513b7e76d92ed050537b6291833522aa213c6f64edb850616541434ed7867e0ae2769c2850b222f923bbc78902af1ddc0ab4ecf90b21e341fa4ec78b22465275dd32717613ade29581769d671ad415d4eafa2c62072755c1111ca13a9e295814102ed3a962e086cc9d471d6c42c4e9f86620ccc5534e9b8a5a45c272cc5b31cb13a5e3d1834a9d1f13fc74745f38a3e17ca749c4ff06063a3e08881669d1701b4038822c84e30bbc138820e91f71bfc18c88fb041e136c13d87149cc70c641358e629d0b0e14960804d04193a0e2af85650c6939fe0f081d5218539ee30f93549cef0c448b24e7188ce1abc33d8c989b4b0cd4291925f26a9071e0e38da49cdb0cbc9a343ad875a3dca71fc3351c7d39ae12882b69bb70c442828dda9cc7080c17d4e618d0a0a1272ec06f0289396e91285db1cb316d43944e5585de0832729c5b50d99394618891650f064d0209ac51d066a107409a925e9c97189c6af477586221dd48b2426f84de0bea724c7ad0ef13916425875b085938fe0f3822d0bc602e430f8e1f1c0938ee0d083d69c6f01c47c94e2f846608b42df8e2b80e21f3a712c5b30c6d388e1d385d29c43010c1444e1fa29e4d525aec34516b9386628d87909c2f1aec0a082ba852f04a414b4e13898e12fc6b74e0f8a464832705c501080e1c32704d35b094a071403d84a29c030c8c1a548b3821222ca40ac52d068e20526ffc25301fa0a0a6fec3050e1537ee36387289bf34c9c5454d918c6647fa5aec6330c622d7240ac8151b2223526fac70f051137c628f931890b7227c42d4ded88ea44cc0b84de983262d826f2d35522b638126f0c40921c9376e386918b07a1375e26993349ba71c140f582fa9ba30c640d0868105091d560ad825322cd036e28283110eaa059a06cc0db01b11d568c5881c8db3195c36c87549b9b01ec0e44dc98a1a13ba6e2c4ad1add36f634282869b7314849064da1864e364c1fa4d9ba2ae05ca6cbc31905de09bc1064815839a205403b836e9b2b154496e4d919f7e205403d81769b1b0ddc4b44d8b85de0b8417a80cc9a170bbc170828481b30364014441587da10541f54cb5996a04ac52a4c9984aa198a3aac7550d512f96142828711d3013c0d548e791ce23a42b64ba58bfe2e925efc6b325352d86129802896bb0c648b3918104aa15b2459c66505151b1636288b2968f01341f740cda302033417d4b07864e0c8c52a4ad980963e7a568c0770f9d2b3612a82fa958f0bec8c081eb0ad923ee18c88fa9577364c9064ab38042052a4b4c3ef07ca01cc8dd496580e207124a7c1e7063200ac8b7820c91f7083c471c26b05f5235629683470e51232e33b882b0fdd22e6319856c91671afc2b648a783d617d2451c32322e9227e3ae834a913b0c9c0b948658c6217d241fc1350a3a05c241dc4e50845203e2fe93509013079c8a548078ada1ff40df82b88cd319a440747fd8d621ae42b647fb8df24812111c3ad04451fb618293828fa30c349c247c3877248aa3c8c333267103162b980c48edf11249b8476b8a464c6a3b1c30923251d4601e8f8c8e97018c8e3474986c21d42232c36108c9093e0c5824e83cb06240f2471b83121d2a29ec30d0a7911d62918474883b) (q (ReplayFast.packedGroup 6 0x501c17682f700da01c4116806f0e0218ec1148ee30c923bba114c2ed05ee08b4380863b074e3a341148e570c92397a114c2ed05ee08b4380863b04523a543248ea084531384380863b05da05dc1148e110c92386a114c7010c76138417682f309ce08649468f131e0616d421982c1094e08a2946c21909c2139c21f8a2b025619247588c191df64a342534e8d876650aa6cec3a71f39057e0c3815e905320a41de83ab1dc520a676483b11d9906b617b82e5034e06b42c88212839750bca1681cb1da22096a168d9d0b5118fe1a89420801719dc4128829101a1db400580a6839750bc1d392950c7e3a3403f81cb286118fe0d8863f2863191c76c542f878650b41e28db7074e01cc7ce542d831a162c78453ab8e0a1c0c1b293aa9d4b1c0c3808ea480b31c1437f86510c9a36cc02c8dba9dbb1b7c76e542b8c8e3c0aa14c6511d99509e38186ff25e709ec37792f2a84b1924789463f8e0a0bdc17687010b7a42a4116863ea84700b43e14d9da80e16f47898d9d1bd608243218f0e9b3b501c2de8f1305ee0b9404d82131b3a192477d542182aa38e2784c7050e060d94784541f805a00bc6e74c098c463022a0ec4092439506e38294198e020432a0bd1ab0da550561498e4ea8271a8c7625411a82236ac1dc8ec8a8230eac1e28daea81f0edc756540d87860f24766540b8dba3b12a04ce9500d63b8aa03c7050e0606341b185970ad9501638287010c8e043475e54038c8e3c7a2bac5750ae63b72a00d29508ae4b029ffc45327fb17f46c753fb88ee15fc33b521585de48529fcc6250ff54fde18785ff1b1d2d763808b5ca7eb145c27b932086eb160c1ba513384f644ca9f9c31922ce374c31c53f180de17923cdc74b27861db43cd53ef87ee10a2962c0472589021e02e81d5010d48fe2d7923ea7db00fc0ce53eb90863702996c515265a4d0a901c5170a62480c23a53e9a0424f9e0aa8f64a7cb3d940ed9094a44703ac2134375a4460dd29f1c07103914f8605982109587180456151d990061dec42183d11b82026c8ec52bd9cee4af40b853df849a48ba9eec3050652227e298889f10154f6e33f93a6a7b317541f245f58c0e17d29ebc2ff06954c76061931ca7a30c240b3537b80ee4aa2111c05f04454946370925090cb07bc4324df1866637c2235c30926f5096e12d846a85c70bd401585f705c6084a798c03100010f7e19a83de81273cc40494d8f89ee363a9e6c4c3097a33229e3c32f17b94ede18193b6a78b07740e790d29c77161c71d53c18666219a9dfc4b3098612f46894beb86520c941918beaa777130c25e8b088b330c8417d41a5834a16629dcc53d16d94ede74b8168a76b145428b851115414ece3bd842c8c0b462c30253b180f6495a8a6c46307a20bbc8a6521f864e487a9d7c8030a614eb68df8530a75717142b641df8f9212720e8c1df03a2434a877c1e1075f439c1d790eea75306842cc53a786361c52996d32d10b14e9617382dd05094e8e080811aa73f073c0ed8f56a72b06349ca539d86521fea27dc30d09f54e6e6d381e11d694e5e1818168a72b0644107539389ea13cc60653918bee00aa7dcc1f903ee3ee29c7c5870b160a129c6c4bd096633b29c4c4bd096635aa138c31904e14dbe18d936f0e2922d625e88b49cff39fc9c481d71ea54e2673f8f628ebf1bbc145416f8a2e1d7c0b75387816200a29c2c59121794e0e1448287063206aa563c319158d4e0623386bd094137866f090f2a6e31dec29e535b86821ca211ec2e705ba0a2a11bc23d046d498e1a086bf24c546fe8df81709b370c9c6cd48e384e6238a8b4c70104a245a29a9c5930d094d4617782e105154d1e26284bd0986345a9a0c07500ee39aa99fc4f709ea2a0a99cc4f709ea337299ad15524192d868c08b6105f54cb63f18530a65715742a88684944b06340c98a249cc3131425e8a94944b15ac2ac8e60846f27ec512823714254c8629891bf02e5283e26284bd19e108f611e89f7047227d211ec23d0486283a6dec2870cba3b6c6de531f89664bc626284bd1ad12ace00c8ab29bcb213c8aa81e7067a37921fac33107e9464e2d4934b0d12109a801c11d2005098e126810f04c64c640e892f0a2f3045c8c991c684c70934184810f1c1e45e41315319866a04a498c4c0386221dec42183d11806026c952516b8ce245aa98dc791230a203a98ccf251c1d4c5e8c2870c9f7f14148ab87f6996b3efc65a4297865a0a5a984c58523294bce2ca8686a55b4bcc9568c7ca5e719bc97951c580f64712982cf3702aa3e2a981c193004a00740a382c08f5b04a43d652fd80f6470a0e9c1d31eed3c461978f10a3d30cf48f452f38cda31c2978c32f0a4604a43bbc77702e14bbe35d8146a5db0bfc13352eb89fa352a971c3050e194b76234810705e613ba330c5c10cc14b6e7078697052f1e243d88296a5ab0cb419a8cbe852f093414b4ecf866a3b3c34a5241a32a17a49204ba5974a34fc3008bca974b17f45d252cd863a0bea963c20d0bd24aee2c88614a2d70c248b591c6812b02541fe52b1a57a1d8a957c6b50e514ab63388d70a54b17dc108519ba3361d8a94dc19504964a26184810f2507464c3b1527ba3121ef2938ca0723cf0ce418a91e6a4d70ca49234fcf866a3f3a931c2590571216e194885a88d711ac3314855865e3c44351812d10a9) (ReplayFast.packedGroup 6 0x20648d5806d0c8e3c7c3b38df30072197c9408d6883831c1437f84230bbe06b4771942d0d3906b60e0827909561a4c24b8efb0ba63c1c456806d0ece16440f081d71b663ac474a8045262218840d68f0b0c7e38d2456c69303823bfc24b869d8c9a3bea2e9c1e11b66481c75844978382108c2c581cb0b161a4c255827903820e1c036870505ee1c0c176818d1dfe1a7478188ad0ada16d42dc8f0b1d2a50242e98de7045e086c0ea8db31d62037c90391f91c223c1c71a843f092d174e2bd85d30f8e486c94b48ad802e3e7c34981c11dfe1a7478185e70b4e12ac2bd835d00da0bdc17286ff04263ac48fc86f3226638d4783847d0d52271442f8dc7137d1a7638285b30e0218d2349c7050e021a4c9e981c10846217434e86d98c9e3c3a34ec1c108462174349827905ee0b9438086ab0d3a026c10986d9008a3c6236cc64b0ea11aae38282f705da1c0431a863b0b7e08b234ec27904421a7435581e101be368a355c1d704f11a760eb8dd88d2719240e0842310ba193c78f463f84ba1b62315c6211bb912ae0e084230e0a1bfc3158ed10b1612ac3158ed103823b3438287010c824f4c76c462b838250a2255c6151da909e60e0827908461c1437f84ab25763b52255c1c104f2193c76642798382108c1ae806d0e0a1c0c37f8701031a12ac01e82790af618fc2c5862b08062c1458e88b1115a2c7c90e856d0f8e166c2ea85b30b6a2c6c32085f91e5e1a4c406462b8c7e162c13c84ab0382108c036818d0c561c0c37f86850de23ac2315c7050e061bfc783857508fa18ac2fe8b2e8c7f09e425581c108461bfc31f85950d3a192c783847d165e17f458a469d9df63c5c201847d162918fe13c857b095600f40e0842306ba01b438287030dfe1c040c6863f1df6100c58e88b1115a2c7c90e85f90ada1f1c320859b0c7a3c4c40692370b763a6478d869d208918fe32682798382108c38286ff04f2177e95d8efe84f312ac0e0838700da1c14381818d0bbe16544ec8479161222dc13c45df89560704211838700da1aac31f847d16120f942ef885d8e0a1bfc95d46ab880a044458a463f9e461d9c6fb462b963a22c458a856d0cda175458d457588ee2c22255c4ab0aea41040e08eb08ba700e4a0e44ab8aea174c25545df8b1601b43828703031a3c8c2ef856d0b7216cc74e84351e3d177e23b88b68ba7101420190411bba1d9c75c44ab8382108c58a81c1084622c40368b05070e1c1438184e109ce06341f2858b0ada17542da8b1b093a12ac58b45758382108c1c3806d1c6a15d45828e29162a0f9c23b92071c8515d620184051c7a1d9c6e74279a7b215b20e0c06d0e060b9437f82f304f218fc2d081c10b2a0d444ec86d70d1a09ec2ba82231ce6366481d85d30dc2391a2e9c38709c2139c3488485093a174c585457583820d4471680f10ae9174e38286ff08b21854076457582aa36aa0e0c63f0b4209e42ef838700da15d43558edd0ba6205c90d862b01e207046d546ab8c7e09e411186ab08ee03c46e146ab84f2177c1c3862b80da18aa31fc2790bbe0e1c0368ed10c7e3c5c23b862a8c7f177c7688279070e01b41a88e3908f218ae58480f107d509e62ef80f110ba36dc31f82790bbe217476880f11b6e0e1c1f5806d1e2e11dc3698d170f8e486c3558f1b0dd23ad213cc5df10ba3b441c380f107d601b437f86d713b23c5c9af84770db6315475a8f1b04f218ac71c49d98b2a367242ec0f110ba07846d5485d8bbe03c438186ff27364bcc2ef80f1070e0fac036870310ba16440f08dc308ee075c4b88da3279e191c6df485d81e219343a8c1e11b75199e37f87010e7d18ae768857f0d9a3a6403585af030e0d7437f870108fa1aa43e3863d24361d4491f90090b7611fc78986cf051e06ec317862b1aee199c6bc46cd8e061c042e182a90d991d4638187010d961b3423f82a9247e3a62339cb11161219d456f46698dfe1c041ab853b0e85188602792488bbf162c68985df08b2072c6e585d5031a1c0c382858b0ada1c0431a805f0ea2276470185a706ba01b437f8d110c4618841c889a7132e21743ea86730cd1380e37f8ed91e3e11dc4c185fd1389276637386ed1e651d461c384e10e02139c3488485093a1d444ec86231335372e2ef870108ba1bfc39f4dc78cce1f1a6cec7030dfe1a123a8c06d1db23c7c79780330af61aac3ea91ab25021d446b4cf2b06a23902688c6ff0e02264c4f989cd0bfa3b5423c84771c7a0d4479145df81d2177a565c6270c4a34422efc0ef0b163f4c17682f7046601b42ef8df31b96087421f8bfe8bbf162c7e982ed05ee08cc689806d09d60b9427084d909ce2b2c1098f9f001e4aa42ef91e31db246c478f4acb805a162c7e982ed05ee08cc036870509d6138426c86ff09ce072c2ee8f151e9a0ffc2cd81f50bbe3a848f181d50f35177e2ef8e0303aa086c5654d1381e2344a076c2f705ca03b2689c58b070e13842738dab1b3a370c68985db0b6a12746e384770db612146b44d139a261b9c6e34d139b8636ac2c5838700da1c1438184e109ce0634348849d08ee121468989b30baa15b26cec58b0e061bfc34286f11b4d072e38286ff0c2901b603681cb074e4a54a08442389d613642128767084508a61148daf07963b8a114c3b9076236ca076c0ed042501b60e580f1105203c46ce81cb0b2e))) (q (ReplayFast.packedGroup 6 0x1e0c401884d0a62144c4d19315132d106604d84190d4e209c01387070aae15a41b1885d11621b3c3428825132d1b3e3538827004e106404d885d11620d8c18885050a2614c440188431b824c5436748b18a0a0d8c4c589a3084e144c2fb8531234a370242ec6a7104e133c01344198d4e209c0138661083222c404d8459099e1c1c286885c91631a9c41380270a0a0f443bd88030a62144c456c4c51345133e188850527fe203c2fe84cf0815106635385050e0e15942ab85f71b82185439f884b08321c043f185310a1e145c289917102b221ea42ec36706c610ac41ec98b0976260a413c53b06c63b347658760804f1a9c33088270047267c1888505004e007c00b802308b24cbc4c3482793ba1c1c2ab856906c626e434288258cda443a409c45710491a9e35386608d9f17dc21389828d4f11141b1836507ca157c2ab85db0d9e11141b1836507ca1a9c40988258a0e192a409c8130f0621343278dc0902710b44c1844b132d1a9e22287070aca155c013801f002e0d8c01188130c2a261c35385fd0de643a2409c5650abe155c2b48363137210b43c1884d1b821fdc2fb84af11cd1d8629a853922e11b3e22283630d9e200c3bd88430ec20f446e0809b0bee109c3ffc42d13051f2e25984bd13651db625e84c5137d1d86188877b1086382c1e846cf8a0a12f43674751889e114c4c046cfa28e265a354c4c512ed19863308975097a25c2353c4050806376a34ed18b1b811a4e3bd88431cee11f440e466192e20c440bf817b127a21cc1938e970859197e332810901b5192e1b3836326e610942fb863f8136376a315c47708f2036a2efc36506c60f2c1dc91068bb301045a345d385424a8a2e6c5e90bda08ca2cdc5510ab61862255c6e70bb1126e0888ae2892f01c42f2449180be00c42484439a3a20cf49544417861e17fc27b870c81db03b459d85d11a3903b62e785cd1619039e2e087fe80db014c02c86792715016602c84171d6210e402c841701ce46d412e94070b2e01b413d86211e0e38d423d84971df615cca1585bd0b7e16ec771940901da3c2a24bc059082e039c8da827b1e0e165c3108e3508f64a5421c94070e0216cc2ea88cd1e0510e602c841701ce501c8da8eb104f63c1c36f86db1e1616d477d44358d6e127220bc0e70b524b0420b82f705ca20f21f1c2151c9d0be618891751b8106b677784851e5d01663288058830f075c74440ed8cae4a5c413867680b30164073818707c2509407286aa80b3039c2cb805901da188417c8651104a039ca03859b00da3b9c71885b30b7200bc77781ad1d210be602c8daf285a0be2076cda700b2039ca0380ed0b8a3ab2076c05901da3ae43b38ead01ce501c2cd806d0b7a10e475e81ad1d1101661c3844501ce501c02c85b907da4a5217cc6511b6d016607394070b2e0be402c86491b6e16cc6df42f981da039ca03806d0ca2192417c8f131e3e3a841f185b50ece10d4a118f2e85f3039ca03859b00da1c042d98f0f1d321d9c6f5802d24de0be221ac4351be510e60738597005a18aca0f427984f216a2211c49f0d9d0f8e0ea8ea084f302cc24d41c19d4637c20c3d29501cd03b607385f70b520bdc172821301ce16a405992c081cf061c0e0942d01da020c073844507de47220e0c1c1030e50b407680e700da192c7688e99006615ec20183e32439072e3288f0e8383072c0c3942d1e1e194407341ad84360be20c3c0ed0106039c2228423035a01b476481871dce0fa413c8eeb0ece378c20281c084f306b476481871dce039c22280ed01060fa4211806d080607060f08b04830f03b40d68ec90106039c222842300da1c14381818d0b16072c77584030c823bbc2d9856d07ce259a076c1ad01da50b407384450846193c42e8eea81db03b40d680e71dce072c3258eea81db03b40c381c103961c14a0c8f1e8397039c222842310b9070632280e6830f03b41b280e7088a108c036870505ee1c0c176818d1e1e3b443b385911bd64eac2b684051d3216f4789822f04362ff41cb8c0f095a3032076c06d01da061c76880e51c2a03ac8d88dea830f192c07340ed81ce192c6db40e7835a070407385f70872061c0768ee704f236da076d42d1b5e03b487041878872070407381ad00da072c7648ee706b615ec2c5849723f2509c7188ef30d521f1c409859b0b6616d42dc8eef1dee3a442f38657030e20320e5d42d08723ad421c84ab285a506c7898ed1284e072c78b8e9900ba4a14a0b8798895750b4041939b03aa072c74c4497835a3ab221cc1c10c9a039a1ecc6df1d8109e6022807307b202320e5c4e109ce1714939807f23520aa44bf40e7835a09e47648eeb092e36bc9c281f50ece378c01c81cb1dce01b442e83ff08721f2c3b693c301ce383224bc7671bc600e40e58ee700da1c1438086471dde217484883ff1d2210e41f1c6a7010d072e2c8806d03960f8c6d784971d2211647a644978e0a1c040ea805d010e1d8431e928527a63bba1f1c3e30bc21bcc756427980da1c14381818d06ca50b413c8ed11e1e1d9c2c88deb275615b401c8e990b3616f4789821b05f203c46db42f983aa017485342798e0a1c04086818d04f20be49d5859123920f643a842f983ae07840788da284f350c41b2806d0e0a13ac17c84e109b2063413c94030c8e164433094051e5e509c0628f2a84f3) (q (ReplayFast.packedGroup 6 0x14dc00b840b0a1a05fc25e85368a1b237c4b8845913061f444cb4367897a1a4a1b2c2c322bd0d8e93681dd039e430a00bc01706ce14341b2836301d60f9a286c40b02fe14dc0118979098a1ce44bb436786ce0d8c212855f084d11761868e8e802f155c00b88ed08ba06ac000445d8a1a1174476801f0e5e159430c912903f223cc31188da8c3319342b2c5650aae1864476835721e5143622e85650aae1864476801f0a1a23be8978647224d11762b285570c3223b422e88ef0a1a1bcc87948ef8e721172476c17f0ea214da46cc0e10465117e17b845e879b0ecc1e68f68904318943118900900b4e7c00046cf83b6073c0ee8f588d5341fc0ea8f488d4f035c753469da6aa4f0438e4653865e1fea325d31726a918ae011869c8abf15942ab86cf0c31143631588ef0c02263a25dc0b9013603ca22fc059041d007e2b2855f0c6a007c01384458a6e13c446c401f8a1a1aa4205801f08b2209c325401f804e14dc35480ef01e203a400f82cd0aca157c31c834509e21c0422f93c909761aa4013845f0a1a11144a2824711b512ee00f8017063a079c10688390459111635480f127921724013853709f2111430f9147100620143bd88210ca617dc47686a7097523b618681fd02d112ee013853711da12ec46f46a7863a1a9a286c50d0d52102c011895508b225e2353c6a90aca157c07786a68a1b009c3548e8312aa1434380801f0e4a0b348b849558e5e3a0a46bc02313e522de28a8517112d1aa601385370abe155c1b283631d0613c445b8e830816009c29b84f10d5122de2ed83e48fa318043e846cf8a16185a2efc4530ff513c64aa817909e21cac2ef44f192aa22dc278872b11ae1b3c8a3497d860a203a4bac80b0eba25be1818e0092cf0bfc700495f8ef611aa4aac733244d25369b487629213008c48443bb87763daa49ed3711005239e2248530916f056445b48d9898a2362367c8030ef61b3c8a248d9804627aa46bc023134d234e0ee90f0919b469c23548c1849a4a22424c44b07e6212245bc7011d35103e225840e8a6f14dc4aa8249118122c66e0918526a914de29b89dd098226e2456d1632741220617f8da090e70d142f146998d32418a412c3131049217e33f885d86360a1a41ec25106823aca29bc7390a6d209e1b383630c2602cc8cf47a38f46059a412c25105860a1a409c3051c011ffe18192208ec309441618337056d1b3e011811113891a9e8bf86388d3b113c4d3469380462712071c4bd1299009e013873701c50e2e184926a81c71174071436986d210fc2188fe286d3435c2198fe6804f009c071855f0aae1cc42ed4027804e102c1b485650abe18d41c5898f134e27cc22586231e063c043b0445d8aae157c2ed402788160da401385570aca185c1b1850706ce02cc21243698aca155c1b4845b0c290da600f845d059a0da222ec05905ee0b940bf845d041e192e49e824711a5038e1b2836301c64f2c1f540e38816038c34983690dfe192a349c01f05991986292849c81c7102c071897d0e5a192e1c5897881c725bc2b2855f0e2e188c31a80e30ec23c0c3288f1281c70d940ac8f0101c63bb2315c5fd0bfe235a302c525093d177e011895e8ad30ce4914440b88160e9c00f8017011914de01189e28a6703ac108451187720f3c1e2910889030eac1db8f6c86eb00fc1ba440b897e102c26189b888170d8c1b29411081612041d583b91b520da2267c3c31ee91206205836306ca50442408dad06d11206205836306ca504470e836986ce0da424044b98a2e0cb49d640e392fa25bc439843308623c82013c50726e5008e011802706ca0d8c25c87610a76038a25cc36506c614ec41444818a6e14cc277440b88160d941b184b8875b0f1c1d643598bee0d62013c023074e007c00b808d004e008c1b28363090212e625c8f6907623daa25cc3bd07563dca240c0270046102e1e285de804f009c20589b888e71a7473b44198c0a14f2205c4c300450b6e0c4818b05b5009e01184b90c56009a1d7c50508163702013c0f10046155c2af83a706ca0d8c2ee88c10ba209247b6895506ae0eba011c023004e0e2c31589b8871719844098023062218ac4c1838b0f7a05fc0bd894d274222021acce451b8103ee18982510586118a013c6a70a0a03ec1ac80270cc20d8c401877b10860f446e0809b0bee100622c842686b3008c1ac880307171dec42183d1081237021acc6a70a0a03ee2988513115a143c1ac40278d4e141407d883d0a62143c01340fb8046200c3498982804f0d941b485310a2214544c288d91325008e01380230d4e209c1c589b8804f03ec22c86608047100401386a70a0a008c1ac85312766200a200c6a70a0a143c011853110061dec216836706c6143c353850509a6008c2988803108637042fb877b07a2026c215838b899e260a011c0fb0d4e209c011866081f7009c35388270cc20d941b18369220e03ec1f286e7222212144e8849d0a52279c741899f0c46443207dc6a706c6009c28280fb0c96134c1ac91d90a610d661b283690a22144c28a899b11b226aa07dc3650d4e0d8c8838ecb1d9a209c28287070dee0d6428691710a1e14c440088030ef6210c73b83d1103a370401a85790ffe027c2fd84010f6a03ec32c848108e61d24232899710be153c1c58756804f1a9c41383110a0a009c20c83d10ef6) (ReplayFast.packedGroup 6 0xe8c57986ff16220c14451881c87471c0458986ff162206b4172873d161a13dc1d184170e122adc2fb845e87471454420884b109e1f8c38e86450a6105f60d680b50e02061c58986ff16221b5c36e83d90cca1d0439f817d13fa20741c0d18508e90db6425875b08d5045e3ae8e00818b0164734409d835a02d417b82ed030e0db40628117156e08ec04e83a2822f011c08b84e109ce108c1c0927f093d0e061798047018a0bb415b87050e061bfc38086d50aa216ec1c08617085e13ac26c8fa28847139c27084a1073e503a1b6c0b505da0bcc0d68117056e061c1b684230aea0f0c754442389c21c0427386e11d4a108a2bac70116260bb417982b715de138427384a128262c2a1b6c0b505e606b402c818705ca1bfc142836d085719cc760436d835a03c4a06411780b2061c17282f327e20a0c44881170d5615d45714117a7e21364448805905e60b9414182f709d61c0c37f868d0b1a083c15f8041078e10ac5588abd15722adc1b681171c5915d675484771d8106b62ba85a30dfe1c0c05a87530d9a1fe40d6858904521bfc760876b0ce508a64338da6835b06b42b085dc835b005c38187051fa61b9c37f8f090ada16e436980c50cd2031417b82ed0b7208bc27384e1093a1c0447688290452420c1e38867158a2abc55f86250359219e02c81db1cd120a62dc82f705da08bc38083a31d5a2b2c45b46d385ee0bb47e9822f0e02504436947f98dfe1c043a0817f0e7d1dae75483c51b4d1d4e02c82e505e60a1437688768d9b1bb48b746ab80b239a476082611c5119a62c286168b4715d417b82ed0cd2168c2dc8dcd01ca1aac11945a3816a19a417282ed0dfe1c0417986cd05721a4437387a110f605043a9853b0b4639bc3558589271e02e441487f90ed634946918eab1a351fe653c8a3b24a629c22d1c7530a7619a405a86cd05e60bb415c86e710f604ec0a087a10b6a01bc17b82e500b203ac106870509d6136437f8701045e03943fc85590c2e10a42d1882910e225ec47c836712d51fe600b82f709d602641728059041a02d438287030dfe0bcc014856d008e16149c78829078e2d6c5ce91d317351d4e33480b50d9a0bcc17682b90dce199a366c06f0d9a02340bd92668d9b1bfc38082bf24ce05e43a14669816a138417682f309ce1b34373866910f60adc8e4849e8d9b02d417682f305761b3437ec5b91c551b3607286cc8db3073c74446cd89c2139c25080b50d991b4e46b8ebc8d9b0bb417982b71c9e0bdc176822d1d8a381c7448489043223fa334c6e710cd15d605a8eb4885f191c3268f1f07861d4c76c417580b207740eb8e64816b19a405a40df83ba073c74c40b5912e02d406f81750db23bea0bac0df0ca205d21e3c059078e23cc73e43c783f207dc6f741758c9a3bfa06fc0c50e0a1bfc2c78616818b016417b82e5041a1f4c22f40b5912e016405a8e791df63b442c180c503ea037c6db83c103b6226c248805d1dce472474c40df85ee0b9402c80eb0419031644b80b51da23bec1de8897016a031402c8e7903b636dc0e78e99092e38e47688479048a2e52062c897016a3b4448087050dfe3dfc2ba8f16816b240402c865100020774a158ecd00b2000438286ff0e02037c6d983c7016a07d430d92411efe0ffc10b8f070dfa1f1c8d5863d103205d40628f0b0dd21b3205ac3c700b2000401f87050dfe02d43fc83ff0f2a18548ee858d0da63c1a06fc0df00b20bdc27582e509b21bfc212842e81bf037c3554901912e2404326864f1df51b3678586cd1d2924060e58efe91e707f46ea48ed9b7e190c6dd48df839e076c6d148b780b20bdc172820f09ce138424e8dbf035a22dc1dc8b9691b7236c31386231865236e6ac86251831235e5658c0917fd22de02c8e8103f23c7a44bc6ff0e021bcc1ab87409123011c15f487b8e061c042da86ca90ef1c0c37f85870d09219e38187011ca5209e2a886ca904304440b247cb802e0cf40f382510f661d540ae82e3215600a49a092188f270cec794479185de0b84141471380a616a47cb87128edb005c055938687673d7c7b183b31ec1126e087849a89e34e342784751802e16449e7469d802e048c004469380264992315c01724c622e229bc0d7030113c667784ad19ed111625e8bc086cf37c48a78fd686cb1eec9d040e3a412007a013c0d7068646f2011c43f1f85005e0138537002e13c43b64017804e005c29b802301c505be1a193008047005c0c0853709f205640b786ff06ca1454011850b22e214ac3e54365897a27320b7c3670a6d008e3a8939d0a62200c3bd86231d26265a00fc3032469005e31588db02fe14dc0bc8445116e14c4400884f002e007c01188d711221e441ef8908803f18ac46d817f0a6e05e422288b70a6220048d7884f002e007c37f882702de225c43b879110ce493405c869310f505be31588db02fe14dc0bc8445116e14c4400884f22aa05bc34e87911fae26aa0b7c62b11b605fc29b8179088a22dc29888030ef620048aa8017062a007c19c924d03ce14341ef80b902de05cc906846b024a0b4c49c892502ce0d94157814f01ca1e4a34ec84f1216208434e44458e5e05fc22248db82fe13e429b462b802e05fc29b8751104e18aa349c6230885186619b83648acb0b0c8f7455f8a2a1e422abc33327f1143619c85e2881704a425c401782fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9400a81190ab215ac37f868706ae1aac091c91d098a246206fc35702ea1f2c07c86ff0e02159c2ac861702fa037c09188c5118e22f428a85ff03964fda0bec5670ab21bfc30b818f002a15ac0c986cd0dce0ae413c83c70452229445486ab1d8a493c0be422981d608a213cc18f031a226436c8e6882eb03e4172827905ca1bfc1ab8a2481bf063c0c6817501be39e213cc015004a064c0c682c904f1048e0c7818d112103e60918355032200740c980f905f5048e0c8819306aa0bec1ab818d031e4e640bf8123117a13144614971924a27a448f86711381249649289110cda24724b5c0d70459255680c81d72071251685c81d7211524e684a81f71f592496337867513752486282890da2ae3702485c10f204124260c88193062a4e549c882fa9203184c18e939491ff063c00e80250326051c76b814a91f30c9c194889291e713fc19184a691db063c0c9833f02821aec160445f88be13f23e5c7cb02221f2c45bc10f12211f2e0bf817b0f961cdc488894902f622dc44687f90e62224a45bc9c1064e1daa3e5c7370e6213fc3e5890f0f4624823e5c309238e494c3bd895b111a1ef49d044a78612491a22fc84d0eba4f5a091c015003a00940ac82f10232048c0a2845f094e21a40948e4c894f009400e8159024605140c7818d1d0e399c7268e270526098476186e11d7d117e0128123002a0bc408c90bb1219048e1758159031e0074012819302450bc600a80250326063413cc11b0505082628b85230a42357a091c2b725de0ae203bc44b0885012e0ad815d005204849be404988be0ce418981e70eaa012402584e905e2138c17190ab05060a1c049818d02461f2c84c8e8b116e49440e3817f01660384077822d00f6129c03b88b909662c642258b2280ef2c5c5908b33089222e2025c0770166117c19c81e70412452c0d080770eaa012c04984e70c3e09e43d9817911da113c2298c9d14f6387c69748ed83ce117c03b8339062646043aa804901d6038407783a3045a01ec45cd05b203a053c7b0420980ee0ce40f38313159a012410482890b1a03841d9c233085608b213cc077009209e41d982091be90ece19c831304f21cec39c807708be459c0f391810eaa452c13881a1009622e41d0838501d603bc1d188b707d2384a13cc0770672117c8b3824b0f660c4c8c0875503ce23b48a581a10096024c30f84e704f222e47e9873d0dce05e405980eb01c203bc1d1822d116e01ec1f384a306d60ecc6c48d411abe17f41f9844b075d0ece65a8da5153648bc52a427983ce23b48a581a100ee117c19c87550626460413c80b301d603bc1d188b71d0a0fa213cc1e711da452c03b827900ee03840bc833903ce117c3d9807711da452c0d087550096024c273817f045a3ba4038807f01de23cc1d98b3f24e22cf2479cd1f1a42479c53a43b3a1de0eca476c0770166012403b82090512163419c861501c2173203bc45f0f660ce48b381e7062608340cf80770c8a034477448d78622113c6c740778626079c19c8acd00ee03543fe4077a49a01dc28648b9a54e4894286404983ce117c18983390092365c17182fa916f01e403f822c8093117c02483390eaa046a451c4811ed1226e859909303c23d22448c3631131117e19c831302fe22441798059050a1c1417b87030dfe1a14370889b08be02dc106489b85e601641418109050a1c1417b86ff1efe226c1e390ab2532038408d915f00363ba244dc6650dfe036c44bcbcb097a2efa448c2f300b20a1437f87010d021cfa43dc2510f961c0c02c845f05320a1243bcd9302e121c63bd8e928beb07bc2fa486788d204e425046bd8d861af40d64835865220a634a881da292007a3fec1e70ff9201e0f391bd0ffb08b48bf875104191e8e18187a3003d1fe6194876b85fe14149234753a2aa3f5a384d31d1fad1b4e1818e971d1d081e153896480bb080c10382fa806700cc1e0805d1691108e2ad82c504a215742a884228d8b16a49c284268cf717a42de81ac8ce701341a983850b261c5200bc017158d19a600b936e8c8b005c6f445c9802e2d822d1c0171df915d600b867a8adb005c45c40d9802e0362273c01716b9033600b80cc89b3005c6c5442f802e1b12049c0170125048e00b81228857005c9e74299802e0a62211c017100d0f8e00b87fc87b3005c9bc43a3802e4cda111c0172489085600b9236835b005c2b64029802e00a20c3c2c523dd05f6a0a8e8882c3476c1ca40b5808e0dfa04ec09d035a02d402c81dd1cd103167c982bb0389027604e91c9016a031405a870302c205f42c986ff00b20bcc17292ab05061a320bec017035a02d404e83a302c205f40c785c90e0a1c0c0c3858f0ada170c37a8b0e830f02d475c805905e60b9405a8285035a15dc04e83a302c205f40c38ead0d56168492d8051102e486c10a924f1c9d061e02c82f305ca02d4142817d030e117c5ad418782fa1bfc2ff8c5882c305f404e81ad016a061c0628ea907463ab40ee85a10aee088c92d8e731b4e206440b8e2902c2486c1f143a38e06138438084e70dae20d4a05416181fa010c0b04187a39202720bec0b5035a02748e4940e813b06b405a809d02fa0f3c6d3417d835a02d402c818705ca1bfc179817d050a10aa176c305114637f20bec1ad016a1c040c38b1305e60bb40be8b0f0dc20ae4577832f0cca) (ReplayFast.packedGroup 6 0x2bd43d7c5fd1bb51dbe4698000842b0cf43818701237a1c140f3822d231a08523a9c33d05be095c12c83a3100d1c7619e81e7045a06f437f831d0e3a0e8c0ad92128e3b0c7437f833d03ce0b8c8f888068df70c6443d46d986061eec3de91550ef6450c0a881668dab0cf4177825907651b2e30983a106a20842354c3410df5159e162856680bb016402e46a389fe2082240c3b909010eb61df83ac8d430b9c90a412780b2049a34dc05910711a5629588668acb0cdc2b24687858a20f2342c58327d906ce17481b28beb01647ef45df8b1647da2ccc60b114d15e602c8e648aeb01646cf427584ea04722b3c33d0ae9158617f92608a370cb496d44d980b2398a169d407106109e62c28e3a8417016447141b385ee13620c9c52923fe17d435e418384b2198a0bac4f709e62cba091cccb057900963a98800803b15840c8819302ea007418a93950bee00ac012834f039500960c8818d062a083404d93950bee048c0128ddb120d009618a93950bee06440c6820d0136376c0c8818d062a083404d80b3131a140c105816902ca0b4c16a8109004a0b0c46281b30f5e1f7c0c141b3926606cc14a812902f22232091c123123e0c240c8818d062a083404d80b3131a140c0b4820b8efe1f840c1c191031a0c5410680b3131a026c9ca85f7030605fc4ef41838ede2692091c191031a02de18a820d01364e542fb8dda803b15840c8818d016e4e548a5831d003a06349ca831d12b606448a5812324a6252205bc1750ac206440c685f70306082c16e8321041a026c05b8901048212c447e420b8bee00ac0c88193016e072e37f92cc816f02dc18c812304820054483890506da37020c7c5f705f1060e2fb81750ac2063c04d81831bb6256a0c1c20b0bee00ac0c881930dfe240417d893f0642140c13c886d02f6072c4a881830bbe258213cc19103261bfc17d832111ea05ac0c082790e5a146a13cc8f5018625020c7c5f70ac206440c6820d063a0c644ad8921121d05d60ba8561031e06440c68279062a15662b3856884f3063413c859912b615642bc8783127e213405992a51b811666436819103261bfc18e93950bee00ac17d833d068a249c4b081810afa1cdc4ab4579862215643c1884d101d15662828191031a0f443b1809b22e6243a0bac561031a063c1818579064e15649d087bb0f7a45543bd8c030b3205d48a18151228916660c88193031a1bfc18e8901272a08342fb809b005612c417d8345132115e613c8191032606342bc86ff063a24049ca820d10ea17dc04d8503005616649db4579831a09e400a888d110a300c2828803228e21e22b5c34505f5159e070820c8ac3037c46782491131156636c93a08a3b148443b40b78ace15640c8818d041a02dc9ca451b90da2584291915126ad12c628193b6883b1aa40e781db1ea50cfe19c890885e3200c2a34243867a0b020c1c8f50c4a25820bec6251b4905d600a89de8247007448740258326063418c8282803b00540128123004a00540ba801d13bd05d64b8830309f205d40be916b05ae491a0bec30313821f14411887d06520c8c4e4892909620cfc4d740258606009427c817d1382247c25489d5083a491a0bec17d097a24420bed25309f2129c193832310fa24a425988ed135d009600a89df1232007692989b4802b007400a873104861f2a00ac01d02fa00742ac8015004a15ac0c9818d02361a140c1828a803b0074178841d864e0ca4191888d13de0cfc49942f18da62702121c2430492231a121c3290a3a007c36983190f7a210c3fb88dc83070c6412388eb1d5623720bac9e9123a494c4dd401d848600740bd81830a0a0c0c178884d0e1605d41938da1248e2452178c3030eba1e0c9d08e77021e21a20c1c191031a0bc41e8809b22e6060a178c783109a37042fb8191031a452c0c1c183064e1a1a0c1c30306961ef442181831b421a1a0bec92502fa036a00ec7310039090e4ea83031b4205ec44641838fee238200ec1830f9615840c7801d004a15ac0c982430daa0b1417882dd056e05ec0a3424383061f2c012801d0a36052c0c7818d04860c6420e893313aa27bc46286a3025a41340e79058883b1f2c0bd841c8a3b0ca434a441d91f21a544eb8935112604b428e92bd02222722121c1830f96146c181857902f623e4121834b0f76213c20e8da110d51a561818193031a141441188b30f4515e60c187cb0a360c0c49689d71f9e05ec441424391e2090c463451b831e0b1441441838606060c34a883f06521b2c43089e913a6146c36987f9003e0be441187bb0af2213c38e93430bce1a8434d88ca905323fc15e46cb907e0ca4365882913a91b2e41f83290ad615843658303031e064c0c68505106a208c3d186650cde042448a828b05ba05ec981483f93de27b4181883f0f7a4e84454483f90864c2c4e446958d2a275c49a896f0f76455441f88a982f6224a34ac329003e1eec42788a90d2a24b498789989153274c20e89308db31eec8aa884f0db1229618293a09123073c0ee90dc8fcf145c43b47c589ee0c1445687c488bf117c16b87e69113145c906486386461b4a411ceaf0695072e0ac81ca8db338147c69354867f0cfc0c781930282208a343c24710c509e60c78191068625aa0e5c701068e46020bec111116d037e1a780de82eb2224337886881bf03e40ba80df02fe)) (q (ReplayFast.packedGroup 6 0x1c27c84bd0f4e26521afc0071142001c1b0835f26ee1ee2268c00709f20d841af86f90a2a13422a2d1bb240201e41b745418d6e1abc07c4365897a001e3d2800713ca26dc44787a506ca254c181800713ca1be41b0835f09fe21c2280c2c300910d963d289b70f4a13fc1b287790982276c216873913c10d963d2800713ca140444642ed86821afc39440078f4a001c4f0872f05da254a1adc46719310bb63d28249117d002e126916a800f1e9445487a513b626741b288870a32273c003892f02821a1c48d9253136d001e3d288ab12a61414383854d0a96001c2a285410a920c8c1ad84a7048e1b4c176800b276d221e3d285050dee0d841af87b50ef210b44db43658f4a221c4ce87a51156254c18885050dee0d841af852106c922ae3d288ab0e66276a455c7a5115313044db488d82f2221a1adc7a512a62784446835a8a030d841af86f90a0105de295819102ed229e0f581e925150d76227835c914312f44a54899897a12cc4d84895897a13144de47e5897a1ccc4e5435da28e1f941ae488f8a3e2672446c44b13390d761ae835f0a261102067c0d3019e00a221bd355086e3812445c04d22b9220e28184a690e31ed43bc8e8e8a03148c3da435b86b60d7c28047a78df20d841af851f0f4d21a6438921e8f4b220c43487a502f62254194888c91071e940bd872d111e220c398888a911b1b4c43f47b98f7a007a280c3050a021ee2438c8710f79221612889888f7317f43dc48839d5621fa437c44b0be521a60bf87a502f621ba3d2c88510d21e943968882910b1e94396832710d21b4c4e548698f4a1cec44289432676148c37c885310d213fc4a54885903a0cd4442481d903a4cea3acc7590881221636989948f4b1e94442817f12b922163d2888d13e20cd4442488d8f4a1cd44ae8327110b1b4c4e147a5911a221444687a491271eec45247a58dee0d841af850506221ed43d287790f7621043c38e771d1e1d8c385920d0cca224c9d0894a912704240a8904b1246209449b488d8dee0d841af87310a0a0c4444683650a42265475589a0911b1cc439a89591d56252a1b2c7b506c91e9e3d39326910b148429189a8910705fc4b148818bfa370243ec313247921ee0d6915e8403080410540d981b205da43cc4c519cd21d66b98d8924a631fa436c2a705524d9242ec25110b921ae3b18e4922c121a61af83610f49219e17f810f10c33a5c0b1483f8622363a41ec60701f119d628487148bcb4ab463d8d6f0cea36121edc07307b617923b6c1ed01311c7602791fa8d7b035c118467b8cae1b6c7ed46698cc613542728429258112ae2da84aa8c5716342f580f8833707740cd4015802a1c72254c0150951064e00a81928b47005433d456d802a1af2211c0150845159e00a876c885f005431540e7802a039a1f1c0150cd10f6600a85a2874700542b3433f802a15b206cc01501b10c8600a842e835b00541f14191802a0f620c6c015074503e600a81ac80530054014405d80ba06aa033c0672571007602987c4802b0054122801c81bf077480b40b78d66235200ac01502f622d445e4015802a1bfc05b88ab01be03e419f890106420cec450817f115e231c45e84f508a64fe205bc2470039005605b88ab002a060205bc8c50322063405b80de907317f417c4835863245a21dfd0eb21fe0efc87b48318686072a0efd27303bd20a628587149043067c322480785620ab417d400d80c2023c00647e784ae4d623efc07f0d351f2e2cb862084b31ac412c82ba8f8b09ec42247538026003c0a546fb808a1e7228ec2a7053a041a254c15b07460b8a17ec51510b505d60ba8ea702f60cf49be81e7045a46f437d871d05fa2cf42598b3685fb0bf45738ae509522b8a17ed25316560bf42598b2085fb1414102c8cd228d05d619e937d03ce08b40de8753042a081417182fb062a46f437d871d02ea2c0456e925315f105d63e2833d26fa079c11681bd0ea646f437d871d0f960c9c17e8aeb1682201c19e937d03ce08b40de87530e3a1cc435a8b27167a0aec2908175228e04948df42fd864e0cf49be81e7045a06f43a98215040a0b8c17d82fd237a1bec3ef85050a3a049415d86b5094e2ba228ec3270fce2084398851d16492086193851d16451f9e19387e68fbf0cf49be81e7045a06f43a988290a0a0c9c19e937d03ce08b48de86fb094e2bb23e5c33d26fa079c11691bd0df627e419e937d0e3a282c9298a028f8b0cf49be81e7045a46f437d871d0f8a1f2c50591d313f11f2e19e937d03ce08b40de8753042a081417182fb05fa46f437d871d0f9620843ef8aed105337b43dd801e90432bac403cb43201649623e5c327067a4df40f3822d037a1d4c10a820505c60bec18a82fd237a1bec38e87cb15d62c9c2908877024a0aec3638881166d1f2e36b87df0e8e0c9c8ba880f1b821f2c57047df864e19bc41147cb8bee116c10891b5084d1f1619e937d03ce08b40de8753042a081417182fb062a46f437d871d1602474c56e4205867a4df40f3822d037a1d4c10a83a302b60bec18a8205015e02a4059809b237a1bec30f871d0f8a1f2c3ef817b0b460dbc15d81770d22143c4038b1d167a2d0c28184532739201e6018ddb10a61c642fe8b1e8fbf282c3d789fe8f971f143e58b1d15d6140c19384a68f971f141938ddb0bfa1dac57047c59602) (q (ReplayFast.packedGroup 6 0x27e4d2891b08fe110c04f81e5123e13d428988e71006210c3bd8801235e213c1f9853d228a3a4c5aa8b531192042c9ce932d26ee18b497186290cb61d242a741e583ca08e425e8bac83cb13d422482390889027e22184f50ffe270427a851311ce202c3ae880310861dec40083f303ea11fc1819145272e3a4c3b181090216027c44f86f725c637f440987b50bf619643a481e5049e0c0400f8beb17b6050475387e701a623e244fc01f18791ffe3ff832509ea0c0c41c8d650a2a227a4b7c3191155247e5a58419183d110e2218241123b12f460b444389ea144c4738801235e110c405875d10061dec3ff896e923726dc4d2891d1236302c28984f90a62202c3ae891e92370c9427c89c309f2144c29888011006213c3bd8df11236451248ec4f5136e26944de891d1385271625e8c629387270c28a86d31aa1270e181889e93833084071c51501c614c24dec4f5136e269428988e71006202c3bd875d0ffe26f24dfce930ec62f523ffc4f50a26239c405875d0ffd26f600f8e93185526ee2628d2a936f26dc39589a50482131460e49b7936e1cac4d282411373131460949b7934a26d427a851311ce20048d7844310161d74401877b12df25bc7498be2936b09044d2c9a5136123e64218dc10bee300c0c68319033e23e24d8c4bd19c126964d289b1136712f466b49b1a67226be25e851311ce200c421888119e526ae6738ce91d5633824d4ccdd19b63aac66b4177868e02bc05480e102ed110e2958dfb1d4e187c22149a78a5e1d1a4d2c9a509f22fbc2ab8cdf0e56131466d49a5941e1cac4d28bfb17e213d431d86230ca626a45ee49a5941e1cac27a89a5134d26a60a08ea701d2039483981531ef1269e2ab8cea934b283c395851309ea239c400884f1be2268e25e8cf48c070444623454f8c06153a221c0b9088523b606788ec934317f45e8499f9ce21a0407c499d9f82176a4cdc6e90941266631186529157210c455499786224ffa4cacccb24fa0a9c2514993a78a00024c8c047070922ae99188aa92c31aec4b046c186f20fa214fc6c10d920a7a4c7c97f0bb5110e2898442931b088c106498b8bd238924c4c4c5097a34d24c3d20d17d1258e0df89628e231c44304928a930b01d48e149318416083214fc29f1261260e26284bd165926062c291e492ff0e5c2da84a292f739fc66583ec921f195448749798a5237ea4bbc3ed07ce162491242f785ee08324b8d0f103ae43024b1c6c905792586363873e92bb07a404c490f921e18e20c1c467030507360e6849e81030e64040495b842624d430a495982761f9a0c1c6c10305255e2dc85dc92a74814109495189aa134c21a494b87ca0fb44a4c04725bd250e0f38315264a46724a0ce7111d524fe2a88fd091df23bc49ec6430c9a44a249bd16d042117ae2f58614926b084c2c8820c9267226430549319ba603e2497cccb0b7237343b9492d894a1b9c2dc91c50945099e126810f04cd249e1e783c31ed50096012914690bf19fc493885e92570f9402383ec9253094435d833d058a457c1438927a0fa483a492c5290c12183c273856d23fd20ee26a883a8b331c842cc492386520c8c52d491f803e305248ec329064a308248dc1111a71246628583e28b3316642b64915867e064a418c1e71061244e0ad8e1691c7238c056802892230fb41f385890709243e0f582128ad71c040f3856a92133d840ea90c0920f144c03b49058a2e4c82480c4e7012502562f780948287050c09d802891ff088447a48fd9a16083247cc22304252216162888491eb0944160460b8c22182c07c48e391c600a2356c6c90d821ab2370c6e10dd20a1a137c05904dd0eee9b183ad0776441a478c32906664f1a476c13f0322088c04c48eb8baa175c07c40d986860362471c2230ec9198e233866291c30084234928a91bb131425e8d7691a7131425e8d4c919f095c0e548cb89e613d453e48c7841a08442c2913a918b11ac63b48c38036003c08f48bf898a2a7245ec4bd1ad903fe01080ff256922de98f8ee51af5090e0df8242916b1b4c5dc46b78d6e08b2459c60f0c1203e2089c67102264bb2457c555213522b61bc84269153145c45448ab8ef64532454c513151122861bc80548fdf17f42ff8ba28cef19dc41587ee91331c0c8f8487186520c9c550400d864e21c2003c00700191d5e00387568a9f001c2a747ef800e1fba406c00710191d3e003874e912b0c9c1928a2e911f148438c488d821e04446374719865a04a408892bc8c5b18b438c85ab0881052e3aa87b30295221e2a68c6490ff13146aa48718646294a1b2c2c306c91f9625e8a908f730494348861917ad1e9e30c93b10ac91e2e290862701863f5c3c58076852f0a5c906465f8cbe0a123d2c2ad0d6f040c03d814a8d5f0b240244449889218bc9ce454d889e188c9ce454b889e4fda05dc061017615163bd88430a891526198844f01864fd22a2c0070622141473b8169101e03dc01a8fdc86cb0c4c128846306b90d8649e854686bb1e1c429847520961a440928618800f0d7444a800686bf17042a2435d86ba0d7c1b289ca86bb0d8400384f90a921acc46a861f06ca0d744ca45499132001a268c6c70c310d863d2818106be001c3f2889486bf001c44a800709f212f426887830ec60d7c1b08335065e21fc44c89131256050435d861886c3) (ReplayFast.packedGroup 6 0x210c3bd84c509f2048c17884170a022e9a3e8c0e30fce131469584f90b391186465880086171d8c51e42f18ec6317a07dc80310020b0c8f480fb1505038e22980e305e213d404f80d71d4e0c2c43c872b08c20c0c3e883231c021f043f185310a2613ec46687ed17691f4648087d1124924065bd8b710a264ff243cc30b05e2027c43c824701ae3a9c2628bb316f2144c4ba889e90f30bc4071809f08c3035c1b7813f1d4e0d0c4c3430b85e205e4230830b0fa221e2230c2f102f2038c4d8872b09ea26ba185c0e305e2027c27a8461098a05e4380834302b22e2c0f3817706160c740e58c4d25360832230c179134d110e23087b481c7114c04f82f10886265406b8ea7120213d4071462d8b7e3adc09c813f129d110e229809f05e226540bc84f5134a2e3c316860106c20294221877e934b027c178899509ea145429888030ef614f427a817901ae3a9c28a853110061dec9dc8801109e46dc5c149958686035c75b813f1d4e261e0f38ee8929f0c748c781a2924b10646544901848e2402483c4bd196524065be8863178123e6401892c919b17f45da48cb86ae47a23b9c33d24791b668db8a6089e7034406a802885e30bc491344d7858a135a1b6c3030db24e82185c31d068a079c3aa830b09b600ac17185f7015e452c38a8093034219f419f430b868a079c4928f97229602bc0d0890085e30bc4399830b013e0db42798739155913ce1b6840b8a2a1ce420585470d5e200c4af8a4886db1ccc1b685170e7213d41b0854717a2200c357877b0ec6320a1b6c7390a2e0ce41b6915524be483417781e7119613ca1b6c5171002151a178c30b013e0bc41b688f9098a1cbc555436d86da131427a8a5708a6194c3118a8c86db14541b684c506c2287a205c36114410db619c84f5062a079c28088f9002a035425481cb0496095c0c6820d032a13149448a4685e30c2c04f836d08160bc429e877289e70d845bd440b813e13cc20584c5119923ee3aa88fb0bee183c015894f159a063406a83b2919b13d44668129227e12e2466c72f19850bc628b82f08817027c27984f5098a44fc2058cc0907f131464042f18ef60bc2279c1e7062a0ce427a850109e61cbc00a80b901aa12a40e588990496095c0d1818d037e083411781950c3e4a246368907228d13ce28b84c5190223342a3436d8a2e0ce427a836d1002200c8aa884f24be1dec906904b08ea079c3b1853d024a1a4427986190b3a2dc2279c4f50b3a2d7a1b6c5170a8d0c2e279809f0e661c1c20c85fb0616288c28a8453125e20fa185c5fb0e661c1c35789970a2a0c2c1b68a4a91970b1c6f6470982520cb43a444f3813e131427945fb8622145c9ff44f389e610644cb8517143d13ce27a83150f0244fc298918910051336489802885b3469c22e41239a86351204fc2d9013e048c2668c150e6626e2266c12305b2027c279817909ee132c2668987089e189c3848a850e5e4cfa279c12305b2027c27987331a5e451c40091551fae2652279c09f05b2048c27981790fcd13ce19884f3130e030c4db890489e715244dd412385b2027c0918c0b272616744d2412385b2027c09184f30bf605e4465412385b21894199809f02461fec0bc89bd889e29ea091c9bd05b2027c1b386251b4a04940948123193926f616c89b909f20ccc4dd862f0ff626de262913e934b05e4514499582f22a124c3cd2f0e5e34b216cc45305b125461cb895091f313145544773898a12f45de44438fc24c4a16cc77305b223e404f81790885248e25e84c5184d110e51a831108851dce04f87730e660b6447c817909ea248c29885130a2a2a3a491c4f51006210c2ab89948ee70b6447c809f02f21dca483c801235e241a3b9c4c5155217f43c0883e85b30b643b984f50a2e14c4401809f0e66210c47c89b709ea16744d242d98ee613d428b85311002455447c898709ea145c298880310862004491852912f21b1c30f89b7235e45541f98441070e12742518461024a1ed416c8170924705ac49149b79102307a3b9c4f50a2e14c44009155013e0cc47eb8171024a26dc399920d0246155c65541238d760b1c0918772936f13d428b8531100245547eb88d2936b12f454c49878a2e13144c349a5910230f2185caad0616292a4cac8811559247e48f821d04363f8a49ec5bf1b9924be2fe86011441246e2618c00834706344598213042207ac11181a301f107360e6849c91f3114c04f8739123623e4491c4c509ea1e042988801109e248c4978a3326aa30ea497c4f50aae2aac3c58d62924724bc4918c1d0b3a30ea497c5570c4e358a496c513113d248e5158623146d247e86b82191fe9246e397809e91f305e404f48e7925e24b2464c15b25b901762c8805c8db313e436c489f89ea239a43ec357113521de4ca8e0884ff193c49e42678612099a137c27f04dd152e289854a833715dc0cd4823866e21f2156c2ad25f91f7e19389228cf319e43ef4423867a108a3ffc30310450bae193887680970bac02547e7898a2a0232cc30310b5027e3f38659013e302c19286d31a4d027e227809e8fcf114c04f4749821e4af232cc09f089e114c66a462d8a7a2e3a314c5fd25c517ee1b38d268a9f0924567444981ee001a221d3ff0a2628aa127c319059e22aa04fc09f244d08e65c7841919bd027e04f89b5097a30320f2c4bd1a4d)))) (q (q (ReplayFast.packedGroup 6 0x357c3c58d408a7b14f44b1893d0482304249ec24117b2220c16b893c930f220c5ec4963848230d249ed16b184924b662e85f318cd2466104920c920312dc6e248cb824a04b475b8d7c8f5303449ba400b997e002c6b946719226159a0fdc2c304a24e3c2ed92a70b6a15920b1c1fb02c619c40bc8b888ce3058c0bc81fb048a2bf229eccff098233ba18bc00b19dd058e0fd816317121ce45e484c11775058e0b18245140d058e0c08739269e058c96a83170a7a32ec707878d10b24c9c6ad453d8afa329c99d88530ef611746574317a69e0c1e6c384c11ae50a5e707878d10b215f49ab8c3484d3483414b87870db61ea20b1c18102c60b0c134830723d21de422e824516550c1e0c0934f1ae61ce42608d8684d306040b1826906ba1dec22e892c84d34d3c49e416383024d3c480826902c619c463841638e7209a418b853d0a164d241ab824523d21de41838919021e058c59186231b4a04944b181f703fa425c8e690948ce3117446587788a7b0d5c8f48779048a14f458c426998fe1ce46c38d73021e1174338877d0f5609a459f494f821e408a480c181269e24f41ab811d1202043c31d9243204524f611d8c3892332cec7678b328f531ea4133491583de4642341c197140d181e9ed874486b74a3c17641938326181c30689150ada19f41ad41938a164e9c43289190d0618cc0c9492d84763092492c2fb044a0b02480c23b17b1233e306891883f707ec123872b120107ee0fd824716ee0c8c4674901979a0ca446748f994621dcc52241fb83f6091c5e48a1d11f22d4406b8ea7096e2f0a47cc325119f1b4c5dd41fb869207ea466c2e709cf0bbc12a83b289b71c3c76940a38a460c0c19486f9003e216c3de862305b6028a07bc98f0bc1028e29183030a060ca400f93b705d61e8c3dd80a301ee4554003817281270c740f3820f22fe0d1438087550342024c319863109ce136c1f148c586824aba394c34123de457c49e8728917f079c1a2831d002a038406a812122fe24d444c88b3067e06fc439465f8342197c76d418b8492090456a41898312062c18048a98c46192a437c3f30c4621ba451c6250c9517ce31283f30896030c2f944438a461be4221856e913f49ec45240a58a061804052853d2596103a43fc3210e5121e62819396902714ec878427184e244e2400c31d0c1e161c38a47eda74613ba3f3d10b078a3dda3f1c2d10ee60b3a3e8c1e7067a233a3e0c51111451ee61f785b707cd1d7600780dc8aaf043c0888c5a829712cc0a5809f0aad14c628a87790ef61e0c4278803109a4d548ef85308d6f07b40144557897a34c2178c12d025629320f2c247049227d20a5c1e505e21cac0a5809f0966155c29e877b100624b443f4557898a2f120f2c14b03ca027c25987b90a26227c401877b0a7a0c0c9ff8bc68297027c17881e5029612cc2ab4629868e1adc1b745fb90061dec4df45578e56155c12085fb0c5213146174629868e056438087e68bf709241b68a048aaf155c1928323064e22fc2628c2f196e035c00a455786060d2c26287bd0ef623120a5c1e505e2027c259814a89eb0c949eb414b8e0213d42fd8159068e1f040f380d706de08b403d814b0aae200c4968d570eba462c314455789ea1dec42186290aad1f063e885130f82227a3e8c24118311f06401884304821f8a2fdc8a90bf60c149ff45fb86da2a7a2a3c35720b507960f2809f0a8e12cc5c387c10a79151e0bc84b303ca0bc4397809f1152151c401877b0fa214f42fd8bc68fa314f450d47b9975e10646ab41e583ca1f443dc47e783ce035c3f3836e8fcb39644ce47d1896605e4178809f0e5e1f9428b87d083cb07943dcc09f2719079625982f1013e1ccc397817903ca1ee428b88be83cb027c40184c503c91f8e4408c308f831dec47c8ce28f73227c43f873319c51d763b18c648aaf1d8c63c446183da1dca178c2f1013e114e25988bc88170bbc170828685e30bc404f84b30a2a007c3e087e3113e12f46a44361837e1432178c09f06c20bc42598cfc87bf044467a42f1813e05e425993b50a8e200c42188811b061ce426282f086c3027c29783df030212cc28a84f508a6151c2ab836110062fd45c388430686035c44091bd19f6187c00a865319190f7e25981790a2a13d423084bd098a114c2a3855706c2200440191551086308c440840b07be48345ba446182f2145427a87b90a8e0d84401846114361dec280875c8f73145427a84530a8e155c4008803145e45543bd920320961d8c3dc47e79de2052a3e8c4f50fa204a422984b88817102c54e47d1932e32e23aec76314850c2e04480f285e312cc6c041e58ef6231467c8d7f058625ba091c6231b4903ee191832714a1038e1938aba813f027c09180d71d4e03ec0f280e30fa20c2c39582f08617035c7538995061613e48a3880b048e1d745d4881316dd1f4607d84f901c612f42a68d268617091c5cf40fb81f6038c4d942f199460c8c3698d3883cb038c4c44123a44e03ee0bc80e302461ccc07d8a850e6613e40f291471a5d079628b8801100645543bd920d08d6328c6308739058e0c4c12884631a8d03ee09184f9013e038c0f289bd14f6451c31188030ca61dec528830b0e7203ea0f2c4f901c616740f24123936e1f4407187e701c6027c28b84f90a6220044019155241a048c2628ca08247) (ReplayFast.packedGroup 6 0x9e06b834302b2079c18c802701662b343fe46558b9a3dfa317c1e706324ef204fc09f134d17ee685822c813f027c978429780fa0a5a04fc25d018614bc04f81930e8914de29b8a968abf17b430b4537882e2862061c5370abe033c06185fb0a9218bc25e831311a60b246a888ab10a64d5a317c54909ee0cc428b84bd0c5e35440b8831102a214c629881668c5f1e3442c87870ef64d5c6a8845d176d17ee31784bd0bf518be39c88d306ce2372061c733066213e431780c311a518be482844f11a5157e29b80cf016e18bc39987390caa0b244da855f10a6210c20b8313115607c232ac4bd152d18be05b8e6085b3152c8a382d9152d18b625281cc8bf7353c1b38d788be711745c141f1897a2862069c5ff061e228a067c1f1016e248c29b87330ac212f41648739019e0c4c61580d311561e1c1ae888917c5034e39c84bd01a5033e61e84f9019d158625e8a2c8a7b03143b04537816e489a067c59d183d02de05b80cf02f2144e25e8bf288e31314626435f897a311a1a5c3630ae239fa14bc35f1faa2352067c34b016e11c40bc852f09e21cac0a58179052e144c9e684bd019e33cc2fb88d68a3703c4821448b8c4e33aa238c179141d0d2e1a580b709f205e44d183330c5e113c3fd434b816e0a5e0bc89b0816f02dc12084f917a617ec8a341f1897a2f520a0c4bd18e902de26280b681a7050460b40b78296090405b80d2828330a42a58b4c81a712cc25e8c22816f0904069814109f202dc60e8be912ea451a05bc0b70d661cac48d869508b2033c14b8655037202cc1cb892b09464b6447640d381a613e44428c3b0a9a3072069cbeb123a0c0c1a584f927a9033e05b86b308b21a54067836f027e159c213837903220fe43b281f10852254431c40cf88b2034c0678567115905061a38ea712f21b1c0a088fe8813451c6a843dd83d21d9218fc4bd1af10c5e427855e860f091c5af42ff836608ba14bc6550aa24652140c17102e6018605e80610a89092e18f82fa8397072c49387e683970ef41e483cb1ed9068e7bb83b71ee5062e25f84b51acd05be50e86831489058e008875c81b3022c04480288017058c18e800b0166184c1d0917f01b21cbc9f0816f04f6062c0788e4b0c76440432790f4831703640b1831d00160e8430993e102de09ec14080b322fe1cbc725863b025905be06c817902c6002c06c831d0166184c8bf872f1c9618ec1ab811d129e319c5ec8a4506ce31fa096d02302aa3d9a06cc16300160c74059861322fe01da005c163063a1bfc005812d02b2062c0f3816f01ae0d0c4188acd0ffa08b43aa80af031a16fc03d88b301b209c426993a6831704b40bc8076825b002c0b1831d0dfe060409681e700920ce447d412d830204b439c872f0396068c0c541cb97ce08fc57841a3852e0c1a0bbc5bb01f104b60b1800b025a06043978177031728c411f8a0682ef002c0b1812d05861ce418e81fb03160d743bd81770e1e068c1a892c10496072c3518c25047e2caa125cc11047e2c620e5c1cb0496044411f8c2484974084204901a83972cec2608b2a8347058c108809b01d61a8c43e8b2a831730e411f8b3e82ef0b0c128882520fa483c08d87610c32006c7c9412d8dfe00543d980d5095101de0c58bf7047e2bf2005c07702f21ce403b81a30016310c63d8a450afa1cbc63f400b825a068c03b81770672058c0f3800b039609341258d3d1546140c3d691b884970cbc28d8a7f1516140c4c341cb993e2954281925f2371068e03b81770672058c0f38217063a1bfc00a88bf01aa12a43e88899034606fc0e588f91c7e31fa0e5c16300ee05dc45f833903ce005406a84a90396092c18e87d1031a08340ca83171132068c0df8e3f05fe29fa18bcd4105ff140c944400b8016361a0bbc07702f204b40bb8bd918fe291474f892c82ef04b40bb8d41182229fc1b38d2882ef04b428187630ef2213c0bb8a31154e3a7c6fc4177825a140c0bb812d127905de3b18779109e392c9aa412d8e5e01de0b1807703ce04b46258cd90a0605dc3958d0305fe0054647824d062e05bc1a1861f045a21543168cf6862f299c9588e0e85ff02e406b8a67256238120bbccff1896058c0f38317191e05dc681818127be05bc06b834319ee18b41164177849a058c0f3831d068a1d8c94484b70ef2065467b87ad041a05dc533412d80ee0f7439583172462122c0b1807707ba1cac18b84712462079c0c0816f01ae0d0c11681b10c5a0d0c17f834b0ac21eec09688cb109e46dc6a94471a46211c21eec3dd0e8911c66218883193d0f7603b831707ba0c8c238848b8da631c2238c077068a058c0f3818101ae0dbc1168125036215821eec16303ce0c746218c9f0a06220c16b8b072512056406b8831032a18a40bb820c862f058c29b801480ef258c03b8c8f19b20c5c3958d0318961be4281810f0612059c3be87830f56099c6778ce50a3e11c41ee431780ee258c647831719fd025e2778711012d0c5e18b8c4a8883240445b40778a7a17cc4b18bf7189633645338503021e189419986f927a21de442791af19ca147c1f9844b00ee110438f87b50172122c7538cf692c714f4194824112c5261e91d932692c7261c60845f38a7a258c66c8bf7066a17cc67249638a46490c120885b05fe2f6229ec53d12c61cac1208c3892c71cac681493d9872)) (q (ReplayFast.packedGroup 6 0x11ac3bd88030ccf13e48a38ce08c73131427c86810296199c12e86830c7211ac3bd82471006451c5d946838d020db4730468189b6283a31cc31d0166184c1d0917f25664db431c88d50cba1a2c2ca82108cdf0d1438086c7124a25e216cc32705b113f619384fc8ccf14bc3a384db89b6052c0bc866f062a02cc024872f06c21ccc33384f9107e46243c38803228e28fc4448c408ccf19bc26d814b0166079c18a82130bee1cbc27c830908d6240c33343618676152431983608cdf1cbc337467f804e2d8c2a58c648cdf1ccc337867f098a009c5b3854b18d119fe3378027107d19be3378667097a113c8e98d4c8cdf05e433384f7098a1e044a644d589aa28422a4c1e7062a4674171893289b71cbc06184db016e033c399866f098a291c2a48c688cdf13e4524802518d5136e399866708d61e0c426877b1006474c27b80c3228e136a333c73308d61dec40184f9228e13146b0465b81ca032a32aca61014a284a320d03d03ae411a301c10f0c0518c630984ae8a5b02cc309831d22fd123e25e8a40891714b4462874688cb1894245432b91e22fec1958c94887709245884007800e10ec06080bd0f6a1d5c247865b08c9024e38083450bf61d5404984f30bee183c466802b22cd18be18491788c530cf49b041fb862607ea138c2ef04e1146e020851a88834c7c220418b8986062a303d3471c2517ee057862e87bb033c5ec40c384ba030a056c0ad07b915ae27c93dc853f0a9414f453182b6238207fc15b01fd14467dc800084cb19bc132450ba3d2210227ec3251469139e2ff8d4689b731a427e8d4c89ab28fc2a58a48899f342467a925318a110de3bc877b086e4eba25cc233037e06ca21bd155109e10da240c247144511860678025188907c60f889c688a70d041604445a0ee121c890442383f240ca20bce6d10810ff61fe8dc886170c848af42db8bee00ac14d42d986462962166c7ef178d0a464d08baa826b04d464541f18df20b6a0c9d2730f9e16e41f640cd82ba1182024c701068a1d5418c80b300920b8c2b540498632079c05980d10c5e084c49a81930051009e0a5852f04ba030c01380cd03020c640f38339009202cc171893083db06fc47a40cd8296009c2978181019a1ccc16681ed096612f45dc41ed859a114c16681f103da0974061833905220d74421841727110a462599389082e0c3c4208291097a32b2166c1f10616111412e80c3019a0b2418981ed05b20944166835d17ca210c33284bd09f22efc188870a85b307b416c431f89ee0c4429842d989f2167416c84bd16e604a444484b91b4a1e1c32093ea8617033473881f104ba030c0f6830b08460c7c20b884122aa2224483430b819a39c412e80c30616108e21186bb059a03e43828480861707b427c859d05b2105c4209155097a222465242d9897a353a166c3130d0224a20f8c02703e207b401384f905b212f454341ed819a1ce40139226819b03340a541c788b20c2a0d2c0d101b2116407980d5114200a2090c0d5024103460f680d107f202ac04c419381aa139a066c1a504a24d1c98f852f0cce097406180cd032625e436387470aca18641898357130607ec11290810ee6022c0e340cda63e14bc333825d01861d14066873e834b009c12e80c3268e116498f852f130606941a281930a521d1c1ab82cd09b6133c07280eb09aa1b1471585fa899f0ddc1ab831308b21a541f3938f0b0a0e6412984ce89b70d5c72d86951c56136a0d2c4590e8a1cfc189833906ae0f640d2898f09b61a549398e2b0b86128a26dce7f06c6022c0d544d5a142164c21344cf8ace109a166c6330d861e4a066c25107b2142c1ab833906264214267867d01d2120436480cd0366486416644cf84a20f6428583390626136c842867d09021b2406680f902b613b48a0842924723b7a240c25106720c4c2b28619037e06f409d80cd082b159c00443d98aa2154c4674297a28218d20d2d26721020bbc4c28ef4827f09443b98059050904f63e085110902133a013c027029504e626a9330826f03ac362409f9e1a0e8a013c09f04ba030c29780d702f2009c09c8251110a0b1409e813f0a5a1a1c46281370c621aa42b383a30eca0f640d280f30d8a38820d2c459277d04fe1628251004e1d0c18d850b09b6181a09cc13904ba030c06b841506de027c395802702f20d0c32a85cd1e2a3bd417782e10516483c94c804301e61164388413984ba030c06b841506de009c04f83431dea0b8409c82ef0de61bb483e908082730974061834301ae10541b7809f004e04e43a98297156618a490793bf08b20fb40758e2f01b21b14170875f1bfd04e6432836f068639c45ef813f027218cc19f86a3133e0dec0d244158a5e05e43a1850b0c0e183412e80c3013e19fc18d80d70686139c35e86830e3e1bcc388825d0186009c0bc8459082a03ac362828b021214bc25984f1117a13e43d1471f84ba030c29781790e86142c1a186070c1a035c273831b004e136a35ec25d01860d0c29781790e861bfc0ac831b0a16181c30680d709ce0bec0f6809f1ce23adc0d9813910be1bcc35e8711a79a09249dd46bd81b20e5c20a46b799c2188c67a46b3808a423a351c6b71dd118a617782510c51027e04f847f263d1a561ab8e7f10fa49cc2d483e8813f05e404f468381ae0d0c85686bd045a463c8c685bd0365) (q (ReplayFast.packedGroup 6 0x1d5c132875c91ab002c3a3413d827a39fc2b048d386320bec2e48821015e22fa224c5fd08e505ce188888108e6376c420803522aa06240b8844902e509fe13f88ef0c92194489a48cf89ae22043af48cd847e13da28ac5fd0a29232e84381d51e9d053626a814d089d2316602823f0ac122fe16f8e54917b02cc213929527c122ee290817083db0cf436481ec804b00947254077804a01da005c0250015179601285e490eb009443a40ed804a03b245bc025196922b601292d4915700945d248a3804a3a7a450c02511c922260128b50910f00945184885804a30da22ac02508a9217e0128d8490ab009469f483f804a34a2264c025099120c60128be6905f0094621480d804a327a405c0251935200e0128cba8fff009465e47fb804a32fa3fcc0251a291fbe0128d328fcf009454947d1804a32ba3e0c02519dd1e560128c248f0300946b84773804a2f0a3b4c02515351d960128d7c8ec7009453a475f804a29fa3aec02514a91d5e0128a448ea700945514745804a340239cc02519b11cbe0128ccc8e57009448b471f804a2d9238dc02518b91c460128c708e17009462546e5804a31ea362c02518f91b0e0128c7e8d7b00945bb46a9804a2872351c02517611a560128b888d1700945dd4687804a2f22341c02511751a060128b328cff0094573466b804a2b52333c0251581194e0128a068c73009457845f9804a2cf22d8c025167d16760128b2a8ad7009458c4561804a2c322a6c0251675152e0128d5c8a8700946a54537804a329a297c02519c9145e0128b228a2b00946084513804a30b227cc025183513de0128c3489eb009454544f1804a319a26dc0251ab5135e0128aa489ab009468f44c5804a2a9a261c0251a8112f60128d888967009461c44a7804a2f32247c0251a4111c60128d0c88d700944b94461804a3472227c02518ad10de0128b988813148c19381291f9e483416a8f24871725a41cc83e486db079c963917e86bf004400785fb01b90c1e3638086860b1b0c6c8411799e60d7c67480251a020c140bd8a6b022e04a464983071a121d041b3933b0d762fe442984d70ef6471c6274307804a0c1c6804117804a34040bd811714d50d7e0128d0102f629ac6798125022f045c68483078e620c1a18fc09901b10c1e2608d04860b33cc2568cfa846704ac09141b3836608ca17ec5850b95097e381870501f1081682781d51e8507962c585da822b0b7437240a7927207e40fe8f948123141418286f7243e4edc3ff82f90f761ef42fc85fd0ef639dc08a825f06020244053876904821c6a030c06102e107060128a9b154e3864518416f804a3aec5e64167804a37e4553414d804a494c68a414b804a35749758c66828300940b740cf8bfe17f45d040b78bfe17f45c04031804a357a013c62502990096013816702f2050428a80310622059c01284b302961a9c06784f9016e311461f844f1331052e27c80b7029500c60b381790062059c27c80b7004a12f40e086a718c6113c311854d0ca630fa0e0c03109f202dc259814b910e3122018c02502ce052c05b8031190614b45b5824702f231420b3c0b7091e050427c859d016e27120a0c0b700620502067c56b0c920bf205bc0cf09f2494c235877b1006059c3fc8783109a37042fb810f029602dc012866702f20c5c18f853682cf00c420440cf89f202dc235877b0f7a12f40188d790a2a49646a78cf3086e05e454b40b7816e1ce405b84f90062237428a81791cc2033c46940b7816e0c1c0e080b7061213e430181670ef2213c25e8c8b236e33820e0c0b709f20e2c012852f040a13c205bc0250062052c29681c108d612f43bd80b70f7a259c1238b7c8383052c012852d09f212cc23584bd0ef6200c05b836d03ca1a9c0e04333848e2f02003c84f22aa1be419a8e0520964d5423a8189000d0c5e059919c840b1a9c0c041179b4a188c67440c38d6e369205bc03119e900961028025016e045c0618307a4b2257c3de40c38186144a08bc0c3022d05363118bf0818700940bc80c3004a02dc25e833309f2129c0a68ce0840b05e401241c18062451c6ac40c3804a05e40188025016e11ac3bd87bd09ea268a012c025018615820a6c1c108d5030e0a680250186123c23583170ef1053601280311369033e21b8762804b053401280cf0a2e13e423584371239053601281178062033c61084f90409009601280c306ce27142358779109e4d5a012c4f9004a00c425e8d50810f050c2504031804e11841af803109b613e4238814d098a021c18391470a96202c08b8b56810f021c1af8461006211c426284c301ae3a9c259867e898b00c41238b6889870db426a4471810e0d7c238834501ae0dbc0f3822d00f63ba406b82a7092309240ba447180620d7c1b6848e88c3021c1af814b0e5614b40188247098a2d9a1afc03109b60d7a043c031019e090401880b709b6021c0618a390e56313c27b8460810f00c426d80c308e100c634086830d0e13e425382d7251211ac3c1884d1b8207e4087877d0f564bb43358581030a1dec3de896706da200c25986390dae1c5c12491470c8619342fc84c31402035c1b781250eea00c424892170f1e1e54417880d24ee150c04385b08d0f11ac25e868109f2129c192877b1006451c60b468388d61dec340880309f218e412491470e562c9a340c4db097a) (ReplayFast.packedGroup 6 0x1a240d3815903fa3e1a0cbc09f00161b140878009037e0aa410a8897032e400a10ac009055206f418a81e7041a12a411482ae837f002c39c8897062a079c2ac41ad8af207542ba40e98a12002a027c10f23a623b4343400986ae002431481bf037a0cf404f817f035a085438f924d03ce0c5425480e901ca038427885491286083438d8059009e112c40388b8842b091433f41ad82fe002c0bc80090c5206b410a42258a16370210ac21523961de43c1884d22ee1fdc354868723d21ccc25342158bf2091444b41ad82fe002c0df81bd013e0cf492681e7062a12a407480e501c215244a1917f041a17dc02c804f021e201c45c84730a96112c42a41a98cc6096c0a3413d8d52369425340558bfe1b12004c05500960d5400440a7814e2b0c58e40a78bfe17f455c404b867a4ca2004c17f0016015404f804b0026029c004861b029a04f44558159a1f607740f09095008a3d9209ec14d0c3604f484c912511564254881819704c211cc44b414d8bf2199c20c856a80ab089400240098096004c2b38009014e05fc04f833d1132015411681bf029a464c0d484590aa6181c3998634829b0cf4116889907fe05fc005809f02b203c4021851b0116011c9848299027e05342e883bf21ce3eac80f909308fa09840fb837482b305fc00580f308b204fc43e85e10e664be209fc5f90cce3efc33f40558096004c2b380a702fe002c0bc861f013e03a4072822b057a04948c98055084e04741bc837b1fa610bc346834b0c02242c09f40558bee4c2492a834b00aa23ec2fc40a782fe002c0bc861f067a027c0f384a9031a22648bf820d126a1ff42fb8751085e172c05c82651e42056425e404b813e012c12b8119005213cc06886a1014e06344a140a782fe002c0d3813d0c36085405381ac842b186c455814e814f03ac05341ad912e494c345413d8d8a1c7c20c871a8097012c0bf800b02f2187c19e809f05720aec1158225024a493c17d88990e02016410a813f0d561994366813d01d621f408783ea827f1d5c6d286c2827b199414c83c7112e459438f409f8a020c4c161817f00160a0c084813d0aca186404f8225027e19941a8909907d64c1c43e409f827a15940de817905061e9c30c817f00160b0c1288313067a1ea43c981430e7e42ac0278009013d04f6141810902fe002c0bc8501027a0ad426888970d52036c1b284a70e660d84345413f837a09441428ddf027d04f6141817f001605e4161825106260cf473580fd0dc21c843a28f8124ae3f841b8828500fa08b42f8873f0dce06b42cb813c8e8b1c8400586bb0e7d1b8612882c302f20a0c0bf800b1e5a258492b42838626094414186e1058605fc00587c085070c4c1618251050e4004141817f001605e4280833d0aca18640de8f1d0d3a1a4c7868823074608943c9873e87d7036c2fc413d87d604f2268c4d10e891f061288dbc89a3094430c831309a21b8408488ec89a305fc005873f09a21f0412286808f8312dc122854c8ee73aac2ce474582fe1ce600582450bf11c2e22c845b086d1be67c781531e691a9e81f81531e911a5e230848f0d2e202a31fc1110e2114be306883c89231c2c3e092530e89122e24590e50792439a245c3c3077a43c21a3c77b085a1a2a1a1c5fd0c7d035e06b817900ed056649086c281af23bc06b81590686122c1a386bd06461b4c345434386861a9c2458773095a1a2a245c24702b10d0e0058179091618cc06b836f02b20d0c0f3896b201a12420acc6f902f2056439c852f0d2a17fc23981110f8114be024870b24a61f020acc1790df214bc06b81590bfa02942398695021e079c3858835068d1be60bc88f08c4f10b43c1884d06223aac4078cda82e70c4445381728c4b09040514325864a189a05dc62526ae369479080bb10a5001e291800682e7148c37c85030bfa0c444548172920f176c3dc85e0920b416c0a98f608c232bfc1208ad683a718440e949038bde10a20e9c37724b9074600081d103a63d5a0d1c1a307960f241d88f748347068c1e783b922310fee00583fb09ad21fe4fd8ac915ee0d9c58143cd8516094416743bb868221fa1d6c485090e41ea1d4c3a907760eb41e649019502336c4348d34914f148c98d4131a5820a2c2c7813090932be457f8eab022d101687490f3080a3eb2313c32713ed11962fe884911010f06665937b07d90ed61da8c150c4e34ba1dac6250c46302a1d4c3bb076a0f041d48f74876b3db41da9108804f009c2328bfa85eb0bd445348ff900e4d321fdc54b10aa1e2c442409983d202a404c83fb12b523ee0848472823f11a408f48f9831a2602478c00b0e8a09242fc434786de0d1c0f38ef491df05e43a148ed8bfe11ca3a1c00b0e85239611f823b0ccd23860bd81790e5e15861248560882f105c3fb48dd833e24da0b9c5fd02e5235e0058896819f033c5df46e58d0e065c37248479d464cea04fc3390626094404f82849053163414246018cce18042ff856b105217e2050c5050a461fdc6ed8473108202840858111000d19b62a88e7a829f417c810814f1ec9139e7a181551ff50a5e8e6829685230a4430084e685e724bc50b85ff15050a0e179805905050d8644b866d0d0d0996005831709ae17dc28282650d5e24343ab426583ce0c54059820d032a002c26b8311062e17dc3a98dc1108e1eac39f804906c2))))) (q (q (q (ReplayFast.packedGroup 6 0x42920d1c713042105ae16283a3051103061f681a3001102f62028fa708063ea2048c3e90752002200ac34f06aa0bea004c09100121cbc00a8cd30e62024400481df0012024439780150e5a334a00ac09100121cbc00a817b14b9005600a80bd0529005600480911992148c00a822501821c6466840c18012024439b872e817b05ac0488009002a1b5c0f140158122002405e81df00120244060801519890306004809111c2297419a8cc7264e0d9c4298bed0ef614b45bf845d1991005666380090122238452e83350f1621bc0528bed017200545bf40bd8012024439780bd0e6e334205ec8e10a0a0c44004809114ba24ec663933b22a6188c42980c1017a369432585ff0a8900260bf88e10ec60024112822b0f0e0a64906422b801613543bd884307a21fdc6e0809b086e17dc8ce88c4801311ac4708763001613540048c050126123c399829523a6113c18982c304a2118c3c38fd708e108a60a19364812302442b0872d0451024612088e10122289c60388f717fe2294030c2470f761ef48aa806084530ad41144091848e0ad4048822984922c4a048c5610e5a02443de82af243e08a2048c77b01222e740248c59238e3462048c2af0456012415d82d5064e024216ac2af108637042fb822b009225f42b08c5308b622f215dc77b239628ea115c22b14290186290832700c2227215ac24705760ad416a862517210b5615a830305aa3f3c11242d585aa0ad418183291bca47b216ac2b504820aec3128bfc85770c0c8be8247060623845c98a6f1f9e09041128bff0a5a37944498d0e856b15840bd83290da629c2157c17b0ac10a662908470852b118414a817f199d0a5614a8d1710d229da14ac17b08c1008e01190348507043c31f42819ffa19447ff42678e6e002a115c8a5048e234419387bb0f7a45545c98521050108a612489fc844b0894642880b02f6293c19386d3192d08960bf880a83c73214667857d14b9077e6678cc91d5633420dac2a700f61f3c0ef822503c61e5c153807b03623f1c2e285c3034606d41ab817b1016123c197872f0da61fe20dac125028a041424e850f0a4a1d8c247880b115a48343c487b1036a0a5434b824d089e0b24204872e83bf078c153807b040e403411481df09c2138c292852b1cba470c8e0822b0302002c2a8833906260b243aa82fb217a4cac9a8422b86ae0b2a114c2a700f60894082814502f205ec3a1422583c60a9c112852900f620543168105028908960f18529054e01ec18287ce841f0d149a241e3854e05240dfc17b01ad04fe18a9211232e161409f41a79fae14da0cbcd95244905a612883370a7903ee27a88871be21312069c5151109024e28280d30175012e03c8fd4809305a40bf85fb0e020d143aa84f303ce08b40498049063202640cb807b06de012c07d8d2d14f606fc66a40fb809605a40bf809301f6045c1248b2681f717ec38083450eaa13cc0498049063246f41a1836c809717ec38083450eaa13cc0498049063246f41b6809b034e1414232804902d205fc0f38701068a024c18c85fb0eaa13cc04c8197009646f41b6809b01f6069c0df8c870a420f4499a8778837f0c6444f41a782d205fc0498049022e069c1248b1c834f024c0b4817f022e0d142fd87010eaa13cc0248319237a0db404d850310f21dfc3f083f3012605a40bf8117068a079c2fd87010eaa13cc1168049063202640cb807f1d1646f41b6809b0c66112c207840d0bee0dac10781a10e62176c07783a907d210ea07dc16902fe17ec38083450eaa13cc0f3822d0126012418c8099032e01ec1b7804b237a0db404d80fb022e2a0c16c84b081f705a40bf85fb0e020d143aa84f303ce08b40498049063202640cb807b06de012c8de836d013614140d38a5f01f64eda0d3c0490632024c1a285fb0e021d5427991bd06da026c0d341698bf61c041a2875509e6079c116809300920c6404c819700f60dbc02591bd06da026c0d88169107e1ebc2a5416982d2135c3af81a78a0a11920b4c52102d220343d787fe82d30cb4094920d0f0e1e243bd87b107a20a5442a82d50a0605a20cbc4a911a5062e8cd826682b313043c04141865a0c040f187ac827f4a9c2864121a3aa475a04fc17f001101562aa8826809f08b448a8230801304840278197013e0024361810f08e617dc2fe83170985002602a885302f200243488475230613d202ac04f062a46240cb404f8242065c0048691009e199c2d883110a0a05e42ff870d0702194a027c179013e002402782c70dce0d2c15a86bb0242065c02a887d01ca03c4065876f028209143278225094d0156005934b226e1a242b8814f0df222ac0fe818b0e16464a027c179032e14141888121013e002c02787570e3e1b0c27880551151048600487230e421b1c35a8701032e027c19c835506ae06fc09f81e70bc64cf409082ae827f0d5c005813f04524d2c0d381591156464c22c86068453002c09f835710fa03c432d876f0dca173c10ac64921f906fe0058e5b0b161614908813f037e44049f280f10c9243ca0dfc1bf23a6015438f41bf8bfe1a1a0cbc00b0bf2002c04f86c50012043c0cb82150452225c9509125226e06fc4aa82c70bc908a60048339062a079c2b485e301c216ec8ce89350a92172a10ac059037a0aa434e81bf112e0c540f382ae837f07d49a59125226e) (ReplayFast.packedGroup 6 0x12409f449d836e4a1c1c8441f883e19c224cd0e500123d8224ac495221d019e2d68066875712647b583ab220d126600483811ee512560048f7a881f103c5c0449194ca04a4646448f848e286a245c4c1165112261d182f51ed23cfc8fe81511e8911f62908dc10f0a483223acb9f048e3352238c84708b911be67384c119c10f361e682d0880b02946a342af847a23d205ec405055e02f2235cb85095a2e1a05bc0b7022d0f160e58f9d0789061e35d818688cb152c1b384bc88c30c6432f445f9b36487a184ceab0f290aee427816681af035c005828306220aec0a5840302223a3c72884730ef21d4c2fb85fd0bfe213c16f875f0d5202cc7cb80fa857704a415d81110fa10aee09480d700160a0c15d882f23a614dc40182fb05be1fea15dc4730bfe1af42fb85fd101a02cc73b877922aa3e5c0d3c1a710610a0e26b81290ffd052e005814b08be078e1ab81e28297002c14182bb02961b14417842d0ef2035c8aa87571c1e0b7c43a414b8506002c15d92530ffe0c2474787790f060b7c427884d097a46dc0a542bb8f021f44388850508e6093415d85f70bfa17fc0ca87ef27c21a2a22fc49108be1e043e8871106461daa22fc45f10c620ba22fc45f11e61ffa0d6c8df0359116e16e92d688ab041472e41a38346109a222c4450912121483544519fe2121c7e5444f9fe60efc7f6444d9f5e0efc7db4447808624fa086c721021910de8cc8392852701942198437071d019e0338293106510ee0788000886f1fa41d3442f80c2349a207c40f0f7a1dec7498ba0881f487c0df8a16881b103410e821920ad10367e4821b1f9910261818860880f15342d8857d0c71100e3f3840302fe298a201c24914050fd60c1852e87df08ec45084a701761aa21f6c765098a0fd425943eb80861d020bbc65d02ed0fa6174922d02290f8e7d984871f21077e28883a303bd0f3e18c8212879713cc3b643c9a1a2073c85143c7912225121e2c99306ea0bd486681cf21390e9e1d3845486e70e9c1b943c3874e13221c9c3a707250e461d38390871b0e9c1c6438f874e0e3a004c3c500110efe1e18008877b113400443b9888e00221dbc4c700110ec61e58008875b12d400443ab877200221d4c3b700110e8e1d8800887030eac004437b879e00221bac3c900110aee184928282f70eb40bd40578576015a1b8c31911f908968ea822482d30b0c0b443078a520c1a074c0e921090dbe078865a83cb16e40f2432b97d60caa1b2c0e907c50d862c492c4860b14a4182435f81d24e9a196c33d1249005e12f8016863b33e41238bc4862f2ee41238cec85f7211c8e542f5877a002216fc73105731ccc11542b78492091c1208aae84d312fc004418b865a04a40c584cb04d1062e0c586db10d50a7e002818705720b7c4a942718b1623a210ac215046713043f342158e661d4a0c6c50704225004214417ba0da122489141578a2e188c2d84097892a126414d408d8002076c7b04043801614ec021407580ea088a00dc0130036023202bd0fd0c9243c2022c18d1319010e005872d00ae010c30986310a5a0e849f085930c76481c96282148087055c005853500ae03ac0bf826701d20c7437f8043008a025c167817b0cea084c4a481e903d614c406c82fa82f7099c005817f00ae010c0228097059e14d40bd80e9063a1bfc304860f0e1e14c44c88e5d046648ac143825511660bec4bf9366846703ac10682fb0112088a022c05701d6002c0bf8267063a022c0228047042222fc23782fa812f015c0218959001614d407280eb02fe099c07486ff012e0bbc17481e903d60bd4111814301b2119c039807106fe178425182b70d921ab416888b304e24ea204bc2e3063a084c10689350e1e48ac42e829f04160a8c25084a300e60a62021c00b0a6a03ac17180e9063a1bfc021811b2746008404b415780161cb40bd817f04ce0c5c0ab8233022209245964317801605fc26084b719da0924594415780ae002c0bd817f0106099c0ab823399f229a4683823319cd055e1af831702ae487a1afc24914110d0e6718cfd2676299216cc4e702a2054c79e414f920e072a098c34302a205547a3405781d2015c0e5880104ce04c42db85da8263015c1f3800900161cec133863102f61cb426384bf05b104b6396800a8233008400d80dc80af015c09680f280af015c08c812d81d20c741b04057801603a40bd8131063a0d7c02b8385258219cc307821080af002c074817b0e5a184c29680b325f61b2c31d8057029e190c0964119863a002c0bd91b5065e04c4396820d03ce07a431d80dd00ae006c48281190c9204b2197c0af06c904c6133800b065e1cec09882d086cb20b40b14131874203a418e871500161cec167825102610cbe074831d065e0d860598672869705fc00543439ffa054c7a0432f8e1e007410841cb83960fbc00440df839e037a0fec1fd19f10c5e0958d3b19f218946c043018c06092424d42fb8012178424542d99aee33c4480862515290b562288008842b0aec10a88128577194432390f484e30b8c18e86ff0e1e084408a82710b2a211433e8016856b2cb41248cf0855f101c6f040c585d2079c062429989ca11a44ae8028852b2e2c39d8bce8457035c0c04225a15a4bdc11641fd896e12b467841e3823a18742f282832049077e0ef8f9903f23ed20efc1f703fa)) (q (ReplayFast.packedGroup 6 0x6849f040ed81ae053407684590ca2151a0a6c00506ae41720a5c0a101660b8c03b8319000a083402c819f1046009419d85c904de082c06b873320ba03b4328808908b222e2056c0050c8e4172012c13d0c76009413c82c901ae418203bc13d01420c6400281bf00220064010815d03d2011402c8077104607140a280ad0c76009414180d70a36415c0eb9078815b01dc00c802101420c64008804500b205740f48823027a0714056800500160cec10580e50e6639fc2a687730bf101de09e8076827f039473f40ad8142002c04cc0ad013104f60508049001608ac357873e8143002c09f8159027e3aac2a1822b0142027c09e8dc1108245542708245029614849068638829704fc0df8232827f0284115809f027e04f40df800b10be1d4c26d847d100504fe050822b013e1ccc0a581bf027e1aa20a5c0d7027a002c10488ad02e21e1c3c6884310b237042a5933b097904fe0df800b09ae1d7427a8417098904f600580a1069206fc09e84d7022e235c2a5809f061a14843ff920d0f0e1dec7478780827b17fc0df86a9239e02841a48695013e1af438c868a8143028409e84f70016043e18488848143028416f87428143043c0df800b027a221c442873309660c3c2ff80a0827b08ec087c8890d4606fc354800b112e3f5c1a3878680630f7417d84f8802b4d5c2714005800a16e411580150062027c0e48dcd021e230c2dc8dcd27c601ba087c6e70c3100c600a822b000a16e40df86fd25ea2b4493987cf0672003c03d80311f3e052c09f82c90dce1ccc25188b70d4e043c32181f90279052e00585850b9a185a09fc0050b721f3c03d86fd002a230c037c6f305b100c600285b90f9e003c56892f5002a08ac00583150d5e49344a1921101660bf200ac22b000a002c39f816725ea04fc00285b902ce1bf4115800b0e7e0cec94f85e103ca0d5c0fd93e511561164327808c800b06fc0c08357029600c40728569000a0534075801504221ccc376898b06e201bc0bc80d7081900560a5803101ca15a418a8005029a020c2ef801505de1ccc3768283050e042406b8774802b052c01880eb0d4a177c02c80e50ad200140a682e3037e1ccc37380150506094c4b78e5d10a61e1c01284a309e100160a6803101d6052c1158315066e0b1c373800523de177c106414d829600c4075898101e2002c2f092250bb60f842ad85b5029a09e44bc83bb09a6137c46a835506ae109428688c6829b052c01880eb1302176c2da80e5244a002c0a68231037e22dc0a4840d0a2612dc27b414d8e7e1e4c46a414b82de00c40ab90e1037e002c2f08089029a05248e191c111aa1cfc19d85291cb6161c0a583130515053601881570bc20f84281816f21c205340bec0eb0801053600588ab01ae415482481cf029905be0ab816791aa027c005873f0882065c4bc406f837e01bc8e082890295055e472822b0062438400586f30e66059c0b7909502ae16149848617048a17b49ae888882cf00c487081670bee193c28581cf01e243020b3c8e50016055c12281cf1112431419c858502cd055e0df800b0bf2194c2d88157116105be327843a82cf19b498488af05fd043e379905e806308ac0058205069e00c404f80d7021e059c39984bc82cf08141a78031013e035c0878167037e1ccc3fd83570dda0d540a086c30d5e129c2ff84730212102c14382d9130a08b20a0c3110dee09340a091ca82cf06fc39984c4821f027c0df800b021e1d740b386a9062a178c2b4826501c20db20b3c1bf0016135c20b84f4821f1c5c00583351c7e412c09187870f1a210c42c854b0fee05ba018c20500621ccc16386e7057a049413181670aca05f41a7810f08e617dc14f912482fb06fc3ab86c302fa0f72131c1bf0016145426b4031840a1ccc0df828306ae00c41f7852a82cf107428d40318506035c01884bf032a10741314031850606fc4b787870062221c82584b280630a0c4b7878710a606fc45181671fae412c01844bf8a0a06fc06b84bf0a5a148c0be850107b914b63fd88c10d85146e0df86530d06146c335452b910e12cc41888891c1e1e143fb451b812616c2141c1bf0016135c1418515897a05f44424205869e0812203c5f70bda00ac8b4427980161cfa102c357040a07ee0df800b0bf2194c2a691d30cfe0c4c0fd840701ae145413c85870b0a3f0430088fa8a2b153431c81bf244a2d3c794868102921a62102c357037e002c20e834f0e7e162c72d8b4f0a52143445b8149040914360df81fb057a1a4c8fd450b801617e42fe85ff0ad64f8433345098de61072069c00b01a5140e0058f048a031d243848331106113ce1b1922b1cfd098e0df86530c7216c4131867e89e306fc45b83ed20961d74788876889cf3d440ea9088834f06fc0d3875c89c73f5c01844e189c21a8a1a4c349045513860df86a91b721af2252c4a512ca030226ac58f1321134696082110b1e172a265c4690c091326000837505ea4272261c3b105ea3d2c0e78f54892b130c24a43f5a1420fd2263c3b107460bd47b444c387620bd47b7437b89863be41bd8db089870ec41ba8db482e70cd40b942638a461c22073c4290272109c9b283f701ce18120a0c1410ef105e6335883107ba12cc0bc8263110d12fe3ae88c10ead12d66e88016812303cc048835304fd12c6367864089531534260859c827f) (q (ReplayFast.packedGroup 6 0x19e033828d037e00242a8838302c601e48d192950ab642a4069810304d20edc13f82b504ce185c0f38121065d019e0048103018216240df806707060144349810304d20eb409883bd1a91019e00481030182162407081bf1f360e0c0338163001216241c181bf095607a42518269076e0494933840300e235340918d7680e31bcc4ab862880cf16cc09a81030bc2019c16f842907ee18d2033c2df2279010694a8008803704d497340098036019c00485b700820a3403840418082006a004c0670012040c0fd80e51fe20e047f640678036002408182f50762019c0fd90b11e71019e1d182f50036002407286a51fd5006e00481030396006c17a837501ca3fba00dc10303960024072844e8013002405c81030036072c079807105ea0ec424483ad0206072c2f086d703624a647a281c123f21bac37881c51ee2125432b806680e3040c0e585e101e601c494c86f3120901c608181cb03f647f40984063a05a0544835401b8082006c038810303c6098c03981511f3a000403b83bf00c61e8483740778012040c885868f01d61e640b0844c80c7040c03881e300e63e74000800903620f1410c8063077e44b42d680eb036e11343cc91db222d01c6038801b80360662038c37505ea00240d881030082078c03b80730f42445407583c51f3a16b47d884c903ee00dc7d083b90f3501062f081030d4a043a004c1030082002405182f506ea0e8c86690c900e6178406983db2026054485f807120a1028e081800921960efc1c090d3219e01cc2f080d301460f6c80a40a382060544860905300e306fc00d843d0601002603890cb00123d5a038c2f507623d52020c103045e08cc1ba82f5020601c437d8269092e09342dc85e10dfa1e742ee821f00364aa404f82df0082154c47c8427042e06fc0b5820f080640147c481f7014509360f180770b8a40348734233820608cc134824d2392078a131d027077e40c2051cb851782028c5d0424d8df601c408185b90dfa1e742ee821f00364aa404f804111f214445c28249157908ce081822f8396178437981c08457045c2168af8842b1924889420f85aa155a104c2dd07d108160df869300dd043e379810e80b73e6c1be80b506fe154402d80c083f7131c1d541e985be1782090c2dd024104360b384e526ca17bc086849e83c707a41ba81e283d307a41d182f5221107a688583812231078e1d483bf220d074e27381db039e3d6a0e2c4c31009070e09a815d22f5070624c82f507623d720d3c1672701043e0d383a3021d069e872838121d90686122823f1689067e15b8ab504762b22002c4cb0009039e0738004832f1814002418d831a00120c0d1ad000905fe539800482f30a54002417183a600120b7c813000905b6925800482d346cc00241678a4a00120acc5270009055e39a8004829b115c002414b8e7a00120a0c539000904f629a8004826b141c002410f85ea438a081c53b000903ee223859a81e30b4402b40ef841e0012076c0050a4e25e46c683ba81b703ac00285bf0a0e10ac48180f881af00140a184ca81a705fc00240bd800a141c2d982968177198400240ad826a33d2050d021017a155a048c6170b0a163437a4077a0520544833403180e63f52012c22f009608b200ac03f12d9002e8d08372800b00541158005014206fc005802509ae1d5c132915b119d00961158015013e0ce401280050142002c01886c5097a1ffc71f824d03624c62018c22b002a027c19c8025000a02848f386c302821fea00ac025000a06fc0058015110e12cc0188884802b00540df800b09ae00942324015804a06fc4518015000a06fc3ab802523960aec3bc4015804a001405081f500ee00948e5877922aa213c00a40778e5602ec361402580160ae43a380050572002c0f1400584560094048813d0142001400580770586094419b915f0ec21cfc35886b9096a38dc66582e301de030203bc357012203ea012c091027a0284092826306ae25bc4298787015a03ec012807701420c6400582510286118485588dc815b06fc0e0904b07d902460488125067606fc0508215004a04f4002800b015a4d34069835701ae39fc33585f90ad60cc44b785fd0f0e376c25d816c81af06fc0a485290e02009403b80a10632002c0758e5d08aa0b8c0818dd307f9034e0df8091015a04f49a6821501e20d5c012813d000a39fc335856b0f16145a056c091024a0cec0df80a1042a009409e8319000a0b0c12880ad12f21a4c06b827f01de03c417180ed1ba6068419083bb0f4e143c41283fb0cca118c06d878702e20cc406993e681af094401280a10632002c2fb84070056185402e8828815b1c94390872881230cec09e8005015a03bc07080eb01ae0b0c8af87610e42332c04840d781ae151c328814c815b0d5c05082e30676009400580ed0342067c087805d0b96094406b80ad20c1043e05080ed03420cec18c821303d60c2c00280d720ba193482f40ed804a028418c800b042222fc4148936804b08ac012813d001612a411f810f119900960128125059203b416f80fb827a02840df828312de214c3c380fb1232069a076c2c9027a02840df873304c625bc28d885301f60d7411f84b2804b02840a582ef05d207ac07682c91ba21ccc43d802481db02840a581eb05d204f400580ed02d21d84161915f0e7e070c35f83210c16) (ReplayFast.packedGroup 6 0x3a40219158825f04d40108097008e03441bb80d9011205ec19f80d7037e052485a80d300e6099c04e817681af059c23480d726fe02ec2a0918681d301648da87550b51037e2dd80f9239a0fdc7d140cb85a213ca05ec3110606045a04bc0090042040c1f2807382060d8403f807301ca08c437e85b9067a06ca03fc585244501ce19f80bc804f2d3c25140218012009c1bb807f01d2008406580f907ee01cc0a6813506ee097c1bc8097215a332c06880dc812f04d421485f7026601cc07986cf25ee059c04b89130962046c0a881531e75032e00485c5004e01cc03f80e9004205340be4027801201fc0748021004e16f42e083970b8a0d8c0b484df029a072c2a884010bee0fdc1ff83570122050c0a582670dde19b409780e5023a032c256888d01bd04be45f81f504ba0b1418c92e9041a04bc0f381bf06de0034256816b11b641a20a5c3570e82184c25684c10639050e0a681cb06ae264c1ff81430296099c168825d06de061c122816a82970924679414382d2137c1fb8551029a072c1ab80910802020c2fb87070cda22fc3a086ef0286082416582c1049204943018774828722fc47d92e881230b7c1dd82ce804f002403f8169080203a4010852f0c1618ac013809102d20fe4272814d039625a41b183570e82050c167409182d20fe4272814d215a49cc66581cb0122058c0a1c08b060d02464bc809f0e81009e0b483f70802053409a82df12d20e2c14b802724e621b435d8090804f05a426f814b029a072c16f86d709ca0d8c4cd808b024a05344c9847f02d2072c1fc83ff0286064407291c104620cac0b883a70fd61fcc01383c2830f194410a4027878e092423d8477004e40aa0b8c231010608dc1248521004e1ddc6d283de81d316dc1e9816908020fdc475929e80ff0024010807f01d6053409a81cb0bb20ddc20980ab01ba42b40be407f81a600241e985b70d4a02cc010814d026a03a407c91410bda17a42ed817100fe332c21c88d882e31a9428440e987a61a940a685d70b0e16140bf883b01d2201409fc64f03a504de014830712b21d041ec811c81d30fe4856807f24e621b40588029060e256412b874101d2047206ec1671f8e0e6412f84cc804304fc2d480b3027e16a40048377029a02b41cb839b004102b609a80f90c164fba010c13f001205c409b837900e601b48dd8fd524ea16a400e91b500b202b4010846d027a070a056c14d074206fc06980f301ba21cc3d980ad02ef09240e08ce30a422992056c4ad08060924056413f801205c409b814d027e15441cb862102ee17dc3b3813302d213941fc81cb217a036491581bf04a6041c26c82a3029105de0a68176827f00240a6813f02e203e42c8817782ee100209fc135027d05c60a681350b6e0f4c2c580f9027f0fdc8a08767030104de004814d026e02cc09f817112f60f5425785a300ad04de2d48137039504fe004814d0166068c0b8860b0b46171409f823080e701cc41b417d83a21b3c32888ca82f7056c20a417781d6072a08fd3a10f76213c2918fcf10b6427c1da84751bca327205fc3e703f502be08f8196815316340bb40a18aaa3fe204ac8710da501de2c2858902f9012e6738a610afa3222018cceb171e029466f4011869647cc1af82d0801f099c018804b001e06fc179400f80624b2405f804b0dce01dc16f85d70b6606fc37686f3028204f403c800f07c2022c85e80eb002202542728101046618ea04ad37f01f2096c0cc4013a74602ea008c10305120282007c6f3037e040c9f291251f3e09c40088013001e1acc10282d9028a088406e833d030d01e650589ff083227d2025c2df01a600c430f804b00f2077c148407983be07a46b2840517a1012e30f80b7022e0c4411c85050c9500c616f863b0de6079c0df85b304ce01dc0bd822f05fa175c12f81030dce050409e803101e6084408a804b1f2e01e404a82210e3a244c14f814500dd00c60f385b3015e02a4070803123f6047420d806f00fa3bd40a191ba80630384057813d0dda1b9c0f380770bae16cc1eb8679045a0b9c9c1920f27461284018417b84ce0bf403b82df011603ac2d982110362177c0bd86368097040c0798211079e012c8da83e684c703ac072831e849b03ac045823387960362117c10307ce244405784d0843f4074328901e841f10c421f8fe883d70a6c1c241e9864e0be20f1cf5d02aa406a018d1bb00624a4c16c41df8a4619620e2c4ad0805070608b8a6519da1c6464641b787861fc41b9400b8b06002c34241b184223e5c8fd417b83d60f3a006c17b0922003436982f91ad505ee178812b0fbe1b4c201416ba01e46843424163826a16f414b4121825602d2033c28705120c648704041837e295a00dd2912255002600d80410012011c999807700b5010600d8009008e058c0908103003603ac033839f008208440ef83ad076e2f120b1c0090036011c999412185be46341c1410fa16a0cf402740b586060baa051c2d111ea0b3a04ec10302f61944222407780120d8400d407197ea092456940678012006c0238103016a03ac1c193330aa204e415f874d032d016e081827e80370024081806701e6006c02680d300b6104c94a888b070642dc2a880c106f6475c8e4839d252601f404e849305b201c416f82d1055e0b3a038c10300ce0024079804d216e0e0c3e9918d04fd)))) (q (q (ReplayFast.packedGroup 6 0x7600a8103004e06d47ab806b0b5e02fc004828f0556007406d84368077040c7b0402f83ba44aa016c009020605740ad80d91b61009e01d81530106005408180c10de6009c02f8547059d009e01d81030106030437980bf002a4b9408181b501060a3c15182ab003a009c798802d005e47e49828e33007a46d200ec2ab0546040c0da8589100a46d4029801d0b52018c2748105007a082c03a80f280c732640108384804f040c01387c321b5017e1478083020604c48fc80011e62076c3e1802720ee0aa4829402780be009c004403d84022b6201dc083020602fc081815320b6040c96181552039009e8fa9044802b040c00a8f73017e054c0aa906b258640b200ac10321da040c00a911900120f9401381d703ba00f2013c103002a446401d911f0ae6009c89086dd0b3e00241f28e231032205c8ed863d01ca03ac7f88fb30d1e3e1401ed0cf000206d43e580628077040c00a9119004e448436e859f00120f9401d91b5000207742bb8e231032476c1ca80e88077037c12e8103002a446401391210dba167c004920704fa000481681dd0aee00ec71191e10335009e0818015223200f488f86470c9a4474013911a807b040c8768103002a446436f85730012022434f90cf03fe075c71188170c7a1a3c0728ff0802b040c00483e1220e037c01e90cf002a03b406680010f9a162c2ef827b1056097488f80a9091a4482054c6570db64fea01ec10300120f8488380ef205a11e401e80df01160224770931125521bf42dc869b201a027c5f08001088a446c0fc80a881df002406f86f302060f8488380891dc63b8496991f9000206142c180ed24664c4495486fd0b724474890809f17c2169416892d12236097488f85e708ee195c36d867681db037c00483e10206433c0e7801481bf040c8764015820600241f291070de603b4816801508ee4bfc88f40158206037c0008009002a441a076c10301be0004004910708f2005600a81f701d303ac7d940df820600241f286f3220e177c8fc827b205a447c23c8b2d02a21b6c83587b7224103360818009039e000487685df23f209ec816911f007a11e4056c57f06e5016e665810300b6037c066800906f204d473a810301e64bec0e384290272129406c84eb07ee02b428e82a1042209d407f40df80b6332c081927d1cea10840798877094a4f8c046855d0042027606981bf10fe027404a8b2880b7040c02d835309aa03ca066c0eb0181032e16d80fa816b00049038fba815b1f2c8da85a904d64b0408388e28153160c00581b704ba4ada042c5af0b56436a036c39104324b8202bc5210169011e590824919c500a66488cf114d2223c08b40278bd202a200cc021014215540138019029e01b40604019804e0084050870311360b4416782a704aa0aa402b8019037a05ec0148741011a0cb413b8183215a0302014c1bd0e06158c2ae867d06ca0fd418d825b215a033436080288033015c01080a111361c0c2b1855d251e072402380190e8207cc1b2831b010a174a02bc0210e06015c94780470e8219f41d04057901202143d9404782b20bb2013c027004215540a78379014239fc16782d10e06158c2ae8135008e4a3c07687410c260d92023c2d10632030416781e70fc60cf406684ed01ba0892013c0210aaa053c05085a902f9008600480470042053405f83790182162402b88eb0e0a0fdc05680270de6032a013c13502ce009c48988e700f6034401440cb815a011c0108009029a02fc060858900ae175404885a911d61c140df80d301960b6413386ed0292373403d82b10f4a0a240f7817b0495032e06086e727621bb408e9293274a457c0c940ad808e0084004814d017e03042c480570baa02442d48508812302cc0564057812200240238021029a02fc069805707d616a202bc04701a60084004814d018202fc1bc8589254e032c0d68057012204d49cc8805027e10443a0870f027a0c6c3f683cc8123011c0108009029a030405f858901a6056416f89770bb6015c2ad809081b73df42428f7281970b448fd841c811b05649ad407782363f0202bc047029a015c0238021029a25da02bc0770196023402b40cb8c922422046c1e50c92023203bcf6703c2076c0ea90fd212e07948634047808e01dc0698249047e2fcc256807080ef040c01080cb06c2002403b8b4f01d64b640c040cb8012034c075802102060f941bb892b02ce011c0728089014616a4065826701b602ec0e686e906c5036e27284690272157c13140cb8042040c1f2892b06ee03ac0728089014616a402380db09ca11a49d1813904c60b842f680f90196128c06f8207215e1e4407840df86c6171c42883cc8197170c1d293510195036e0b381970176073496783628147059c02180ad0532156c21a80bb0ada1d0204bc6d10145011e03981030012011c02b80e5004201cc04b80d30012011c118837701ae38ac07581bf02064c440da84a301de0b3c13380df05ba0ba406d87130bee0034074906f0c8e41ca074c6490ca241e206dc267041a036a06fc267046238ac8de80db8cda09fa06bc231067a12e2023c103012e0ddc09a833f025e037c04b80d101b20cf407481350042011c1bb8103011205ec19f80d700e6036c1ff899301ca0dbc0ee81cf07923f9486f8485052504be04b80d101b2022406980730f7e04bc16783630b52) (q (ReplayFast.packedGroup 6 0x6fc07280eb1fd23ea43a58219011e00d43cf815f0fb603d429f83928023009c006803a800b001403d80110b72003c0068027002a002408192a90f9e1f240df801327623d841f090e521f2407424284791651004e013810325b204ec7b0824d00110016008800f004e0034016800902062414044808b0bea1bf495481bf0002027c011808300262d3c0028077002d008e081890501ca05d2009c009001a040c48283e1001e020c0098b4f0dce161403f8055025a029c03c812b20e1004e0398abf069607e40fb8ddb166d004600980110012040c06080891256003c0df80d301d6020c7c9802300e6065c00284e50465008e081800907ca16a4000800f0a320f8c0fb89f502422ad2009c10300120f9406080110b520004007800d002a1f240758013020643e47d4848503ee2afa009c009020603043e4808907ca004400692c301d603942d4800f002a4b6405d846901b2098c3b68791215e126c0114011801a0044009800f002f040c08e849b2039004e0048103018202244958319008a094c6ff8285129602cc062820c8023010c004810301820f940078027001a00b409391b523d606fc00884a3088a281459b8b3512de0b7c429933b16710046081800907ca24ac2cb81bf0182009c016808905a616fc2ae800d236a0ab496193830022034c7ec827f0166040c00483e51256165c0df82ad0182009c016808905a615748da831900b2080c02e88ff100e089c05181488023010c9a9400f804e003401680090206003c00883e501821dbc8da808900b2004c793855d00424b02009c10312e10046007800d0022004c02c8027005a040c05f8905121246d403d85b91e4d004e013800d0022003c021802d0012040c044808b0bea177c07280eb0632005c01e891f009e0364410801300ce1bb480340138022162c5a780d3020603f4009844500e1013e0218098807b16cc4874017863208c4024913d22fd00460078027001a00540048103000200ec04481bf01ca03ac45f821113022d3c00881e7041a0b7422d83b3237a3ba49538259213206a2008c103255206e40e78368801f034c0068027002a040c00887171ec2003c072820e801f00240818f6121ea022c8c6918f035600843b7800f24150046013800d020609240088125048a08fc5c78b4502b204b416f8345171a2e2c8e985cf16b21dd487881090fc90046124800d002209145c78b8705be12dc5c540118012040c482808b032e001427280d901d60f2c0d0400d802a040c008803d009e00340008017037e034c02b93c5036a1114251806319fa02546b640638a3e018c181885b091e10fc22f4063848a2e1a02bc1030022030407280d3037e005c027803d00120f940318083024a06d4118861f00ae147c6d2865913f5015e50680571605020e22284a300e72afc1238afa80c7040c31d805b10fe247c1238aae802f040c0068011018214cc0818011018203ac02780170dde034c1594017801a018c081800900220f94495858f02da010c027803d004e00b400b813d09de0b6c2f5406385ca0bda00bc8bf020600241f2858f0182022449584e501a603944ae829901b2096c082810113224ba404880210596090c04e400d809e00f4004810300220304044892b07ca009c0168059236a1f2c90385970b5209ac0b68043037e03ac00b85f700ba080c1a68741058a018c26e84e508aa098c464844504b6003414092c120ea11ec0108b2880c7009c016813d03d5005e8da826b0b52165c13981030e26045433482130c76005c11185c70232016a027c03d0012040c00880c1011224ac1f28027005a1c0416f815705a20b3c128808d068203ac02787cb240e09cc2cb85a90416017438992330446114c4ac810500c6184425b848a809f040c00880c1004e00b400483e512560b7c0ab82d1059e094401e808d068203ac0ac87010112013c18c821127e6011491980cb020a114a027c10300020044060800907ca0b7c0ab82cf037e00f404680eb028204b405e92550a22013c4c8810308524b6423580730806130450f4073864e368445a404f86d600241bb8593081e0fcc02780b705e621a4067404f8206449c89883af03ba1b7c5a0403d8012040c00880c107ca0054374931101a60b3c14782ab007a1c8407280150012040c1b4891f0b5e01ac0dd879f0fb60e4c2438451087e41ca01ec0090dd20b3c15281bf051e4c440818741008616a44c980e5009e4afc1b4891f00d627dc56d8ad71d9e01d2008c00901061bcc0458103002200042c581ab169e489402180d3059e02343a04011802201cc00a806b001200f414781cf00e901ce37984b7095a073c59640118022020c3798027005a00540818097015201cc00040a98de6040c2c592250151025e00486f30142022c081905302a2405406980e525a609b41678369244a482c39380970cde3652039c10300120f84865808b002a01cc2d980a981ca0da2039c03f020600248f9929f21b2435423b81f900160974130924f2029004600480830de602840448027005a040c98886fd036a0a742fa85b92552128c2228001253e027c039801105a21d044048701011a0cb496980a902a241c40fc82cc8153040c81984230599020e0818027002a017c7a3848700d204c48fc80bf0b12002437992a71eae201403a828f007901d62d7843680bf007401ec6f325c9) (ReplayFast.packedGroup 6 0x10c059811719c20bec0498c471f2e2fca007c00d0012002c0698cf5037e100c1bb81350206003c67686b719c23694790935506ce049409480b910a62fcc64588430fee045c37f8267002a10a4073810d06be03dc078401582ce00240758413083e06f4040400f837e100c00680d319ea04ac061400d860600240058377037e0034007812d002a100c9d087bb22aa005c00c8d4f064e090445d8c29024a219418281a701f10066004800b037e0034081800f025a005418184032742005c3de877b0f760c9c1bc82df026a034c37b91cb048e0f440c4809b00c24bec09c8bad18c60c1c1274017837e100c4d68d6b00c2352200ac00f025a0b7c0df800d0da60b5c1918327048e00549f081950c5e005c44a80491485005e005800906ee0b7c2cc80130982010200ac1bf143e3aac51040138012002c1bc8135020602cc0c692fb0451003e0df800f08061b4c19482491419003e004800b06ee06fc006800f00220c9c369830327421ef40f88d5100c235e4021833280230c0c9d087bb109e455419386d302ce148c12086591f9e15bc702933b0c3e119c05c8c1701ae3292007c0d3037e040c04a8241062e308c05981a2801b0c0c6d081c4801704d408191410012100407587b900160d940e580bf0162038404d817f07f220ec06981bf001a0e6432289410032176c424813724e6003c1678109271e116c1928408801f034c2ed82cf1f81003608184af0012100407581cb15b2002c3dc80bf01a64dac856929300fa01bc00c91f3047a4d44012819e8017040c004840101d6072c05f80b1095e0ffc069811d035e002c006936b00fa01bc16882d8801b00241cc89590acd002e08e8103017e034c1659273083a4fa40f1849b0af6407479e8033202100162ae802101f5000e1ef84728003040c01380031ec2003c0818003017e009c0008f37009a04c40058015000a3d1c24380d3008d002e9d181968003040c001800d004e00ec005800123f2003c098400b804e000c08180bf0076002c7bd8015000a034c004803703ee16040078f47026201a4243838f0faa476c0ce825d008e0144057400f8006017c006400b8206000c05f8027001e002c000400f80a61f1401d400b8206000c04d80f3032a002c10b8103004e000c006800907823d5c10d90991ef1002e081800301e6001401380150012002c1e08f57100a003a005c103000603cc06a800a801f16bc035849c801700140818003004e003406981bf0dc6036c02384a3017611a40a2801d1ec1000e00a8027000a003406981bf005a0024081808901160f8407280030d364aa42dc8001042e004400980370016443c7fb858300ca023c064877124d246ac3eb8373095a0e3a005c037030a0024081800f1fda07dc23b800b04ba3fa437982d0801f00240818065011e03243b8926923561d3c3eb800f01ea0e3c23f8487028e4192009c103000a003400480e5000616e4008808b004e00b4044869b000203ac1f080151f5e3e0c01f80651f76003c3e3921b07220e3c2d583e30f923ef2008c6ed23e5000e07580e5001200341f08015000a040c0088faf1f063e9403285af04320e443ea87d70fba46ac934930d01921d2c00181cf001e02d47d4401181ca002400683e1002a0014069810300223fb47f180390b5e01ac1c887d52356003c7fb90990462247c2a78bf080230024081806500220e441c785a70b5e021423f90d70dce02843684011811e040c3ea87d7235649a4064891f2132086400481032196436401c800f88ee02b2006c0090206030407580e507ca001400a800f001a43c400a8011000a040c00483e501820394075800f001a02242d0800902063fa4032808f07221f5c3ee9269261a03243478217043a430485790f480230054002810300120f9406080e501d6003c7d4800d8012040c0068fb71f223e0c2d081b500ca0e447d287dd03ae4c343a5400d8012040c006906f1fe606d4032808f21a616bc036400d8026002404481030022481c00083950aee0032009c5a10012040c0eb801300ca023c94e839080273f2c0da8fe280231684004810300223f2c7fb81b510223f8c40b806b220900462d08009020601940478fa107221f5c3ed926910360324408821721b242bc02d400f8206030407580e500120f940698005002a01a42438151071e1f5c3ed92691036003c0008011240e1f2c81b90311f863e2c408808f24f100460818015000a034c06080e501d6003c000800900d2121c1c787db10361f5c9348151043e05bc7f48fa906a2023c87b80c9047e2042007c00900d2121c1c787d523b6040c007816f072a3ea2007c151001201a4243838f0faa476c008908d001d00460819031072a3e2a007c195001201a4243838f0206003c4c99311002600440ee8fb68027040c0174011801201a4243838f0fb21fd43eb92690206004c7f9912d011e16ac0084013801201a4243838f02c21f52008c0c70cf5003e3ed881b0faa476c081800f072a006a007cfb710223eea006c5a10f1e476c90d8819071a12dc7114005801a00440818905000a003c00a800901ca03ac0098069090e43047f48fa900ea16bc0478129103d004e0088005001e005400481031f96414c032843f0b5e1d2c839879f0fb60e4c23f84450e42043c95f4011800a003c00680150012040c0088089260e430480e85af00d6))) (q (ReplayFast.packedGroup 5 0x34c22e91c716da2d145ac81ed07e90056021800d01a617cc6704013866a059c06981bf22aa213c2b78e05264e4d5c9aa84670172012c5f8861f01ad0046096826700861c1c00680d3037e05e46788a691a0e11743bc823519cd003e021800d01a604b40078b8719da11743bc884f001a034c0df8342801f12dc00680d3095a099c6784001870e10cc000400d801617dc006800f00220b7c749877b0f7a1df43d58111060606fc369847327420b5c27e824715522884089804914910046007800d001617dc08884ff1d261dec3de8303037e11cc3d193a11559003e0068043037e04b408884ff0da61e8c1938480801b003418181bf1b42100a006c00f001a0924597400f801e00443dd921e80230054007812d00161c3c00983d922aa004400b8183196636e46a8401780422cc200ac04301a60c5a009c1bf0806003406980131ad6010c18b401380260b7c096861d18e635d40c58cb103060084597401380260024181811d064e040c290824101c6207463a8c2b1966219c068895908be026c06c83888027002c6a78d510c1a0042007c1bf080500360df8403064e063c005c00f001a034c0058013022e099c00c401381a606fc2168779109e006416f84ad0685002e0048103002a04e409a92fb001e0444006800b06f2034c0df801305be04b418381171ca200a467340138012040c00a8dd7026a10a41f8813925f6003c27f800d00160de406981bf002611743bc8783109e21343fb811704ce005c2218a61236e460c5268691010d005e2608d0680270054007800d01a606fc00b915500262e3c5368ceb00863f5c2678f9717f5004e006800f020600546eb8017109e04d421483f109fe034c0df844314c2284c8db9183149a1a44009401781a61de421681170086099c2608178802b003c27f8111001a034c0df809b016605943bc884f002a005c5098b8f066a4c9c5c1401780160034007811109fe026c0b28783109a104c05580eb00120ddc1bc813501a6040c3fb811704ce005c06080dd003313040fe4017801604d4004800f022204f437f841301c20de41ff83d30002193c01584ef27463f1481784ad0525005627f809b02ca1e0c42680b301a60b7c0968117017a4c5423985ff1715003e00680d3001e04b408b8015013602cc6ed85ff17090056004800b037e100c069800d001e05646708521020604b408b837906ee0b7c67891d3188e04d421492fb02720fc41fb801517e608ec7eb8b850f0e1dec127822b06b6008200ac0d3025a045c28286f7037e100c7cb8b850fee17fc42091550f6a48346458321060e07642418cec801f034c0068947037e100c67a800f170a) (q (ReplayFast.packedGroup 4 0x13ec441812d177e31cc024824118510026003832706061b4c006800900150036003830327421eec4278327000a1b4c006800f213e349a007c0051a7100360218007064e1b4c31284fb1781002e003800501a6047c6a340098c4a35e2003c1bf0806001408880d30012297c2248007022d00260df800b04920024505400b808604b40df84031d261dec3de801f090100260df84031d261e0c4268249037e001444089fe800f010c32a400581a606fc006800714c600340698005022e0d640054007801a034c00281170622141400585f7000e1c5c239864b02221ada003c007001a034c0028117001617dc239800302220b7c6784007800e00340698005022e12dc7558cec800f003c00680d3000a045c00585f700123704425875b108245546ed8473006a180c084809b06221414216810b19c214847eb920d17e6001c6458cf512f225640248ec70349003e00680d3000a045c00585f71b82212c3ad81bf085a298a002c00d01a606fc021812d0022298c5098a6d08ba1de442780050db22932002c01101a6002c0078267008600340df83f5000a27ea008c0130022034c096800d098233d2009c011001e099c005860d00860034069857d00261de400a812306ce454c09280b9002e322c5f983f50daa1b241214017801e099c0058043001a) (ReplayFast.packedGroup 3 0x60004004800501a60b7c09689a88007000400480d30006029400382df025a2e2c08b8eab1709001e003878b01a6010c08b800505be189c2248bf30092180a001c0010012034c16f812d13550006004800501a6000c02182670062002c23780070a46188c99d915307e6112c42b80010eb1002e003800501a6335466b8471081d000e004800501a6045c0058cdf0bfa000a005c007000a034c0b98cd519ae4cec751842c8013001c1938303000a002437b8839114a1b4c3dd8189085d0026004812d000e0c9c00286d31a6e001c19386d30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37185 : (runProg 6 (evenMask 217) (s37185,get4 s37185 0) p37185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h44 h56 h64 h72 h76 h80 h84 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,Z7202,(R u1 Z3 1)⟩,⟨Z1127,(R (R Z5200 u84 84) u103 103),Z1127,Z1127⟩,⟨Z1934,(R Z5544 u106 106),Z1934,Z1934⟩,⟨(R u56 Z2750 56),Z6118,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z139,(R Z4228 u106 106),Z7491,Z139⟩,⟨Z1353,Z5282,Z1353,Z1353⟩,⟨(R u44 Z2191 44),Z5650,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2987,Z6388,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z441 65),(R Z4392 u103 103),(R Z7723 u28 28),(R u65 Z441 65)⟩,⟨(R u29 Z1502 29),(R Z5371 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z5745,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6614,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4592 u103 103),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1761,Z5455,Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z5861,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,Z6887,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R Z7243 u28 28),(R u65 Z28 65)⟩,⟨Z1165,Z5220,Z1165,Z1165⟩,⟨Z1969,(R Z5565 u103 103),Z1969,Z1969⟩,⟨(R u56 Z2789 56),Z6170,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4258 u84 84),Z7531,(R u14 Z264 14)⟩,⟨Z1391,Z5302,Z1391,Z1391⟩,⟨(R Z2238 u108 108),Z5677,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3016,Z6436,Z3016,Z3016⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4466,Z7774,(R (R Z510 u78 78) u106 106)⟩,⟨Z1553,(R (R Z5391 u84 84) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2397 45),Z5782,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3242 128),Z6678,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z927,(R Z4639 u103 103),Z927,Z927⟩,⟨(R Z1814 u103 103),(R Z5474 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),Z5978,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,Z6956,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,Z7310,(R u65 Z62 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5240 u106 106),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1998,(R Z5590 u103 103),Z1998,Z1998⟩,⟨(R u56 Z2843 56),Z6220,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z318,(R Z4296 u84 84),(R Z7580 u28 28),Z318⟩,⟨Z1412,(R Z5322 u84 84),Z1412,Z1412⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5705,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3041,(R Z6524 u28 28),Z3041,Z3041⟩⟩,⟨⟨Z557,(R Z4522 u103 103),Z557,Z557⟩,⟨(R u93 Z1592 93),(R Z5415 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2493 49),Z5810,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 (R Z3312 u120 120) 128),Z6756,(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨Z981,(R Z4666 u106 106),Z981,Z981⟩,⟨Z1831,(R Z5493 u106 106),Z1831,Z1831⟩,⟨(R u113 Z2615 113),Z6018,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3618,Z7039,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3963,(R Z7349 u28 28),(R u1 Z99 1)⟩,⟨Z1327,(R Z5260 u103 103),Z1327,Z1327⟩,⟨Z2083,Z5624,Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z6282,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4346,Z7625,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1486 93),(R Z5343 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),(R (R Z5725 u103 103) u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3079 128),Z6570,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u14 Z689 14),Z4550,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z5835 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3351,(R Z6831 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u24 Z1008 24),Z4703,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1860,(R Z5524 u103 103),Z1860,Z1860⟩,⟨(R (R Z2679 u84 84) u120 120),Z6066,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3675,Z7093,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z7207,(R u1 Z8 1)⟩,⟨Z1140,(R Z5205 u84 84),Z1140,Z1140⟩,⟨Z1943,Z5550,Z1943,Z1943⟩,⟨Z2769,Z6130,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z174 72),Z4242,Z7496,(R u72 Z174 72)⟩,⟨Z1357,(R Z5286 u103 103),Z1357,Z1357⟩,⟨(R u44 Z2199 44),(R Z5655 u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2995 u106 106),(R Z6408 u28 28),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z459,Z4416,Z7735,Z459⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5375 u84 84) u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2358 109),Z5752,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),Z6622,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4604,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z5459,Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z5868,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3463,Z6907,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3845,Z7251,(R u65 Z34 65)⟩,⟨Z1192,Z5226,Z1192,Z1192⟩,⟨Z1974,(R Z5570 u106 106),Z1974,Z1974⟩,⟨Z2801,(R Z6192 u28 28),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z276 72),(R Z4266 u84 84),Z7536,(R u72 Z276 72)⟩,⟨Z1395,Z5310,Z1395,Z1395⟩,⟨(R u44 Z2243 44),(R Z5685 u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3023,(R Z6496 u28 28),Z3023,Z3023⟩⟩,⟨⟨(R u12 Z518 12),(R Z4486 u106 106),Z7804,(R u12 Z518 12)⟩,⟨(R u29 Z1557 29),(R (R Z5397 u84 84) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R Z5791 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,Z6690,Z3263,Z3263⟩⟩,⟨⟨(R Z931 u84 84),(R Z4647 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1819,Z5479,Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z5990,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3564,(R Z6984 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,Z7315,(R u65 Z66 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5245,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2032,Z5602,Z2032,Z2032⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6238,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R Z323 u8 8),Z4313,Z7588,(R Z323 u8 8)⟩,⟨Z1452,(R Z5329 u84 84),Z1452,Z1452⟩,⟨(R u44 Z2263 44),(R Z5710 u106 106),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3045,Z6536,Z3045,Z3045⟩⟩,⟨⟨(R Z561 u76 76),(R Z4526 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1606,Z5422,Z1606,Z1606⟩,⟨(R u49 Z2500 49),(R (R Z5817 u103 103) u106 106),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3317,(R Z6795 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z985 u84 84),(R Z4670 u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1835 44),Z5500,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2628,Z6030,Z2628,Z2628⟩,⟨Z3633,Z7055,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4202,Z7358,(R u1 Z103 1)⟩,⟨(R Z1333 u28 28),Z5265,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2122 109),(R Z5629 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2952,(R Z6360 u28 28),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4352,(R Z7692 u28 28),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1490 93),(R Z5349 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R Z5730 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3085 128),Z6582,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4557 u103 103),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5441,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R Z5840 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3372,Z6839,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1076 93),Z4722,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1867,Z5529,Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z6078,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3689,(R Z7120 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R Z7216 u28 28),(R u65 Z20 65)⟩,⟨(R Z1144 u88 88),Z5209,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1956,Z5554,Z1956,Z1956⟩,⟨Z2779,Z6140,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z200 1),Z4248,(R Z7514 u28 28),(R u1 Z200 1)⟩,⟨Z1376,(R Z5292 u106 106),Z1376,Z1376⟩,⟨Z2209,Z5660,Z2209,Z2209⟩,⟨Z2999,Z6416,Z2999,Z2999⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4442 u106 106),Z7746,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5380 u84 84),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2383 45),(R Z5767 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3198 128),Z6658,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4618,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1788,Z5464,Z1788,Z1788⟩,⟨(R u113 Z2555 113),Z5939,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,Z6924,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3852,Z7266,(R u1 Z38 1)⟩,⟨(R Z1197 u88 88),Z5230,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1983,Z5575,Z1983,Z1983⟩,⟨Z2828,Z6200,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z286 72),(R Z4280 u84 84),Z7542,(R u72 Z286 72)⟩,⟨Z1403,(R Z5314 u84 84),Z1403,Z1403⟩,⟨(R u44 Z2248 44),(R Z5691 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3029,(R Z6504 u28 28),Z3029,Z3029⟩⟩,⟨⟨Z525,Z4502,Z7809,Z525⟩,⟨(R u29 Z1567 29),(R (R Z5402 u84 84) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5796 u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3296 128),Z6702,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z936,(R Z4651 u106 106),Z936,Z936⟩,⟨(R u44 Z1823 44),(R Z5483 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2600,Z5998,Z2600,Z2600⟩,⟨Z3575,Z6995,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7322,(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),Z5249,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2042 56),Z5607,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6254,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u72 Z329 72),Z4329,Z7599,(R u72 Z329 72)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5333 u84 84) u106 106),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5715,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3049,Z6548,Z3049,Z3049⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4534,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u80 Z1644 80),Z5426,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2506 113),(R (R Z5822 u103 103) u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,Z6801,Z3321,Z3321⟩⟩,⟨⟨Z992,Z4676,Z992,Z992⟩,⟨Z1845,Z5508,Z1845,Z1845⟩,⟨(R u56 Z2647 56),Z6038,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3641,(R Z7084 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4214,Z7372,(R u65 Z117 65)⟩,⟨Z1342,(R Z5270 u106 106),Z1342,Z1342⟩,⟨(R u44 Z2139 44),(R Z5633 u106 106),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2962,Z6368,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4366,(R Z7706 u28 28),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1494 93),(R Z5358 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R Z5735 u106 106),Z2329,Z2329⟩,⟨Z3093,Z6590,Z3093,Z3093⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4564 u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1735,(R Z5446 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2523 49),(R Z5845 u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3384,Z6846,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z1088 93),Z4731,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1871,(R Z5534 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z6086,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3726,Z7137,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,Z7224,(R u65 Z24 65)⟩,⟨(R u24 Z1154 24),(R Z5215 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1964,(R Z5560 u103 103),Z1964,Z1964⟩,⟨(R Z2783 u120 120),Z6154,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z244,(R Z4254 u84 84),Z7522,Z244⟩,⟨(R Z1384 u28 28),(R Z5297 u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2233,Z5666,Z2233,Z2233⟩,⟨Z3009,Z6428,Z3009,Z3009⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4450,Z7770,(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1531 93),(R Z5385 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),(R Z5772 u106 106),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3232 u64 64),Z6666,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z906,(R Z4626 u103 103),Z906,Z906⟩,⟨Z1800,Z5468,Z1800,Z1800⟩,⟨Z2574,Z5964,Z2574,Z2574⟩,⟨Z3500,Z6950,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3857,Z7280,(R u1 Z42 1)⟩,⟨(R u24 Z1203 24),Z5236,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1990,Z5580,Z1990,Z1990⟩,⟨(R (R Z2836 u103 103) u120 120),Z6212,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z300,(R Z4292 u84 84),Z7554,Z300⟩,⟨Z1408,(R Z5318 u84 84),Z1408,Z1408⟩,⟨(R u44 Z2253 44),Z5696,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3034,(R Z6516 u28 28),Z3034,Z3034⟩⟩,⟨⟨Z551,Z4512,Z7844,Z551⟩,⟨(R u93 Z1581 93),(R Z5407 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5801 u106 106),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3303 128),Z6738,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z960,(R Z4656 u106 106),Z960,Z960⟩,⟨(R u44 Z1827 44),(R Z5488 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2605 113),Z6010,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3613,Z7011,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,Z7330,(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),Z5256,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u72 Z2069 72),Z5615,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u49 Z2901 49),Z6270,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z340,(R Z4338 u103 103),Z7609,Z340⟩,⟨(R u29 Z1476 29),(R Z5338 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2316 109),Z5720,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3054,Z6556,Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4543,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1659,Z5432,Z1659,Z1659⟩,⟨(R u113 Z2510 113),(R Z5827 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3335,Z6812,Z3335,Z3335⟩⟩,⟨⟨Z999,Z4692,Z999,Z999⟩,⟨Z1851,Z5516,Z1851,Z1851⟩,⟨(R Z2675 u120 120),Z6052,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3647,Z7089,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4222 u103 103),Z7384,(R u65 Z127 65)⟩,⟨Z1347,Z5275,Z1347,Z1347⟩,⟨(R u44 Z2151 44),Z5641,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2973,Z6380,Z2973,Z2973⟩⟩,⟨⟨(R u1 Z414 1),Z4382,(R Z7710 u28 28),(R u1 Z414 1)⟩,⟨(R u93 Z1498 93),(R (R Z5366 u84 84) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5740,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6606,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4584,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1751,Z5451,Z1751,Z1751⟩,⟨(R u49 Z2527 49),(R Z5852 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3451,Z6859,Z3451,Z3451⟩⟩,⟨⟨(R u24 Z1108 24),(R Z5195 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1906 109),Z5540,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2736 56),Z6094,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3738,Z7165,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R Z7204 u28 28),(R u1 Z4 1)⟩,⟨Z1128,(R (R Z5201 u84 84) u106 106),Z1128,Z1128⟩,⟨Z1936,Z5545,Z1936,Z1936⟩,⟨Z2751,Z6120,Z2751,Z2751⟩⟩,⟨⟨Z141,Z4230,Z7492,Z141⟩,⟨Z1354,Z5283,Z1354,Z1354⟩,⟨(R u44 Z2192 44),Z5652,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2990,Z6390,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),(R Z4396 u106 106),(R Z7724 u28 28),(R u65 Z446 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5372 u84 84),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5746,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6616,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z830,(R Z4596 u106 106),Z830,Z830⟩,⟨(R Z1762 u106 106),(R Z5456 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2532 49),Z5862,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,Z6893,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7244 u28 28),(R u65 Z30 65)⟩,⟨Z1167,Z5221,Z1167,Z1167⟩,⟨Z1971,(R Z5566 u106 106),Z1971,Z1971⟩,⟨(R u56 Z2795 56),Z6178,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4260 u84 84),Z7533,(R u14 Z265 14)⟩,⟨Z1392,Z5304,Z1392,Z1392⟩,⟨(R Z2239 u108 108),Z5679,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3018,Z6438,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4467,Z7785,(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1554 29),(R (R Z5392 u84 84) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),Z5787,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3243 128),Z6680,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z928,(R Z4640 u103 103),Z928,Z928⟩,⟨Z1815,Z5475,Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z5980,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3517,Z6957,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,Z7311,(R u65 Z63 65)⟩,⟨(R u24 Z1212 24),Z5241,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2001,Z5593,Z2001,Z2001⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6224,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z320,(R Z4302 u84 84),(R Z7582 u28 28),Z320⟩,⟨Z1440,(R Z5325 u84 84),Z1440,Z1440⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5706,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3042,(R Z6526 u28 28),Z3042,Z3042⟩⟩,⟨⟨Z558,(R Z4523 u103 103),Z558,Z558⟩,⟨(R u93 Z1593 93),(R Z5417 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2496 49),Z5814,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z6768 u28 28),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z982,(R Z4667 u106 106),Z982,Z982⟩,⟨(R u44 Z1832 44),Z5494,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),Z6020,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3619,Z7045,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4194,(R Z7351 u28 28),(R u1 Z100 1)⟩,⟨(R Z1328 u28 28),(R Z5261 u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2084 45),(R (R Z5625 u103 103) u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z6350,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z383 72),Z4348,(R Z7688 u28 28),(R u72 Z383 72)⟩,⟨(R u93 Z1487 93),(R (R Z5345 u84 84) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),(R Z5726 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3080,Z6572,Z3080,Z3080⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4551,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5437,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5836 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3352,(R Z6833 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z1042,Z4704,Z1042,Z1042⟩,⟨Z1863,(R Z5525 u106 106),Z1863,Z1863⟩,⟨(R (R Z2680 u84 84) u120 120),Z6068,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3677,Z7099,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,Z7209,(R u1 Z14 1)⟩,⟨Z1141,(R Z5206 u84 84),Z1141,Z1141⟩,⟨Z1945,(R Z5551 u103 103),Z1945,Z1945⟩,⟨Z2770,Z6134,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z180 72),Z4243,Z7498,(R u72 Z180 72)⟩,⟨Z1358,(R Z5287 u103 103),Z1358,Z1358⟩,⟨Z2203,(R Z5656 u106 106),Z2203,Z2203⟩,⟨(R Z2996 u106 106),Z6410,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4420,Z7742,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1507 29),(R Z5376 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),(R Z5753 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3181 u64 64),Z6624,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4612,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,Z5461,Z1784,Z1784⟩,⟨(R u113 Z2552 113),Z5879,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3464,Z6909,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3847,Z7253,Z35⟩,⟨Z1193,(R Z5227 u103 103),Z1193,Z1193⟩,⟨Z1975,(R Z5571 u106 106),Z1975,Z1975⟩,⟨Z2803,Z6194,Z2803,Z2803⟩⟩,⟨⟨(R u72 Z277 72),(R Z4270 u84 84),Z7537,(R u72 Z277 72)⟩,⟨Z1396,Z5311,Z1396,Z1396⟩,⟨(R u44 Z2245 44),(R Z5686 u103 103),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3024,(R Z6498 u28 28),Z3024,Z3024⟩⟩,⟨⟨(R u12 Z519 12),(R Z4487 u106 106),Z7805,(R u12 Z519 12)⟩,⟨(R u29 Z1564 29),(R (R Z5398 u84 84) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R Z5793 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3291 128),Z6692,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4648 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u44 Z1820 44),Z5480,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2589 49),Z5992,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3566,(R Z6986 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,Z7316,(R u65 Z67 65)⟩,⟨Z1254,Z5246,Z1254,Z1254⟩,⟨(R u56 Z2033 56),Z5603,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2852 56),Z6242,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z324 u8 8),Z4314,Z7589,(R Z324 u8 8)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5330 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2297 45),Z5711,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3046,Z6538,Z3046,Z3046⟩⟩,⟨⟨(R Z562 u76 76),(R Z4527 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5423 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2502 49),(R (R Z5818 u103 103) u106 106),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,Z6796,Z3318,Z3318⟩⟩,⟨⟨(R Z986 u84 84),(R Z4671 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1836 44),Z5501,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2641 56),Z6032,(R u56 Z2641 56),(R u56 Z2641 56)⟩,⟨Z3635,Z7060,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4206,Z7362,(R u1 Z104 1)⟩,⟨Z1335,Z5266,Z1335,Z1335⟩,⟨(R u109 Z2128 109),(R Z5630 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2953,Z6362,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4358,(R Z7694 u28 28),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1491 93),(R Z5350 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),(R Z5731 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3087,Z6584,Z3087,Z3087⟩⟩,⟨⟨Z724,(R Z4558 u103 103),Z724,Z724⟩,⟨Z1712,Z5442,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R Z5841 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3373,Z6840,Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1077 93),Z4724,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1868 u108 108),Z5531,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2713 113),Z6080,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3692,Z7128,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,Z7217,(R u65 Z21 65)⟩,⟨(R Z1145 u88 88),Z5211,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1957,Z5556,Z1957,Z1957⟩,⟨Z2780,Z6146,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z221 65),Z4250,(R Z7516 u28 28),(R u65 Z221 65)⟩,⟨Z1380,(R Z5293 u106 106),Z1380,Z1380⟩,⟨Z2229,Z5661,Z2229,Z2229⟩,⟨Z3000,Z6418,Z3000,Z3000⟩⟩,⟨⟨(R u12 Z475 12),(R Z4443 u106 106),Z7755,(R u12 Z475 12)⟩,⟨(R u93 Z1527 93),(R Z5381 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),(R Z5768 u106 106),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3199 128),Z6660,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4620,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,(R Z5465 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z5954,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,Z6946,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7267,(R u1 Z39 1)⟩,⟨(R Z1198 u88 88),Z5232,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1984,Z5576,Z1984,Z1984⟩,⟨Z2831,Z6202,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4284 u84 84) u103 103),Z7543,(R u72 Z289 72)⟩,⟨Z1404,(R Z5315 u84 84),Z1404,Z1404⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5692 u106 106),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3031,(R Z6510 u28 28),Z3031,Z3031⟩⟩,⟨⟨Z528,Z4506,Z7810,Z528⟩,⟨(R u29 Z1568 29),(R Z5403 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2470 80),(R Z5797 u106 106),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3297 128),Z6704,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z941,(R Z4652 u106 106),Z941,Z941⟩,⟨Z1824,(R Z5485 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z6000,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3589,Z7001,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,Z7324,(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),Z5252,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2044 56),Z5608,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6258,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z331 72),Z4332,Z7606,(R u72 Z331 72)⟩,⟨(R u29 Z1468 29),(R Z5334 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z5716,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3050,Z6550,Z3050,Z3050⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4535,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u128 Z1645 128),Z5429,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2507 113),(R Z5823 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R Z6807 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z993,Z4682,Z993,Z993⟩,⟨Z1847,(R Z5513 u103 103),Z1847,Z1847⟩,⟨Z2652,Z6046,Z2652,Z2652⟩,⟨Z3642,Z7085,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4216,Z7373,(R u65 Z118 65)⟩,⟨Z1344,Z5271,Z1344,Z1344⟩,⟨Z2146,(R Z5636 u106 106),Z2146,Z2146⟩,⟨Z2963,Z6370,Z2963,Z2963⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4368,(R Z7707 u28 28),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1495 93),(R Z5363 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R Z5736 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3096 128),Z6592,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4569,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1736,(R Z5447 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2524 49),(R Z5846 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3385,Z6848,Z3385,Z3385⟩⟩,⟨⟨Z1091,Z4732,Z1091,Z1091⟩,⟨(R u45 Z1873 45),(R Z5535 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2726 113),Z6088,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3729,Z7146,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R Z7238 u28 28),(R u65 Z25 65)⟩,⟨(R u24 Z1155 24),Z5216,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1966,(R Z5561 u103 103),Z1966,Z1966⟩,⟨(R Z2784 u120 120),Z6156,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z247,(R Z4255 u84 84),Z7523,Z247⟩,⟨(R Z1385 u28 28),Z5298,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2235,Z5667,Z2235,Z2235⟩,⟨Z3011,Z6430,Z3011,Z3011⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4451,Z7771,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1533 93),(R Z5387 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),(R Z5773 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3234 u64 64),Z6668,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z907,(R Z4628 u103 103),Z907,Z907⟩,⟨Z1801,Z5470,Z1801,Z1801⟩,⟨Z2575,Z5966,Z2575,Z2575⟩,⟨Z3501,Z6951,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z7285,(R u1 Z43 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5237,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1993,Z5585,Z1993,Z1993⟩,⟨(R (R Z2837 u103 103) u120 120),Z6214,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z314,(R Z4293 u84 84),Z7555,Z314⟩,⟨Z1409,(R (R Z5319 u84 84) u103 103),Z1409,Z1409⟩,⟨(R u44 Z2254 44),Z5699,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3035,(R Z6518 u28 28),Z3035,Z3035⟩⟩,⟨⟨Z554,Z4513,Z7846,Z554⟩,⟨(R u93 Z1583 93),(R Z5409 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5804,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3306 128),Z6750,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z962,(R Z4662 u106 106),Z962,Z962⟩,⟨Z1828,(R Z5489 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6012,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3614,Z7013,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R Z7345 u28 28),(R u1 Z90 1)⟩,⟨(R u93 Z1299 93),Z5257,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u72 Z2071 72),(R Z5618 u106 106),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u49 Z2907 49),Z6274,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z343,(R Z4340 u103 103),Z7610,Z343⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5339 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2317 109),Z5722,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3055 44),Z6558,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4546,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5433,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5829 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,Z6813,Z3337,Z3337⟩⟩,⟨⟨(R u24 Z1001 24),Z4699,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1854,Z5520,Z1854,Z1854⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6058 u28 28),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3649,Z7090,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4224 u103 103),Z7386,(R u65 Z128 65)⟩,⟨Z1348,(R Z5277 u103 103),Z1348,Z1348⟩,⟨(R u44 Z2152 44),Z5644,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2976,Z6382,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),Z4383,(R Z7718 u28 28),(R u1 Z415 1)⟩,⟨(R u93 Z1499 93),(R Z5367 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z5741,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6608,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4586,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1757,Z5452,Z1757,Z1757⟩,⟨(R u49 Z2528 49),Z5854,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,Z6860,Z3452,Z3452⟩⟩,⟨⟨(R u24 Z1109 24),(R Z5197 u84 84),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u109 Z1917 109),Z5541,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2742,Z6102,Z2742,Z2742⟩,⟨Z3739,(R Z7177 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,Z7205,(R u1 Z6 1)⟩,⟨Z1138,(R Z5202 u84 84),Z1138,Z1138⟩,⟨Z1937,Z5546,Z1937,Z1937⟩,⟨Z2754,(R Z6126 u28 28),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z161 12),Z4234,Z7493,(R u12 Z161 12)⟩,⟨Z1355,Z5284,Z1355,Z1355⟩,⟨(R u44 Z2197 44),Z5653,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2993 u106 106),Z6394,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4402,(R Z7725 u28 28),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),(R Z5373 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5750,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6618,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4600,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1763 u106 106),(R Z5457 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2549 113),Z5866,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,Z6903,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R Z7245 u28 28),(R u65 Z31 65)⟩,⟨Z1187,Z5224,Z1187,Z1187⟩,⟨Z1972,(R Z5567 u106 106),Z1972,Z1972⟩,⟨(R u56 Z2796 56),Z6182,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4262 u84 84),Z7534,(R u14 Z267 14)⟩,⟨Z1393,Z5305,Z1393,Z1393⟩,⟨(R Z2240 u108 108),(R (R Z5680 u103 103) u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3020,Z6442,Z3020,Z3020⟩⟩,⟨⟨Z512,Z4468,Z7789,Z512⟩,⟨(R u29 Z1555 29),(R (R Z5394 u84 84) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z5788,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3245 128),Z6682,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z929,(R Z4642 u103 103),Z929,Z929⟩,⟨(R Z1817 u103 103),Z5476,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),(R Z5986 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3524,Z6963,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,Z7312,(R u65 Z64 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5242,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2030,(R Z5600 u103 103),Z2030,Z2030⟩,⟨(R u56 Z2846 56),Z6226,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4306 u84 84),(R Z7583 u28 28),(R Z321 u8 8)⟩,⟨Z1443,(R Z5326 u84 84),Z1443,Z1443⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5708,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3043,(R Z6528 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R Z559 u76 76),(R Z4524 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1594 93),Z5420,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),Z5815,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 (R Z3315 u120 120) 128),Z6769,(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4668 u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u44 Z1833 44),Z5496,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2617 113),Z6022,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3620,Z7048,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4196,Z7354,(R u1 Z101 1)⟩,⟨(R Z1329 u28 28),Z5262,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2107,(R Z5626 u103 103),Z2107,Z2107⟩,⟨Z2946,Z6352,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4349,(R Z7689 u28 28),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1488 93),(R Z5346 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R Z5727 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3082,Z6578,Z3082,Z3082⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4553,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5438,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5837 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,(R Z6834 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z1065,Z4707,Z1065,Z1065⟩,⟨(R Z1865 u108 108),Z5526,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2681,Z6070,Z2681,Z2681⟩,⟨Z3680,Z7101,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,Z7212,(R u1 Z18 1)⟩,⟨(R Z1142 u88 88),(R Z5207 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1946,(R Z5552 u106 106),Z1946,Z1946⟩,⟨Z2777,Z6136,Z2777,Z2777⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4246,(R Z7512 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1359,(R Z5289 u103 103),Z1359,Z1359⟩,⟨Z2204,Z5657,Z2204,Z2204⟩,⟨(R Z2997 u106 106),Z6412,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u14 Z466 14),Z4422,Z7744,(R u14 Z466 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5377 u84 84),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5763 u103 103),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R Z3182 u64 64),Z6654,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4614,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1786,Z5462,Z1786,Z1786⟩,⟨(R u113 Z2553 113),Z5899,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3465,Z6918,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,Z7257,(R u1 Z36 1)⟩,⟨(R Z1195 u88 88),(R Z5228 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1976,Z5572,Z1976,Z1976⟩,⟨Z2804,Z6196,Z2804,Z2804⟩⟩,⟨⟨Z283,(R Z4277 u84 84),Z7540,Z283⟩,⟨Z1400,Z5312,Z1400,Z1400⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5687 u106 106),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3026,(R Z6500 u28 28),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z522 12),Z4490,Z7806,(R u12 Z522 12)⟩,⟨(R u29 Z1565 29),(R (R Z5400 u84 84) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),(R Z5794 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3293 128),Z6694,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4649 u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1821,(R (R Z5481 u103 103) u106 106),Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z5994,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3572,(R Z6987 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,Z7318,(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),Z5247,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2036 56),Z5605,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6250 u28 28),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z325 u8 8),Z4316,Z7591,(R Z325 u8 8)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5331 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),Z5712,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3047,Z6540,Z3047,Z3047⟩⟩,⟨⟨(R Z563 u76 76),(R Z4528 u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u128 Z1639 128),(R Z5424 u106 106),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2504 49),(R (R Z5820 u103 103) u106 106),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3319,Z6798,Z3319,Z3319⟩⟩,⟨⟨Z988,(R Z4672 u106 106),Z988,Z988⟩,⟨Z1837,Z5502,Z1837,Z1837⟩,⟨(R u56 Z2645 56),Z6034,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3637,Z7064,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4210,Z7364,(R u65 Z115 65)⟩,⟨Z1336,Z5267,Z1336,Z1336⟩,⟨(R Z2133 u106 106),(R Z5631 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2958,Z6366,Z2958,Z2958⟩⟩,⟨⟨(R u72 Z392 72),Z4360,(R Z7697 u28 28),(R u72 Z392 72)⟩,⟨(R u93 Z1492 93),(R Z5351 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R Z5732 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3089 128),Z6586,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4559 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R Z5842 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,Z6842,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1082 93),Z4726,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u108 108),Z5532,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2714 113),Z6082,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3704,Z7129,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,Z7219,(R u65 Z22 65)⟩,⟨(R Z1147 u88 88),Z5212,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1962,Z5558,Z1962,Z1962⟩,⟨(R Z2781 u120 120),Z6148,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4251,(R Z7517 u28 28),(R u65 Z233 65)⟩,⟨(R Z1381 u28 28),(R Z5295 u106 106),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2230,Z5662,Z2230,Z2230⟩,⟨Z3005,Z6420,Z3005,Z3005⟩⟩,⟨⟨(R u14 Z476 14),Z4446,Z7757,(R u14 Z476 14)⟩,⟨(R u93 Z1528 93),(R (R Z5383 u84 84) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),(R Z5769 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,Z6662,Z3209,Z3209⟩⟩,⟨⟨Z883,(R (R Z4623 u103 103) u106 106),Z883,Z883⟩,⟨Z1791,(R Z5466 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2557 113),Z5958,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,(R Z6948 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3855,Z7268,(R u1 Z40 1)⟩,⟨(R Z1199 u88 88),Z5233,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1986,Z5578,Z1986,Z1986⟩,⟨(R (R Z2834 u103 103) u120 120),Z6204,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z292,(R (R Z4286 u84 84) u106 106),Z7544,Z292⟩,⟨Z1406,(R Z5316 u84 84),Z1406,Z1406⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5693,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3032,(R Z6512 u28 28),Z3032,Z3032⟩⟩,⟨⟨Z531,Z4510,Z7833,Z531⟩,⟨(R u29 Z1569 29),(R Z5405 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5799 u106 106),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3300 128),(R Z6720 u28 28),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z957,(R Z4654 u106 106),Z957,Z957⟩,⟨Z1825,(R Z5486 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z6006,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3591,Z7004,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z3883,Z7327,Z87⟩,⟨(R u93 Z1287 93),Z5253,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2052 u8 8),(R Z5610 u106 106),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2893,Z6262,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z332 72),Z4334,Z7607,(R u72 Z332 72)⟩,⟨(R u29 Z1469 29),(R Z5335 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),(R Z5717 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3051,Z6552,Z3051,Z3051⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4536,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5430,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2508 113),(R Z5825 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3326,Z6808,Z3326,Z3326⟩⟩,⟨⟨(R u24 Z995 24),Z4686,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1848,(R Z5514 u106 106),Z1848,Z1848⟩,⟨Z2662,Z6048,Z2662,Z2662⟩,⟨Z3644,Z7086,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4218,Z7374,(R u65 Z125 65)⟩,⟨Z1345,Z5272,Z1345,Z1345⟩,⟨(R u44 Z2147 44),(R Z5637 u106 106),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2965,Z6372,Z2965,Z2965⟩⟩,⟨⟨Z406,Z4378,(R Z7708 u28 28),Z406⟩,⟨(R u93 Z1496 93),(R Z5364 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R Z5737 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3102 u108 108),Z6594,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z755 80),Z4572,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1737,Z5448,Z1737,Z1737⟩,⟨(R u49 Z2525 49),(R Z5850 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3433,Z6850,Z3433,Z3433⟩⟩,⟨⟨Z1095,(R Z5193 u84 84),Z1095,Z1095⟩,⟨(R u45 Z1886 45),Z5536,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2731,Z6090,Z2731,Z2731⟩,⟨Z3733,Z7148,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R Z7240 u28 28),(R u65 Z26 65)⟩,⟨(R u24 Z1158 24),Z5217,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1967,(R Z5563 u103 103),Z1967,Z1967⟩,⟨(R Z2786 u120 120),Z6158,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4256 u84 84),Z7525,(R u14 Z255 14)⟩,⟨Z1388,Z5300,Z1388,Z1388⟩,⟨(R Z2236 u108 108),(R Z5672 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3012,Z6432,Z3012,Z3012⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4458,Z7772,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1535 93),(R Z5388 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z5780,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3235 u64 64),Z6674,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z908,(R Z4631 u103 103),Z908,Z908⟩,⟨(R Z1812 u103 103),Z5471,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),Z5974,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3503,Z6953,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,Z7307,(R u1 Z44 1)⟩,⟨(R u24 Z1206 24),Z5238,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1995,Z5586,Z1995,Z1995⟩,⟨(R (R Z2838 u103 103) u120 120),Z6216,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z315,(R Z4294 u84 84),Z7559,Z315⟩,⟨Z1410,(R (R Z5320 u84 84) u106 106),Z1410,Z1410⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5700,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3037,(R Z6520 u28 28),Z3037,Z3037⟩⟩,⟨⟨Z555,Z4516,Z555,Z555⟩,⟨(R u93 Z1590 93),(R Z5410 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z5808,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3309 128),(R Z6753 u28 28),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z979,(R Z4663 u106 106),Z979,Z979⟩,⟨(R u44 Z1829 44),(R Z5491 u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2613 113),Z6014,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3615,Z7014,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3942 u103 103),(R Z7347 u28 28),(R u1 Z91 1)⟩,⟨Z1307,Z5258,Z1307,Z1307⟩,⟨(R u72 Z2074 72),Z5620,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2921 113),Z6278,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4342 u106 106),Z7620,(R Z352 u103 103)⟩,⟨(R u93 Z1484 93),(R Z5341 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z5723,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3060 44),Z6560,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4547,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5830 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,(R Z6829 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u24 Z1002 24),Z4700,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1856,Z5521,Z1856,Z1856⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6060 u28 28),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3651,Z7091,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4226 u106 106),Z7390,(R u65 Z129 65)⟩,⟨Z1349,(R Z5278 u106 106),Z1349,Z1349⟩,⟨Z2156,Z5645,Z2156,Z2156⟩,⟨Z2979,Z6384,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),Z4386,(R Z7719 u28 28),(R u65 Z434 65)⟩,⟨Z1500,(R Z5368 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z5742,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6610,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 Z813 80),Z4588,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1759 u106 106),Z5453,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2529 49),Z5856,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,Z6861,Z3454,Z3454⟩⟩,⟨⟨(R u24 Z1111 24),(R Z5198 u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1920 u103 103),Z5542,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2748 56),Z6106,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3741,Z7180,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z7206,(R u1 Z7 1)⟩,⟨Z1139,(R Z5203 u84 84),Z1139,Z1139⟩,⟨Z1940,Z5549,Z1940,Z1940⟩,⟨Z2768,(R Z6128 u28 28),Z2768,Z2768⟩⟩,⟨⟨(R Z164 u8 8),Z4235,Z7495,(R Z164 u8 8)⟩,⟨Z1356,(R (R Z5285 u103 103) u106 106),Z1356,Z1356⟩,⟨(R u44 Z2198 44),Z5654,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2994,(R Z6406 u28 28),Z2994,Z2994⟩⟩,⟨⟨Z455,Z4414,Z7733,Z455⟩,⟨(R u29 Z1505 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z5751,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,Z6620,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4602,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z5458,Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z5867,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,(R Z6906 u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,Z7249,(R u65 Z32 65)⟩,⟨Z1191,Z5225,Z1191,Z1191⟩,⟨Z1973,(R Z5569 u106 106),Z1973,Z1973⟩,⟨(R u56 Z2797 56),(R Z6190 u28 28),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4265 u84 84),Z7535,(R Z270 u8 8)⟩,⟨Z1394,Z5306,Z1394,Z1394⟩,⟨Z2241,(R Z5682 u103 103),Z2241,Z2241⟩,⟨Z3022,(R Z6494 u28 28),Z3022,Z3022⟩⟩,⟨⟨(R u12 Z513 12),Z4470,Z7803,(R u12 Z513 12)⟩,⟨(R u29 Z1556 29),(R (R Z5395 u84 84) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R (R Z5789 u103 103) u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3246 128),Z6684,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4644 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1818,Z5478,Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R Z5988 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3560,(R Z6982 u28 28),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,Z7314,(R u65 Z65 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5244,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2031,(R Z5601 u106 106),Z2031,Z2031⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6228,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4310 u84 84),(R Z7584 u28 28),(R Z322 u8 8)⟩,⟨Z1446,(R Z5327 u84 84),Z1446,Z1446⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z5709 u103 103),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3044,Z6534,Z3044,Z3044⟩⟩,⟨⟨(R Z560 u76 76),(R Z4525 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1595 93),Z5421,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2498 49),Z5816,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u128 (R Z3316 u120 120) 128),Z6771,(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4669 u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1834,Z5497,Z1834,Z1834⟩,⟨Z2626,Z6024,Z2626,Z2626⟩,⟨Z3632,Z7054,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4200,Z7356,(R u1 Z102 1)⟩,⟨(R Z1330 u28 28),Z5263,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2121 109),(R Z5627 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2947,(R Z6358 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R u72 Z386 72),Z4350,(R Z7691 u28 28),(R u72 Z386 72)⟩,⟨(R u93 Z1489 93),(R Z5347 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R Z5729 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3083 128),Z6580,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4556,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5440,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R Z5838 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3359,(R Z6835 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1070 93),Z4708,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u108 108),Z5527,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),Z6072,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3684,Z7103,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,Z7213,(R u65 Z19 65)⟩,⟨(R Z1143 u88 88),Z5208,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1948,Z5553,Z1948,Z1948⟩,⟨Z2778,Z6138,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z195 1),Z4247,(R Z7513 u28 28),(R u1 Z195 1)⟩,⟨Z1360,(R Z5291 u103 103),Z1360,Z1360⟩,⟨Z2205,Z5658,Z2205,Z2205⟩,⟨(R Z2998 u106 106),Z6414,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4426,Z7745,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1509 29),(R Z5379 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,(R Z5766 u103 103),Z2382,Z2382⟩,⟨(R u128 Z3195 128),Z6656,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4616,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1787,Z5463,Z1787,Z1787⟩,⟨(R u113 Z2554 113),Z5935,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3488,(R Z6921 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3850,Z7260,(R u1 Z37 1)⟩,⟨(R Z1196 u88 88),Z5229,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1981,Z5574,Z1981,Z1981⟩,⟨Z2807,Z6198,Z2807,Z2807⟩⟩,⟨⟨(R u72 Z285 72),(R Z4278 u84 84),Z7541,(R u72 Z285 72)⟩,⟨Z1401,(R Z5313 u84 84),Z1401,Z1401⟩,⟨(R u44 Z2247 44),(R Z5688 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3028,(R Z6502 u28 28),Z3028,Z3028⟩⟩,⟨⟨Z524,Z4495,Z7808,Z524⟩,⟨(R u29 Z1566 29),(R (R Z5401 u84 84) u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R Z5795 u103 103),Z2435,Z2435⟩,⟨(R u128 Z3294 128),Z6696,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z934,(R Z4650 u106 106),Z934,Z934⟩,⟨Z1822,(R Z5482 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z5996,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3574,Z6993,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R Z7321 u28 28),(R u65 Z69 65)⟩,⟨Z1278,Z5248,Z1278,Z1278⟩,⟨(R u56 Z2038 56),Z5606,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6252 u28 28),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u72 Z328 72),Z4326,Z7597,(R u72 Z328 72)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5332 u84 84) u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2303 45),Z5714,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3048,Z6546,Z3048,Z3048⟩⟩,⟨⟨(R u12 Z567 12),Z4532,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5425,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2505 49),(R (R Z5821 u103 103) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3320,Z6800,Z3320,Z3320⟩⟩,⟨⟨(R u24 Z990 24),Z4675,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u44 Z1838 44),Z5506,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2646 56),Z6036,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3639,Z7082,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4211,Z7371,(R u65 Z116 65)⟩,⟨Z1341,(R Z5269 u103 103),Z1341,Z1341⟩,⟨(R u44 Z2138 44),(R Z5632 u106 106),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2959,Z6367,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4364,(R Z7699 u28 28),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1493 93),(R Z5353 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R Z5733 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3091 128),Z6588,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4560 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1734,Z5445,Z1734,Z1734⟩,⟨Z2522,(R Z5844 u106 106),Z2522,Z2522⟩,⟨Z3382,Z6845,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1083 93),Z4730,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u108 108),Z5533,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2719 113),Z6084,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3706,Z7131,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,Z7221,(R u65 Z23 65)⟩,⟨Z1148,Z5213,Z1148,Z1148⟩,⟨Z1963,(R (R Z5559 u103 103) u106 106),Z1963,Z1963⟩,⟨(R Z2782 u120 120),Z6150,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4252,(R Z7518 u28 28),(R u65 Z239 65)⟩,⟨(R Z1383 u28 28),(R Z5296 u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2232,(R Z5665 u106 106),Z2232,Z2232⟩,⟨Z3006,Z6426,Z3006,Z3006⟩⟩,⟨⟨(R u14 Z478 14),Z4449,Z7761,(R u14 Z478 14)⟩,⟨(R u93 Z1530 93),(R Z5384 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),(R Z5771 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3211,Z6664,Z3211,Z3211⟩⟩,⟨⟨Z894,(R (R Z4624 u103 103) u106 106),Z894,Z894⟩,⟨Z1799,Z5467,Z1799,Z1799⟩,⟨(R u113 Z2558 113),Z5962,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,Z6949,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3856,Z7269,(R u1 Z41 1)⟩,⟨(R u24 Z1202 24),Z5234,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1987,Z5579,Z1987,Z1987⟩,⟨(R Z2835 u120 120),Z6210,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4288 u84 84) u106 106),Z7553,(R Z298 u78 78)⟩,⟨Z1407,(R Z5317 u84 84),Z1407,Z1407⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5695,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3033,(R Z6514 u28 28),Z3033,Z3033⟩⟩,⟨⟨Z550,Z4511,Z7835,Z550⟩,⟨(R u93 Z1580 93),(R Z5406 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2476 80),(R Z5800 u106 106),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 Z3302 128),Z6723,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨Z959,(R Z4655 u106 106),Z959,Z959⟩,⟨(R u44 Z1826 44),(R Z5487 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),Z6008,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3595,Z7010,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z7328,Z88⟩,⟨(R u93 Z1292 93),Z5255,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z5612,Z2067,Z2067⟩,⟨(R u49 Z2895 49),Z6264,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z334 72),Z4336,Z7608,(R u72 Z334 72)⟩,⟨(R u29 Z1473 29),(R Z5337 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z5718 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,Z6554,Z3052,Z3052⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4542,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5431,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2509 113),(R Z5826 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3327,Z6810,Z3327,Z3327⟩⟩,⟨⟨(R u24 Z996 24),Z4690,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1850,Z5515,Z1850,Z1850⟩,⟨Z2668,Z6050,Z2668,Z2668⟩,⟨Z3645,Z7087,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4220,Z7375,(R u65 Z126 65)⟩,⟨Z1346,Z5274,Z1346,Z1346⟩,⟨(R u44 Z2150 44),Z5640,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2970,Z6378,Z2970,Z2970⟩⟩,⟨⟨(R u1 Z408 1),Z4381,(R Z7709 u28 28),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z5738,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6596,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z776,Z4580,Z776,Z776⟩,⟨Z1750,Z5449,Z1750,Z1750⟩,⟨(R u49 Z2526 49),(R Z5851 u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,Z6857,Z3434,Z3434⟩⟩,⟨⟨(R u24 Z1107 24),(R Z5194 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1905 109),Z5537,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6092,Z2734,Z2734⟩,⟨Z3735,Z7149,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R Z7242 u28 28),(R u65 Z27 65)⟩,⟨Z1160,Z5219,Z1160,Z1160⟩,⟨Z1968,(R Z5564 u103 103),Z1968,Z1968⟩,⟨Z2787,Z6162,Z2787,Z2787⟩⟩,⟨⟨(R u14 Z256 14),(R Z4257 u84 84),Z7529,(R u14 Z256 14)⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨(R Z2237 u108 108),Z5675,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3015,Z6434,Z3015,Z3015⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4462,Z7773,(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1552 u78 78),(R Z5389 u84 84),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2396 45),Z5781,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3237,Z6676,Z3237,Z3237⟩⟩,⟨⟨Z926,(R Z4632 u103 103),Z926,Z926⟩,⟨(R Z1813 u103 103),(R Z5473 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),Z5976,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3505,Z6955,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R Z7309 u28 28),(R u1 Z45 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5239 u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1996,Z5587,Z1996,Z1996⟩,⟨(R Z2839 u103 103),Z6218,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z317,(R Z4295 u84 84),(R Z7578 u28 28),Z317⟩,⟨Z1411,(R Z5321 u84 84),Z1411,Z1411⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5701,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3038,(R Z6522 u28 28),Z3038,Z3038⟩⟩,⟨⟨Z556,Z4518,Z556,Z556⟩,⟨(R u93 Z1591 93),(R Z5411 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z5809,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 (R Z3311 u120 120) 128),Z6754,(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨Z980,(R Z4664 u106 106),Z980,Z980⟩,⟨Z1830,(R Z5492 u106 106),Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z6016,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3616,Z7029,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3946 u106 106),(R Z7348 u28 28),(R u1 Z92 1)⟩,⟨Z1317,Z5259,Z1317,Z1317⟩,⟨(R (R Z2077 u103 103) u120 120),Z5622,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2927 113),Z6280,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4344 u106 106),Z7621,(R u72 Z380 72)⟩,⟨(R u93 Z1485 93),(R Z5342 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z5724,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3066 44),Z6562,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u14 Z688 14),Z4548,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5435 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R Z5831 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3341,(R Z6830 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z1005,Z4702,Z1005,Z1005⟩,⟨Z1857,Z5522,Z1857,Z1857⟩,⟨(R Z2678 u84 84),Z6062,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3672,Z7092,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4227 u106 106),(R Z7490 u28 28),(R u65 Z130 65)⟩,⟨Z1350,Z5280,Z1350,Z1350⟩,⟨Z2189,Z5646,Z2189,Z2189⟩,⟨Z2985,Z6386,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z440 65),Z4388,(R Z7720 u28 28),(R u65 Z440 65)⟩,⟨(R u29 Z1501 29),(R Z5370 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5744,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6612,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4590 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1760 u106 106),Z5454,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2530 49),Z5860,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3455,Z6876,Z3455,Z3455⟩⟩,⟨⟨Z1114,(R Z5199 u84 84),Z1114,Z1114⟩,⟨Z1924,(R Z5543 u103 103),Z1924,Z1924⟩,⟨(R u56 Z2749 56),Z6114,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3756,Z7182,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37185 ok37185)
