import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s29730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737553727979550) (lf 12348932176) (lf 57349)) (node (lf 4228243471) (lf 9150548917749667250206) (lf 4228243471) (lf 4228243471)) (node (lf 62127843418185) (lf 8265105225299742343240) (lf 62127843418185) (lf 62127843418185)) (node (lf 69827109511223) (lf 1130533264412213352) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 109960357789828) (lf 864786796906020910) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957911) (lf 1144052852273938472) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353229) (lf 698136016694919176) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 7231790286609372577804) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080563219) (lf 918844286085726280) (lf 2080563219) (lf 2080563219)) (node (lf 4362592311) (lf 9150404811357684154414) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 698140415546802196) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 738671708118220820) (lf 3424537) (lf 3424537))) (node (node (lf 125905692565637) (lf 1144050655733727352) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 9298239976024551850036) (lf 1646665) (lf 1646665)) (node (lf 132507057823949) (lf 1062940781927301158) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211601) (lf 7305658340891777351716) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 1116982328389730334) (lf 1107993268392165444) (lf 872488965)) (node (lf 7583686697) (lf 11543085096) (lf 7583686697) (lf 7583686697)) (node (lf 65426781003847) (lf 139651667968076) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775308983) (lf 140753998405750) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 13758734477) (lf 1144021519413788718) (lf 13758734477) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826975) (lf 1130533257969762312) (lf 1826975) (lf 1826975)) (node (lf 141304359002337) (lf 882806691430170636) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 819742003734659206) (lf 963882476215304259) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325175) (lf 9298077843139431333934) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 85222084165652) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 8560172037099036901396) (lf 3326245) (lf 3326245))) (node (node (lf 1035927981531652258) (lf 7895981169550786134046) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 139650191573046) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 129754721378412) (lf 1974385) (lf 1974385)) (node (lf 3260771) (lf 882795692287361060) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13221601413) (lf 112161125400616) (lf 129749754937424) (lf 13221601413)) (node (lf 16308920467) (lf 1008906378532012072) (lf 16308920467) (lf 16308920467)) (node (lf 794697) (lf 136354475212896) (lf 794697) (lf 794697)) (node (lf 8121147509) (lf 828752500516749320) (lf 8121147509) (lf 8121147509))) (node (node (lf 1171591) (lf 1144013269854871604) (lf 1171591) (lf 1171591)) (node (lf 1548459) (lf 9371846803936382615596) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 101165472776204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303419248833) (lf 675618014800035854) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 156136825651212) (lf 16107044931) (lf 156136825651212) (lf 156136825651212)) (node (lf 1614019) (lf 9298239972726016966702) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 1098963531296833558) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 8560027923010472411158) (lf 3359031) (lf 3359031))) (node (node (lf 3154485291) (lf 7896017198347805163550) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 7896107289032050409536) (lf 1679563) (lf 1679563)) (node (lf 17181843688) (lf 1062957274601717828) (lf 17181843688) (lf 17181843688)) (node (lf 3482023) (lf 9076843009546522525732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 918828892922937388) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 1135019264605519912) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 9298276023513268551766) (lf 2056415) (lf 2056415)) (node (lf 1121531563521933496) (lf 882780299124572168) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10134659219) (lf 1144014371850010678) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 8855446056262632734764) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 1107970729880502284) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 140749837549582) (lf 3383707) (lf 3383707))) (node (node (lf 303139) (lf 1135024762163740739) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 112162266251316) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1126029664986939562) (lf 1098968479434702884) (lf 1126029664986939562) (lf 1126029664986939562)) (node (lf 3178821) (lf 7305793441184017317910) (lf 3178821) (lf 3178821))) (node (node (lf 130303739125925) (lf 8855337962174994251806) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 9150548936441364922432) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104933028083) (lf 108862053924934) (lf 139104933028083) (lf 139104933028083)) (node (lf 3441021) (lf 1044926379995037734) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900806791725080606) (lf 127555697754216) (lf 77978150488493595035746308)) (node (lf 61026049810447) (lf 9150593953745941037086) (lf 61026049810447) (lf 61026049810447)) (node (lf 1513271052884082760) (lf 9371954905720602493000) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826975162455) (lf 129752774852716) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5033271307) (lf 918841538044854318) (lf 5033271307) (lf 5033271307)) (node (lf 101717107859607) (lf 8264925065921484406828) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523620447) (lf 747682759421771784) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529086) (lf 675616915288408076) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5838921751) (lf 13422362691) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 8265006131814288850990) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 1130494775867523092) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 7231871355800711905300) (lf 3473693) (lf 3473693))) (node (node (lf 1026919682161262724) (lf 783713199668396062) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 109963377180726) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057627309) (lf 1098969578946330662) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359067) (lf 747687705479266340) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 1135014319085289502) (lf 1153051260133146692) (lf 1409392645)) (node (lf 7583834157) (lf 900815587817930792) (lf 7583834157) (lf 7583834157)) (node (lf 122609976533143) (lf 9150593979034708475980) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310323415) (lf 6124985639985762959368) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 25840603750411) (lf 918833290969448500) (lf 25840603750411) (lf 25840603750411)) (node (lf 136902151184565) (lf 105564659515436) (lf 136902151184565) (lf 136902151184565)) (node (lf 17248821471) (lf 1130537656016338952) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969537) (lf 8560172032700990390284) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 963870386419851398) (lf 1117004865827602499) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581121) (lf 136351119769646) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 747682760361295894) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 1044916484390387732) (lf 3309863) (lf 3309863))) (node (node (lf 2751782949) (lf 9297933719155262193694) (lf 2751782949) (lf 2751782949)) (node (lf 7047028745) (lf 9298122883533751631926) (lf 7047028745) (lf 7047028745)) (node (lf 62129856913489) (lf 134152767889524) (lf 62129856913489) (lf 62129856913489)) (node (lf 3228009) (lf 891802891542118436) (lf 3228009) (lf 3228009)))) (node (node (node (lf 7231862348606289805445) (lf 123151745310760) (lf 9076861061328427384936) (lf 7231862348606289805445)) (node (lf 11363716799950764785700) (lf 963875879145439272) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 778333) (lf 138554572243056) (lf 778333) (lf 778333)) (node (lf 136905775554793) (lf 1153011673687425032) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10671480971) (lf 918834390481076278) (lf 10671480971) (lf 10671480971)) (node (lf 1564843) (lf 9150503889449974857772) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 891797947766325260) (lf 1876163) (lf 1876163)) (node (lf 9482761497348356702400) (lf 828752500919402510) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1288081174635470870) (lf 16644595832) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1613893) (lf 9372080992216517935150) (lf 1613893) (lf 1613893)) (node (lf 136905372803273) (lf 747687708499165220) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359035) (lf 828753600967917590) (lf 3359035) (lf 3359035))) (node (node (lf 15772000427) (lf 9371756724247253647390) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 112163071557696) (lf 1663115) (lf 1663115)) (node (lf 16443662547) (lf 1098986071620747332) (lf 16443662547) (lf 16443662547)) (node (lf 3342709) (lf 9076897052742051069988) (lf 3342709) (lf 3342709)))) (node (node (node (lf 10134610055) (lf 11543273516) (lf 10134610055) (lf 10134610055)) (node (lf 9002839869819446395028) (lf 16643981352) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 9298240000213807661152) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 891787498379329544) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (node (lf 499765) (lf 9298239971626505338924) (lf 499765) (lf 499765)) (node (lf 7047258149) (lf 738675560569667598) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 1044913185855504398) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 1117015863829921888) (lf 1351843) (lf 1351843)) (node (lf 12027664485213765386246) (lf 123157382692916) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68727060930637) (lf 140748495478820) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293509) (lf 891795194960723990) (lf 3293509) (lf 3293509))) (node (node (lf 130303739076749) (lf 112160789856286) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 9371954901322555981888) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104933028021) (lf 140754334302278) (lf 139104933028021) (lf 139104933028021)) (node (lf 3383707) (lf 140748629082150) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 10940039198) (lf 17181376622) (lf 1597573)) (node (lf 104465350082726) (lf 9298239963929923944478) (lf 104465350082726) (lf 104465350082726)) (node (lf 16309215443) (lf 9298276015816687157320) (lf 16309215443) (lf 16309215443)) (node (lf 140204444672243) (lf 1130538762238869612) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5167489035) (lf 1008901984982138926) (lf 5167489035) (lf 5167489035)) (node (lf 135802505322663) (lf 6715425585324827770924) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523603999) (lf 882790748243132424) (lf 8523603999) (lf 8523603999)) (node (lf 141304358953151) (lf 7231862344203410636812) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 84023517546408279781031942) (lf 1135017068199903304) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8523341871) (lf 109962840309806) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 882790749048438804) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 891813891221798932) (lf 3408159) (lf 3408159))) (node (node (lf 88858040197222780681601030) (lf 10603528222) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 9298059833138968330294) (lf 7047028807) (lf 7047028807)) (node (lf 139104127393965) (lf 140754334040102) (lf 139104127393965) (lf 139104127393965)) (node (lf 3318163) (lf 891813892295540772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 94568939094056) (lf 1098987168514834502) (lf 4630683653)) (node (lf 1369155863667130408) (lf 1008901980485435432) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1108007568553951382) (lf 9372062994310682837068) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968363734) (lf 666607519023661064) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1215997189164187654) (lf 963869287243235380) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 136352328261812) (lf 9150449846254446313516) (lf 136352328261812) (lf 136352328261812)) (node (lf 876645) (lf 140754333794312) (lf 876645) (lf 876645)) (node (lf 141304224751857) (lf 1062926485121794060) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 172041) (lf 1144026468625399884) (lf 172041) (lf 172041)) (node (lf 12953559225) (lf 8855401021365870575662) (lf 12953559225) (lf 12953559225)) (node (lf 1908841) (lf 882790749182656534) (lf 1908841) (lf 1908841)) (node (lf 3260715) (lf 9076861015148939018260) (lf 3260715) (lf 3260715))) (node (node (lf 7046766631) (lf 95668115193886) (lf 7046766631) (lf 7046766631)) (node (lf 128106595131529) (lf 9298167919530025418806) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194665) (lf 17181376667) (lf 7584194665) (lf 7584194665)) (node (lf 3244397) (lf 1153030367264423972) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617319431) (lf 139648916504616) (lf 2617319431) (lf 2617319431)) (node (lf 99517816152213) (lf 963880277192015912) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844770111562) (lf 139654889193596) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905775456441) (lf 8560036922513145774088) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745353871) (lf 963877534855512118) (lf 11745353871) (lf 11745353871)) (node (lf 1466523) (lf 136350985551916) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 1044920335097200652) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 8560027918612425900046) (lf 3219847) (lf 3219847))) (node (node (lf 14966579351) (lf 17046986878) (lf 14966579351) (lf 14966579351)) (node (lf 11953940559313576148996) (lf 105565196386356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425608) (lf 882795697320525860) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522875) (lf 9076545764274534137878) (lf 3522875) (lf 3522875))) (node (node (lf 3020251173) (lf 9150404802561591132190) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162629) (lf 9371864829330008408128) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007157) (lf 140750642962500) (lf 2007157) (lf 2007157)) (node (lf 3309943) (lf 1044936279760633894) (lf 3309943) (lf 3309943)))) (node (node (node (lf 13355901063) (lf 1080958479508570156) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258007) (lf 1080981565829988392) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321741) (lf 9372081019704308629600) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 74774173319176) (lf 2056427) (lf 2056427))) (node (node (lf 3556941829) (lf 1080969474624847936) (lf 3556941829) (lf 3556941829)) (node (lf 1024061) (lf 9372080991117006307372) (lf 1024061) (lf 1024061)) (node (lf 7852564549) (lf 1130511268139532302) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 9076861011850404134926) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1117024659922944112) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 139650057355316) (lf 14430052551) (lf 14430052551)) (node (lf 110016382146554406048989228) (lf 882796796832153638) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227975) (lf 1107967979624726550) (lf 3227975) (lf 3227975))) (node (node (lf 1062952877763674252) (lf 117658348077086) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14966907023) (lf 9150503904843137646664) (lf 14966907023) (lf 14966907023)) (node (lf 9298276040563618513076) (lf 138004547862608) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3539327) (lf 891820490707484740) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204363) (lf 963877533244899358) (lf 891820485741428804) (lf 1204363)) (node (lf 3154485289) (lf 9372080983420424912926) (lf 3154485289) (lf 3154485289)) (node (lf 1761367) (lf 123158993305676) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 135250333057134) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11610988683) (lf 1135002774548742190) (lf 11610988683) (lf 11610988683)) (node (lf 9076653869361651925158) (lf 9371756731943835041836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 137997836746760) (lf 1827031) (lf 1827031)) (node (lf 1153061709118423230) (lf 738667312084975628) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 100615985488007) (lf 13691543628) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575583) (lf 9371846805035894243374) (lf 12953575583) (lf 12953575583)) (node (lf 7449927751) (lf 85222083919892) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 1098979474081218580) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952352403462) (lf 6641602572536254922782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 9298077847537477845046) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574767) (lf 12349300816) (lf 69826572574767) (lf 69826572574767)) (node (lf 3514795) (lf 101166076510244) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 100066497314856) (lf 1062977062656868432) (lf 11074084997)) (node (lf 12148170899) (lf 12080021544) (lf 12148170899) (lf 12148170899)) (node (lf 8120967255) (lf 136353804124246) (lf 8120967255) (lf 8120967255)) (node (lf 9372063017957162926262) (lf 7231799291609604079624) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11745222795) (lf 1080962877555081268) (lf 11745222795) (lf 11745222795)) (node (lf 417835) (lf 7896107278036934131756) (lf 417835) (lf 417835)) (node (lf 843843) (lf 738675560435449868) (lf 843843) (lf 843843)) (node (lf 141304224686273) (lf 828743704826249230) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1269899) (lf 15033720928) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 9150593962542034059310) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 1044920335768289302) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244337) (lf 828752501456273430) (lf 3244337) (lf 3244337))) (node (node (lf 57727112224777) (lf 9150368773764572102686) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044945627757707400) (lf 9372062982216054931510) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140753663525096) (lf 107762542051396) (lf 140753663525096) (lf 140753663525096)) (node (lf 3244399) (lf 1098968476817162276) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4764852231) (lf 819749701120606252) (lf 4764852231) (lf 4764852231)) (node (lf 101716973625493) (lf 1144024264971190312) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056413) (lf 9371954913417183887446) (lf 2056413) (lf 2056413)) (node (lf 141303956185273) (lf 1044936277747367944) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1155209) (lf 1080963977066709046) (lf 1155209) (lf 1155209)) (node (lf 2056347) (lf 8855401020266358947884) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 85221547294732) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 747675608838094862) (lf 3326211) (lf 3326211))) (node (node (lf 15101075615) (lf 1080981569252753494) (lf 15101075615) (lf 15101075615)) (node (lf 125907840311429) (lf 109963242962996) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742795) (lf 1062939682415673380) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 1062950677196406806) (lf 3440961) (lf 3440961))) (node (node (lf 7315234829) (lf 9150449838557864919070) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947140) (lf 136352327729216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13724936103172250681444) (lf 1044943975603830854) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3219847) (lf 7305793449980110340134) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899282953) (lf 1144008874291871788) (lf 4899282953) (lf 4899282953)) (node (lf 11437512784544503578646) (lf 1135030259721961512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761933) (lf 9372081032898448162936) (lf 761933) (lf 761933)) (node (lf 114852565098911132447113276) (lf 1153051256106614792) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 98966046916740) (lf 1135012670153392192) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685058221) (lf 100067235512366) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 1044920335231418382) (lf 16443580645) (lf 16443580645)) (node (lf 3293455) (lf 1153003977911222292) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414891845003001860) (lf 1144046257687216240) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497927) (lf 8855446060660679245876) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127639757) (lf 91269867634726) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195211) (lf 1153051257046138902) (lf 3195211) (lf 3195211))) (node (node (lf 3154468903) (lf 138549069316126) (lf 3154468903) (lf 3154468903)) (node (lf 14899822734) (lf 131954818023496) (lf 14899822734) (lf 14899822734)) (node (lf 1135043461982748852) (lf 138005084799056) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 774708756708950046) (lf 140750643200068) (lf 774708756708950046) (lf 774708756708950046)))))) (node (node (node (node (node (lf 90117) (lf 810734798842003486) (lf 134152767570000) (lf 90117)) (node (lf 7449468943) (lf 9298122870339612098590) (lf 7449468943) (lf 7449468943)) (node (lf 62128917192781) (lf 8855401035659521736776) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528440148023) (lf 127553751597160) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1138699) (lf 900815587818102830) (lf 1138699) (lf 1138699)) (node (lf 135802102669491) (lf 7379481350381815316524) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553499295948) (lf 698139315229851656) (lf 138553499295948) (lf 138553499295948)) (node (lf 9445872513899808129212) (lf 666609716033650700) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2080563207) (lf 918844280247222339) (lf 2080563207) (lf 2080563207)) (node (lf 4362592303) (lf 9297978763947629002798) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 675621316220600340) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 8560027921910960783380) (lf 3375389) (lf 3375389))) (node (node (lf 810742502000967812) (lf 1144052854756982908) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 9372080995515052818484) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057823917) (lf 1130533259983028262) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244369) (lf 747687703466000420) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 1116979577060089886) (lf 140750642348100) (lf 1409359877)) (node (lf 7583834159) (lf 963864884028997672) (lf 7583834159) (lf 7583834159)) (node (lf 65426780905495) (lf 9150548943038434689100) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 140754334695542) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 112711552835717) (lf 819754099167117364) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115288719541) (lf 8855256905078282829868) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587295) (lf 85221278859272) (lf 17114587295) (lf 17114587295)) (node (lf 141304359002305) (lf 101164465651724) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 963857191810515078) (lf 1080976071694614604) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 117659421818926) (lf 12819226783) (lf 12819226783)) (node (lf 16577798375) (lf 140747891441684) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 891794095449096212) (lf 3162407) (lf 3162407))) (node (node (lf 1035923583015338118) (lf 8264916051025648255006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047094345) (lf 8265105215404137693238) (lf 7047094345) (lf 7047094345)) (node (lf 62129856946281) (lf 138004548485228) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309923) (lf 8560172045895129923620) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074183301) (lf 1335336) (lf 1108015258624950352) (lf 11074183301)) (node (lf 1482805) (lf 1116992771199516712) (lf 1482805) (lf 1482805)) (node (lf 991329) (lf 138553498501216) (lf 991329) (lf 991329)) (node (lf 8121147497) (lf 7231862342004387381256) (lf 8121147497) (lf 8121147497))) (node (node (lf 11745353871) (lf 1144021519816441908) (lf 11745353871) (lf 11745353871)) (node (lf 1548443) (lf 112161729380396) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 138001058463756) (lf 1892581) (lf 1892581)) (node (lf 9482770506747171700960) (lf 675618016813301774) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1302559) (lf 16107724912) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 9372026949020989390894) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 140747891458070) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408183) (lf 738672809643114518) (lf 3408183) (lf 3408183))) (node (node (lf 90068884478223274941366282) (lf 8264952079822667284510) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 8265042170506912530496) (lf 15772262603) (lf 15772262603)) (node (lf 140753663525096) (lf 1130533261996294212) (lf 140753663525096) (lf 140753663525096)) (node (lf 3195253) (lf 9076861023945032040484) (lf 3195253) (lf 3195253)))) (node (node (node (lf 10134560903) (lf 918828887084392492) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 14362001448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826971) (lf 9372062999808240975958) (lf 1826971) (lf 1826971)) (node (lf 1153058410315186360) (lf 8560172030501967134728) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 1144014369366499382) (lf 14161191059) (lf 14161191059)) (node (lf 532541) (lf 9150593961442522431532) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 1130538755796418572) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 882783597659455502) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 1144031964036055126) (lf 319523) (lf 319523)) (node (lf 1026932878448541828) (lf 8265060178308352278580) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941613) (lf 1130537657895387172) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 882787995705966614) (lf 3195205) (lf 3195205))) (node (node (lf 130303739125901) (lf 9150485867354883948574) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464516) (lf 9298122889031309770816) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136905641320629) (lf 138001997742150) (lf 136905641320629) (lf 136905641320629)) (node (lf 3506557) (lf 91266847735846) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 900827138461597726) (lf 140753059119208) (lf 1106053)) (node (lf 61026049777679) (lf 9298167906335885885470) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890756684) (lf 9150666034429723279432) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 69826975162423) (lf 138004547879020) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 2885804043) (lf 11678277678) (lf 2885804043) (lf 2885804043)) (node (lf 135802102669479) (lf 8855220876281263800364) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338079) (lf 1130494775062216712) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 1153003977374351372) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 30238650327059) (lf 13423370312) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228309023) (lf 9150449847353957941294) (lf 4228309023) (lf 4228309023)) (node (lf 9003074085041038983332) (lf 101165472841748) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490077) (lf 747678907372978196) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 864777994169024542) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 7896107283534492270646) (lf 5436416071) (lf 5436416071)) (node (lf 139104127590605) (lf 1130537658029604902) (lf 139104127590605) (lf 139104127590605)) (node (lf 3391835) (lf 9076545771971115532324) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 1144003926154002462) (lf 1044943972181082182) (lf 2483134469)) (node (lf 7583834153) (lf 918829986595848232) (lf 7583834153) (lf 7583834153)) (node (lf 135804116066455) (lf 9298167931624653324364) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323383) (lf 828743704423596040) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 25840603750407) (lf 12080930868) (lf 25840603750407) (lf 25840603750407)) (node (lf 1116998273120780468) (lf 7896071249239915102252) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17248821469) (lf 1107970729612066824) (lf 17248821469) (lf 17248821469)) (node (lf 141304358904033) (lf 1153029266142167052) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1543675913) (lf 1135019267223158860) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028284) (lf 138550143057966) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781927) (lf 1130494776001740822) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 1098959680724140052) (lf 3326247) (lf 3326247))) (node (node (lf 22542605918217) (lf 9371720695450234617886) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 9371909859828724056118) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584211049) (lf 138005085356148) (lf 7584211049) (lf 7584211049)) (node (lf 3309929) (lf 8560181053094384680996) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 131952334995496) (lf 1108015258624966764) (lf 1105927)) (node (lf 11363716799950764785684) (lf 1008911876090232872) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1007709) (lf 139654083887216) (lf 1007709) (lf 1007709)) (node (lf 136905775554745) (lf 828753600028393480) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222795) (lf 12215148598) (lf 11745222795) (lf 11745222795)) (node (lf 1564827) (lf 117659287601196) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 1130512367516958732) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 7231862345302922264590) (lf 3162371) (lf 3162371))) (node (node (lf 1288081174635470862) (lf 16912769148) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 11953940561512800755778) (lf 7896026217641687826484) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 9150666052579048063176) (lf 1130494776941264932) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391803) (lf 7231871356900223533078) (lf 3391803) (lf 3391803))) (node (node (lf 11745452171) (lf 7084369466302363254814) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 8265060184905422045248) (lf 15772246155) (lf 15772246155)) (node (lf 16577880275) (lf 1130537660042870852) (lf 16577880275) (lf 16577880275)) (node (lf 3162487) (lf 1153056755543883812) (lf 3162487) (lf 3162487)))) (node (node (node (lf 11208351879) (lf 963864889196724268) (lf 11208351879) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 16912449576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 9372026976508780085344) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 8560181037701221892104) (lf 2072827) (lf 2072827))) (node (node (lf 172051) (lf 13087801408) (lf 172051) (lf 172051)) (node (lf 8389107765) (lf 9372026947921477763116) (lf 8389107765) (lf 8389107765)) (node (lf 7852630117) (lf 747682759824424974) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 78072708202510) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 1117015865977405536) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 131953475846196) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68727060930605) (lf 140754334023716) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342661) (lf 8560181045397803286550) (lf 3342661) (lf 3342661))) (node (node (lf 846771849111306380) (lf 7896125284738862252062) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 9372026958916594040896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905641205941) (lf 127553751547984) (lf 136905641205941) (lf 136905641205941)) (node (lf 3408255) (lf 9076861025044543668262) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204359) (lf 10603749406) (lf 140753864425588) (lf 1204359)) (node (lf 96218677297294) (lf 9372026940224896368670) (lf 96218677297294) (lf 96218677297294)) (node (lf 14430134419) (lf 9372062992111659581512) (lf 14430134419) (lf 14430134419)) (node (lf 136905775538391) (lf 140753327317100) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5167489029) (lf 1008913530592428078) (lf 5167489029) (lf 5167489029)) (node (lf 135802505322647) (lf 98967589650476) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321431) (lf 1130511267736879112) (lf 15101321431) (lf 15101321431)) (node (lf 1153061709118619870) (lf 7305649320498383061004) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 100615985488019) (lf 1135017065582231619) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341855) (lf 7896107279136445759534) (lf 8523341855) (lf 8523341855)) (node (lf 7047274567) (lf 1130511268542185492) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 101165002522644) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120685952419553314) (lf 1008893184392364062) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4899528713) (lf 9371846809433940754486) (lf 4899528713) (lf 4899528713)) (node (lf 9298240007368016167116) (lf 107764488822852) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3375457) (lf 101166076264484) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 95668450738216) (lf 1107994367903793222) (lf 4630814725)) (node (lf 1466419) (lf 1080959575597105192) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 9372081008709192351820) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372063017957968363702) (lf 1153002877594271752) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1215997190170861578) (lf 963877534721294388) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 516157) (lf 9371810775139363586092) (lf 516157) (lf 516157)) (node (lf 942181) (lf 698139315498287116) (lf 942181) (lf 942181)) (node (lf 141304224751841) (lf 1098955282677628940) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 153933104447496) (lf 14362632278) (lf 153933104447496) (lf 153933104447496)) (node (lf 17248559293) (lf 9150548926545760272430) (lf 17248559293) (lf 17248559293)) (node (lf 66528037642281) (lf 1130511268676403222) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 140747421368340) (lf 3457325) (lf 3457325))) (node (node (lf 57727112241161) (lf 7895990176750040891422) (lf 57727112241161) (lf 57727112241161)) (node (lf 127556839325892) (lf 9371954895824997842998) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584194641) (lf 17181925560) (lf 7584194641) (lf 7584194641)) (node (lf 3309933) (lf 1044925280483409956) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4764803079) (lf 783720904101576748) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573461) (lf 1008916274136809512) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827037) (lf 8855446079352376918102) (lf 1827037) (lf 1827037)) (node (lf 141303956283625) (lf 1153012773199069192) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9597722761) (lf 1008906378532012067) (lf 9597722761) (lf 9597722761)) (node (lf 2056371) (lf 138550008840236) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 1130531059214909452) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 738668411596603406) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140077751713934) (lf 17046683715) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940561512599404548) (lf 7896071253637961613364) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621465800) (lf 1130511269615927332) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3350935) (lf 1153012774138593302) (lf 3350935) (lf 3350935))) (node (node (lf 24741897609229) (lf 105563719991326) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 117660629778496) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867123) (lf 140754334285892) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342711) (lf 1062950678270148646) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13356032135) (lf 1116987276527599660) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 1117010363385823272) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 9298276037806919712880) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 1107960283043332104) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 1116998268757737507) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953559221) (lf 98967723868206) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 1130512367651176462) (lf 7852564517) (lf 7852564517)) (node (lf 3162383) (lf 140747018715150) (lf 3162383) (lf 3162383))) (node (node (lf 29140078370853) (lf 1117024662070427760) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 8265105214304626065460) (lf 15503794375) (lf 15503794375)) (node (lf 139104396091627) (lf 1130511269750145062) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260743) (lf 140747555340310) (lf 3260743) (lf 3260743))) (node (node (lf 8707709974640019669132) (lf 123155906297886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14899822790) (lf 9298077857433082495048) (lf 14899822790) (lf 14899822790)) (node (lf 1135043461982863540) (lf 10402775120) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 100066497421366) (lf 107764488208452) (lf 100066497421366) (lf 100066497421366))))) (node (node (node (node (lf 1335443) (lf 1008895937332641822) (lf 1153030369411907652) (lf 1335443)) (node (lf 4362461229) (lf 783720896249823272) (lf 4362461229) (lf 4362461229)) (node (lf 7986667591) (lf 131955086458956) (lf 7986667591) (lf 7986667591)) (node (lf 140204444672183) (lf 17181139054) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 13758472331) (lf 1135002771931029550) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925142) (lf 7527091331768779194412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587351) (lf 1044920334828765192) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443547838) (lf 9076536751577721241612) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 118208171532423) (lf 13690830915) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114341567) (lf 112161863598126) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 137998642053140) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 140749837598740) (lf 3195173) (lf 3195173))) (node (node (lf 100617059360903) (lf 7084324430306089467934) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 117659958689846) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 16845832272) (lf 69826438324271) (lf 69826438324271)) (node (lf 3162467) (lf 1107986674409717796) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221568645) (lf 105564055535656) (lf 127550731649104) (lf 13221568645)) (node (lf 16308936883) (lf 1008905279020367912) (lf 16308936883) (lf 16308936883)) (node (lf 794711) (lf 138552827412566) (lf 794711) (lf 794711)) (node (lf 9372058511608756486326) (lf 675614716265152520) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1171595) (lf 1116991674574110772) (lf 1171595) (lf 1171595)) (node (lf 11585104751533025017898) (lf 8855337969871575646252) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 843811) (lf 1130493675819008012) (lf 843811) (lf 843811)) (node (lf 141304224555201) (lf 666610815545278478) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 156134677839884) (lf 15033172035) (lf 156134677839884) (lf 156134677839884)) (node (lf 581699) (lf 9298167915131978907694) (lf 581699) (lf 581699)) (node (lf 108807751456828358694338600) (lf 1130531059885998102) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375413) (lf 7231862349700968775702) (lf 3375413) (lf 3375413))) (node (node (lf 7046766601) (lf 9297942726354516951070) (lf 7046766601) (lf 7046766601)) (node (lf 127556839325832) (lf 9372080996614564446262) (lf 127556839325832) (lf 127556839325832)) (node (lf 140753663525096) (lf 138001863278660) (lf 140753663525096) (lf 140753663525096)) (node (lf 3285391) (lf 1107975676206120996) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 864785697394393132) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025317) (lf 13690830888) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810587) (lf 9150666042126304673878) (lf 1810587) (lf 1810587)) (node (lf 1153058410315284712) (lf 1062950676256882696) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9530605704) (lf 1080971125167358006) (lf 9530605704) (lf 9530605704)) (node (lf 9224227824150015983770) (lf 9150548925446248644652) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 137998105427980) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 1153012773601722382) (lf 3350935) (lf 3350935))) (node (node (lf 1843393) (lf 1080981571400237142) (lf 1843393) (lf 1843393)) (node (lf 1026932878649893058) (lf 8265042163909842763828) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449960491) (lf 1130533259848810532) (lf 7449960491) (lf 7449960491)) (node (lf 3506497) (lf 101165136986134) (lf 3506497) (lf 3506497))) (node (node (lf 59926403915789) (lf 7527172388865490616350) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 138551351017536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13724936103172250681396) (lf 1130531063107223622) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3375485) (lf 882796791798988838) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9740205152082650513412) (lf 810743601377476654) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11437512780695877238806) (lf 1144037459110920232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1024093) (lf 129752774959212) (lf 1024093) (lf 1024093)) (node (lf 141304224719085) (lf 140746616061960) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 98966046916740) (lf 1144019866924613667) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091061) (lf 7896026214343152943150) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 1130531059349127182) (lf 15638241477) (lf 15638241477)) (node (lf 3326223) (lf 828752501322055700) (lf 3326223) (lf 3326223))) (node (node (lf 88255274414894044026257412) (lf 1144046259834699888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503909063) (lf 9150593965840568942644) (lf 15503909063) (lf 15503909063)) (node (lf 139104127639725) (lf 137999850012710) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457357) (lf 1153055655092715542) (lf 3457357) (lf 3457357))) (node (node (lf 3154468879) (lf 139648580960286) (lf 3154468879) (lf 3154468879)) (node (lf 14899789966) (lf 136352864600136) (lf 14899789966) (lf 14899789966)) (node (lf 2023543) (lf 138005219033168) (lf 2023543) (lf 2023543)) (node (lf 783715955963707422) (lf 108863999836230) (lf 783715955963707422) (lf 783715955963707422)))))) (node (node (node (node (node (lf 286725) (lf 819744752982736926) (lf 135252279214160) (lf 286725)) (node (lf 25841409253391) (lf 9371909846634584522782) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 9298122893429356281928) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826975260759) (lf 138004279443560) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1006739467) (lf 918829992434565166) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091751) (lf 7527055302971760164908) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 738675560167014408) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 6051207673089068548108) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3691241495) (lf 918844288233209928) (lf 3691241495) (lf 3691241495)) (node (lf 4362592287) (lf 105564793733166) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 1130493676355878932) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 1153011674492731412) (lf 3391773) (lf 3391773))) (node (node (lf 1026919682631049378) (lf 1144052856904466556) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4899528773) (lf 105565330604086) (lf 4899528773) (lf 4899528773)) (node (lf 139104396091597) (lf 91269867880486) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293521) (lf 8560036937906308562980) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2483101701) (lf 1134996726899245086) (lf 9076843027138708570180) (lf 2483101701)) (node (lf 4362444841) (lf 1008900880973791272) (lf 4362444841) (lf 4362444841)) (node (lf 118211661586583) (lf 9371909871923351961676) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421687) (lf 630578719991365640) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 918828891447050372) (lf 864790095440904244) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136901614297269) (lf 9297978762848117375020) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 137997836992520) (lf 1843297) (lf 1843297)) (node (lf 141304358969585) (lf 140749837533196) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 963870386419851410) (lf 1117004865827602467) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325167) (lf 123156980039726) (lf 17114325167) (lf 17114325167)) (node (lf 15638257863) (lf 140754333892628) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 8560181044298291658772) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981061849222) (lf 8855211861385427648542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416009) (lf 8855401025763917086774) (lf 5436416009) (lf 5436416009)) (node (lf 62129856946257) (lf 12349300846) (lf 62129856946257) (lf 62129856946257)) (node (lf 3178857) (lf 882795694300626980) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221666949) (lf 123151745089571) (lf 17180770384) (lf 13221666949)) (node (lf 64324987297813) (lf 900825483422728232) (lf 64324987297813) (lf 64324987297813)) (node (lf 991305) (lf 139653010145376) (lf 991305) (lf 991305)) (node (lf 8121131113) (lf 738665111048454152) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302671) (lf 864791194952532022) (lf 1302671) (lf 1302671)) (node (lf 2056381) (lf 8265060173910305767468) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 882790748511567884) (lf 1925349) (lf 1925349)) (node (lf 9482770506747171569856) (lf 1153003977508569102) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1288063580368977934) (lf 16644333688) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1663171) (lf 9298276001523035996206) (lf 1663171) (lf 1663171)) (node (lf 132506789388489) (lf 140747555692566) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424567) (lf 9076536757075279380502) (lf 3424567) (lf 3424567))) (node (node (lf 11745468587) (lf 8855247890182446678046) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 8855337980866691924032) (lf 13758980235) (lf 13758980235)) (node (lf 7986913395) (lf 107762542297156) (lf 7986913395) (lf 7986913395)) (node (lf 3277173) (lf 1153051257985663012) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11208302727) (lf 918841537910636588) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 15033172008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728715) (lf 9372081014206750490710) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 882780301137838088) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 1144021519950659638) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 9298167914032467279916) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 140747891376140) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 8560172033800502018062) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 1144031966183538774) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 9150503893848021368884) (lf 1630279) (lf 1630279)) (node (lf 68726792478797) (lf 1107975678689460260) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227973) (lf 8560172038198548529174) (lf 3227973) (lf 3227973))) (node (node (lf 103915460010125) (lf 9298059819944828796958) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 9371909865326282195008) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104664576181) (lf 1130537660177088582) (lf 139104664576181) (lf 139104664576181)) (node (lf 3539325) (lf 1098969576328790054) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 918821190502998046) (lf 1108015263054217324) (lf 1204357)) (node (lf 96218744414351) (lf 9371954882630858309662) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890756680) (lf 9298239987019668127816) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826975031351) (lf 1130537662727225452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7453250302387237781643) (lf 11677491246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669463) (lf 9150368781461153497132) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523604055) (lf 101165472743432) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 6125057699778824273932) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 47832446984211) (lf 963880277192015907) (lf 47832446984211) (lf 47832446984211)) (node (lf 8523341879) (lf 9371810776238875213870) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 101165002874900) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 1153012774004375572) (lf 3522845) (lf 3522845))) (node (node (lf 30239724216359) (lf 900806791724859422) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590573) (lf 1130538757541249062) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490139) (lf 1153012775078117412) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 1144001175226966046) (lf 1062958370958999622) (lf 4630618117)) (node (lf 11216124835161132335144) (lf 11677319208) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1108007568553951430) (lf 9371954907919625748556) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310192311) (lf 7231790284410349322248) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9961448981879698046982) (lf 12080144436) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 136351858475188) (lf 8265006130714777223212) (lf 136351858475188) (lf 136351858475188)) (node (lf 140752589668572) (lf 1130538755527983112) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358904001) (lf 891789697402585100) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 188437) (lf 1144026466477916236) (lf 188437) (lf 188437)) (node (lf 12953575609) (lf 139649654702126) (lf 12953575609) (lf 12953575609)) (node (lf 15503777959) (lf 101165472858134) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 140747421122580) (lf 3375401) (lf 3375401))) (node (node (lf 57727112241189) (lf 7084333437505344225310) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 8855446061760190873654) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211025) (lf 135252279517302) (lf 7584211025) (lf 7584211025)) (node (lf 3342697) (lf 9002902910864219226148) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1006706695) (lf 136350381572136) (lf 9076897092324469669996) (lf 1006706695)) (node (lf 11363716799950764670996) (lf 918844280247222312) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 778315) (lf 138555109113976) (lf 778315) (lf 778315)) (node (lf 141303956300009) (lf 7231871349203642138632) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10671480967) (lf 12214362166) (lf 10671480967) (lf 10671480967)) (node (lf 2056383) (lf 123156845821996) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 85221547048972) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 7305649321597894688782) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613777367054) (lf 16912449603) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11953832472922519257092) (lf 8264961099116549947444) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117024664621465828) (lf 101166076878884) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440955) (lf 747680006884605974) (lf 3440955) (lf 3440955))) (node (node (lf 15772016811) (lf 7379517371482252951582) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 1107993270875504708) (lf 16577880243) (lf 16577880243)) (node (lf 3252619) (lf 882806693175001126) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 1008900880973791267) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424645268) (lf 17046683688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 9298276029010826690656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 1153030365385375752) (lf 2089211) (lf 2089211))) (node (node (lf 3556941843) (lf 963875879145463872) (lf 3556941843) (lf 3556941843)) (node (lf 499757) (lf 9298276000423524368428) (lf 499757) (lf 499757)) (node (lf 7315693637) (lf 1130494775464869902) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 1098956382189256718) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 1135030262339436640) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 136351522422836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722466349) (lf 101166211096614) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162439) (lf 1153030366324899862) (lf 3162439) (lf 3162439))) (node (node (lf 1062952877763674276) (lf 8265060166213724373022) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097415308) (lf 9372062987713613070400) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104664461493) (lf 138004279394384) (lf 139104664461493) (lf 139104664461493)) (node (lf 3441023) (lf 1153051258119880742) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335431) (lf 13087522846) (lf 891820483728162884) (lf 1335431)) (node (lf 104465350082702) (lf 9298275992726942973982) (lf 104465350082702) (lf 104465350082702)) (node (lf 16309182611) (lf 9372081006510169096264) (lf 16309182611) (lf 16309182611)) (node (lf 136905775538359) (lf 140754334613612) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5167751181) (lf 1080959579020197934) (lf 5167751181) (lf 5167751181)) (node (lf 135801968320663) (lf 8264952087519248678956) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 1130512367248523272) (lf 1843423) (lf 1843423)) (node (lf 1153061709118619838) (lf 738667310071709708) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 118208171532435) (lf 1144024264971190339) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575607) (lf 8855337970971087274030) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 891797948303196180) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 1044936278552674324) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 1116979577059868702) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 8265060179407863906358) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298240007368016167084) (lf 138001864130628) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408225) (lf 1044936279626416164) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 107214061027368) (lf 140750776565830) (lf 9463472261)) (node (lf 3691421747) (lf 1144009971319816232) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553853078) (lf 123159664394326) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957968232630) (lf 6124994647185017716744) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1215997190170861574) (lf 1008905279020367907) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 499763) (lf 7527172396562072010796) (lf 499763) (lf 499763)) (node (lf 827459) (lf 1130484879725854732) (lf 827459) (lf 827459)) (node (lf 141304224751809) (lf 140746884251660) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1302683) (lf 14362001475) (lf 1302683) (lf 1302683)) (node (lf 17248559289) (lf 9298122879135705120814) (lf 17248559289) (lf 17248559289)) (node (lf 108807751488355205487820872) (lf 1130512368188047382) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178801) (lf 1153055654958497812) (lf 3178801) (lf 3178801))) (node (node (lf 2751766537) (lf 8264925058224903012382) (lf 2751766537) (lf 2751766537)) (node (lf 110514207752328) (lf 9150666024534118629430) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584161873) (lf 891820488761327684) (lf 7584161873) (lf 7584161873)) (node (lf 3342701) (lf 1062939679261327396) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1543626759) (lf 878297596391964716) (lf 1543626759) (lf 1543626759)) (node (lf 103916265447589) (lf 1080973869248479272) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810643) (lf 9150593984532266614870) (lf 1810643) (lf 1810643)) (node (lf 141303956283577) (lf 882806691161735176) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1171597) (lf 1008906383028650038) (lf 1171597) (lf 1171597)) (node (lf 1400987) (lf 139649520484396) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 1062934733606715404) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 9076536752677232869390) (lf 3293443) (lf 3293443))) (node (node (lf 1581215) (lf 17047249022) (lf 1581215) (lf 1581215)) (node (lf 125907840344261) (lf 8265006135112823734324) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117024664621449416) (lf 1044925283906158628) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375425) (lf 882806692101259286) (lf 3375425) (lf 3375425))) (node (node (lf 3020201997) (lf 7896071241543333707806) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162573) (lf 123158187999296) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727597867061) (lf 108862053679174) (lf 68727597867061) (lf 68727597867061)) (node (lf 3449251) (lf 1107986674543935526) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7305658333200028598407) (lf 1135001675037114412) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11437260579116744491030) (lf 1080987063388209192) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 794717) (lf 9372063014101892137072) (lf 794717) (lf 794717)) (node (lf 14020088513050675216444) (lf 140746615816200) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10000416900) (lf 1116998271643877440) (lf 10000416900) (lf 10000416900)) (node (lf 12953559213) (lf 7896017207143898185774) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 85221681266702) (lf 6778560549) (lf 6778560549)) (node (lf 3211535) (lf 828744804740546580) (lf 3211535) (lf 3211535))) (node (node (lf 88253503491431971867082756) (lf 1135039058432458864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512007) (lf 9150548929844295155764) (lf 13490512007) (lf 13490512007)) (node (lf 132507057873101) (lf 891803996086911014) (lf 132507057873101) (lf 132507057873101)) (node (lf 3293511) (lf 1153049058022850582) (lf 3293511) (lf 3293511))) (node (node (lf 1062952877763625100) (lf 131951999451166) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122059348295822) (lf 117661166649416) (lf 122059348295822) (lf 122059348295822)) (node (lf 1117027414004498612) (lf 16845226064) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 136350381572163) (lf 1044942878038360132) (lf 136350381572163) (lf 136350381572163))))) (node (node (node (node (lf 7158066364012550996100) (lf 1080953531370700830) (lf 1044942872669454404) (lf 7158066364012550996100)) (node (lf 7583686701) (lf 900814488306286632) (lf 7583686701) (lf 7583686701)) (node (lf 5839052823) (lf 136353133035596) (lf 5839052823) (lf 5839052823)) (node (lf 136905775440087) (lf 1130538762775740532) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11610988677) (lf 1135014320159031342) (lf 11610988677) (lf 11610988677)) (node (lf 9076626847213796245654) (lf 100067101294636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038111) (lf 1130531058946473992) (lf 14967038111) (lf 14967038111)) (node (lf 141304359002361) (lf 1153011673955860492) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 118209782210711) (lf 13691805772) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 8265060175009817395246) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 1062934734143586324) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 7305793440084505690132) (lf 3227941) (lf 3227941))) (node (node (lf 127005875364007) (lf 7379472335485979164702) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028805) (lf 123157516910646) (lf 7047028805) (lf 7047028805)) (node (lf 69826438291503) (lf 127555698122856) (lf 69826438291503) (lf 69826438291503)) (node (lf 3195235) (lf 140749837729828) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10000375941) (lf 109955994943523) (lf 1099005860212703312) (lf 10000375941)) (node (lf 12282388627) (lf 900819985864507432) (lf 12282388627) (lf 12282388627)) (node (lf 712777) (lf 139652339056726) (lf 712777) (lf 712777)) (node (lf 2039929) (lf 675614718278418440) (lf 2039929) (lf 2039929))) (node (node (lf 10671480967) (lf 1135006073083625524) (lf 10671480967) (lf 10671480967)) (node (lf 1564861) (lf 9150485875051465343020) (lf 1564861) (lf 1564861)) (node (lf 942187) (lf 747682759690207244) (lf 942187) (lf 942187)) (node (lf 141303956250849) (lf 6051207674188580175886) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 156136825323532) (lf 15033983072) (lf 156136825323532) (lf 156136825323532)) (node (lf 614467) (lf 9371954891426951331886) (lf 614467) (lf 614467)) (node (lf 108807751488355205487591464) (lf 1062934734277804054) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391797) (lf 7305649325995941199894) (lf 3391797) (lf 3391797))) (node (node (lf 10920940888539839889416) (lf 9371729702649489375262) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 127556839309448) (lf 7527172407557188288576) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175169768) (lf 1044942876092203076) (lf 16175169768) (lf 16175169768)) (node (lf 3309935) (lf 140748494864420) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4764917767) (lf 900814488306475052) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025301) (lf 1008918473160097832) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827027) (lf 9298239994716249522262) (lf 1827027) (lf 1827027)) (node (lf 9445854497302812360888) (lf 140749837500424) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1204243) (lf 1116992774085738550) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 9298122878036193493036) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1098963530625744908) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 882806691564388366) (lf 3514795) (lf 3514795))) (node (node (lf 15033958558) (lf 1117010366271782998) (lf 15033958558) (lf 15033958558)) (node (lf 918844288368394372) (lf 9298059832039456702516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726091) (lf 90170356252708) (lf 15906726091) (lf 15906726091)) (node (lf 3522881) (lf 1107986673470193686) (lf 3522881) (lf 3522881))) (node (node (lf 90673421238057828838834188) (lf 109961766567966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 139650862661696) (lf 130305886871749) (lf 130305886871749)) (node (lf 13724918087124272316468) (lf 1062958374113345606) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3391869) (lf 8560172046994641551398) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13490004103) (lf 819750800632234030) (lf 13490004103) (lf 13490004103)) (node (lf 11437512784544503480342) (lf 1117024657037197352) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305037) (lf 698134917183275016) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131228) (lf 6051171644292049518604) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12080816260) (lf 1144019869408149568) (lf 12080816260) (lf 12080816260)) (node (lf 16980091053) (lf 8264961095818015064110) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 1062934733740933134) (lf 15638241445) (lf 15638241445)) (node (lf 3227927) (lf 7231862348601457147924) (lf 3227927) (lf 3227927))) (node (node (lf 99517413499013) (lf 1135043456478969976) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036103) (lf 9298167918430513791028) (lf 14430036103) (lf 14430036103)) (node (lf 130307900154029) (lf 1044926383417786406) (lf 130307900154029) (lf 130307900154029)) (node (lf 3490125) (lf 828753601907441700) (lf 3490125) (lf 3490125))) (node (node (lf 3154436111) (lf 8265105202209998159902) (lf 3154436111) (lf 3154436111)) (node (lf 122059348295822) (lf 138551887888456) (lf 122059348295822) (lf 122059348295822)) (node (lf 69827109511271) (lf 17181925456) (lf 69827109511271) (lf 69827109511271)) (node (lf 783713201077731358) (lf 140750777417798) (lf 783713201077731358) (lf 783713201077731358)))))) (node (node (node (node (node (lf 548869) (lf 864780749256523806) (lf 17181376592) (lf 548869)) (node (lf 61026049810471) (lf 8855446048566051340318) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473473078755400) (lf 9150593976835685220424) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826975260727) (lf 140754334580840) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 2885787659) (lf 918829986596020270) (lf 2885787659) (lf 2885787659)) (node (lf 105015777091735) (lf 7895990184446622285868) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338135) (lf 1130493675550572552) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 828744804203675660) (lf 2089087) (lf 2089087))) (node (node (lf 5838725143) (lf 13422362659) (lf 5838725143) (lf 5838725143)) (node (lf 8523358271) (lf 7896071250339426730030) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 747682760227078164) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 828753600833699860) (lf 3440925) (lf 3440925))) (node (node (lf 1026915284114751620) (lf 774706000279437342) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 7896071254737473241142) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091565) (lf 137999850258470) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211609) (lf 8707610890496253411364) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630585349) (lf 1134993975838007326) (lf 9076861041537218084932) (lf 4630585349)) (node (lf 7583670313) (lf 1080958476085461032) (lf 7583670313) (lf 7583670313)) (node (lf 135804116164759) (lf 8855446073854818779212) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805995245751) (lf 7231763262812585050120) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1171471) (lf 900818892459933748) (lf 1171471) (lf 1171471)) (node (lf 136902151184567) (lf 9371765739143089799212) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457348688) (lf 1098963530357309448) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358969569) (lf 882782498147827724) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 963870385950048390) (lf 1117004868713644108) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325151) (lf 131953073193006) (lf 17114325151) (lf 17114325151)) (node (lf 15638257831) (lf 738675561106538518) (lf 15638257831) (lf 15638257831)) (node (lf 3227943) (lf 1153030366190682132) (lf 3227943) (lf 3227943))) (node (node (lf 8486322024707295297670) (lf 9150359766565317345310) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 9150548930943806783542) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211053) (lf 16845832302) (lf 7584211053) (lf 7584211053)) (node (lf 3211625) (lf 9076680879959936892964) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221798021) (lf 123156241842216) (lf 1062977062791118952) (lf 13221798021)) (node (lf 11363464594523139899412) (lf 12885426216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1549304248956272712) (lf 136355548954736) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 141303956300021) (lf 8560027915313891016712) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1433743) (lf 900827140072210486) (lf 1433743) (lf 1433743)) (node (lf 1564851) (lf 8855355984270085161004) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 1130511268005314572) (lf 1990885) (lf 1990885)) (node (lf 9482770506746634698944) (lf 6125057700878335901710) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1288081172555022350) (lf 16643981379) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1728707) (lf 9372062977818008420398) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 140754333909014) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506487) (lf 1153011674626949142) (lf 3506487) (lf 3506487))) (node (node (lf 11611234443) (lf 9297969747952281223198) (lf 11611234443) (lf 11611234443)) (node (lf 1925323) (lf 9150485886046581620800) (lf 1925323) (lf 1925323)) (node (lf 16577896691) (lf 138001863524420) (lf 16577896691) (lf 16577896691)) (node (lf 3309941) (lf 1107975676206366756) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13355786375) (lf 11544059948) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 16107044904) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056403) (lf 9150666047623862812768) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 1153029265873731592) (lf 1024123) (lf 1024123))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 9371954890327439704108) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 140754333827084) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 891790796914212878) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 1117015860944044067) (lf 417827) (lf 417827)) (node (lf 12027736550504451858498) (lf 117659824472116) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 68726792478765) (lf 1130538757407031332) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260741) (lf 1153029266813255702) (lf 3260741) (lf 3260741))) (node (node (lf 130304812884133) (lf 9371846796239801221150) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062962225558880396) (lf 8855446067257749012544) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104933028069) (lf 1130538759688732742) (lf 139104933028069) (lf 139104933028069)) (node (lf 3359103) (lf 1107976775717748774) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 918841536971112478) (lf 140753327554668) (lf 1335429)) (node (lf 855780147877691534) (lf 9150666011339979096094) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078755400) (lf 9372026963314640552008) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 113038991888536552793096246) (lf 1108015261108060268) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1155085) (lf 963877534318641198) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 9371729710346070769708) (lf 135801968418983) (lf 135801968418983)) (node (lf 6376054815) (lf 138001058430984) (lf 6376054815) (lf 6376054815)) (node (lf 115457101795695841518534718) (lf 828752500785184780) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 47832447049751) (lf 963880284506996808) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 7527172397661583638574) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 138001058529300) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 882806691967041556) (lf 3359007) (lf 3359007))) (node (node (lf 30239321546759) (lf 918821190502776862) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535120453641) (lf 8855337975369133785142) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497500845) (lf 140748629696550) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539291) (lf 882806693040783396) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483200005) (lf 1144021518340046878) (lf 108859033780294) (lf 2483200005)) (node (lf 1369155862459154472) (lf 963865983540641832) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 999917328870719638) (lf 9298276018015710412876) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805189939383) (lf 666607517010395144) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1215988393071165446) (lf 13087703092) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 136352328261814) (lf 8855301941074556616748) (lf 136352328261814) (lf 136352328261814)) (node (lf 843877) (lf 140747891343368) (lf 843877) (lf 843877)) (node (lf 141304358772929) (lf 1044912086343876620) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 188425) (lf 1144026463994478659) (lf 188425) (lf 188425)) (node (lf 17248559295) (lf 8265105211006091182126) (lf 17248559295) (lf 17248559295)) (node (lf 1108013067185733798) (lf 138001058545686) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3244331) (lf 1153049057888632852) (lf 3244331) (lf 3244331))) (node (node (lf 2751782921) (lf 7379481342685233922078) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147913) (lf 9150593966940080570422) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722695761) (lf 138005219573878) (lf 62129722695761) (lf 62129722695761)) (node (lf 3195245) (lf 9076689887159191650340) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1543577607) (lf 138549404860456) (lf 1543577607) (lf 1543577607)) (node (lf 101716973740197) (lf 13422362664) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007711) (lf 139654620758136) (lf 1007711) (lf 1007711)) (node (lf 141303956299961) (lf 747672310303211528) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11745222791) (lf 963870386754863158) (lf 11745222791) (lf 11745222791)) (node (lf 1466539) (lf 131952938975276) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 137998105182220) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 738668409583337486) (lf 3195139) (lf 3195139))) (node (node (lf 10671546511) (lf 17046683683) (lf 10671546511) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 9150404814656219037748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461640) (lf 138001058660388) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506491) (lf 747680008897871894) (lf 3506491) (lf 3506491))) (node (node (lf 1417261) (lf 8264961087021922041886) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 9150503900445091135552) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224480056519836713138) (lf 1130538759554515012) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277175) (lf 101166210482214) (lf 3277175) (lf 3277175)))) (node (node (node (lf 11208417415) (lf 1008900885470511148) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 1008923970718318632) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 9372063005305799114848) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 1044909887320621064) (lf 2056435) (lf 2056435))) (node (node (lf 434197) (lf 1080969471201902627) (lf 434197) (lf 434197)) (node (lf 8389107757) (lf 9372062976718496792620) (lf 8389107757) (lf 8389107757)) (node (lf 7315693605) (lf 882790748645785614) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 140747018469390) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 1144037461594194016) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 138550545711156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792233005) (lf 138001058676774) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211591) (lf 1044917583902015510) (lf 3211591) (lf 3211591))) (node (node (lf 1062944631225090188) (lf 9150503881753393463326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13624729743) (lf 112163608428616) (lf 13624729743) (lf 13624729743)) (node (lf 1135043461982863588) (lf 129752774836304) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3506559) (lf 140748629327910) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597575) (lf 963859941058854942) (lf 8560181070686570725444) (lf 1597575)) (node (lf 104465350049934) (lf 9372062969021915398174) (lf 104465350049934) (lf 104465350049934)) (node (lf 1089988771729391762) (lf 117661435084876) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140204444672231) (lf 134150821412974) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9887797121270128132100) (lf 1116988376039227438) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010591510958326464662) (lf 9297969755648862617644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114603743) (lf 85221278613512) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099733975230) (lf 8560027917512914272268) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118209782145171) (lf 1144024269602144328) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575599) (lf 9298059828740921819182) (lf 12953575599) (lf 12953575599)) (node (lf 7986864231) (lf 1130512368053829652) (lf 7986864231) (lf 7986864231)) (node (lf 3522847) (lf 1062950677062189076) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 6420241643651337650206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 9150503894947532996662) (lf 5436416069) (lf 5436416069)) (node (lf 9298226494919463764140) (lf 138001998348358) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3490145) (lf 1062950678135930916) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000343173) (lf 98966985670696) (lf 9076861042636729712710) (lf 10000343173)) (node (lf 12282405043) (lf 900818886352863272) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 131955757547606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 828744803935240200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10671480971) (lf 1008905283517022260) (lf 10671480971) (lf 10671480971)) (node (lf 516147) (lf 109962706092076) (lf 516147) (lf 516147)) (node (lf 942183) (lf 698140415009931276) (lf 942183) (lf 942183)) (node (lf 141304224686305) (lf 9076861010750892507148) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1269907) (lf 14362894422) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151800) (lf 8855446057362144362542) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108807751488355205487820840) (lf 137998776270870) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211569) (lf 6125057705276382412822) (lf 3211569) (lf 3211569))) (node (node (lf 7046766629) (lf 8855220868584682405918) (lf 7046766629) (lf 7046766629)) (node (lf 1044945627757707400) (lf 9298239977124063477814) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 141303419347177) (lf 1130512371275055172) (lf 141303419347177) (lf 141303419347177)) (node (lf 3162479) (lf 90167336108068) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2617368583) (lf 810742501865848876) (lf 2617368583) (lf 2617368583)) (node (lf 134702859493557) (lf 1135017065582231592) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810635) (lf 9298167937122211463254) (lf 1810635) (lf 1810635)) (node (lf 136905641238713) (lf 101164197216264) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1171593) (lf 1008906378532118582) (lf 1171593) (lf 1171593)) (node (lf 2056363) (lf 8265105209906579554348) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 1130533258238197772) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 1153011674090078222) (lf 3318163) (lf 3318163))) (node (node (lf 1843359) (lf 1008923977362178134) (lf 1843359) (lf 1843359)) (node (lf 112713432342661) (lf 9150449850652492824628) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449976939) (lf 1130531060825522212) (lf 7449976939) (lf 7449976939)) (node (lf 3408193) (lf 101165136740374) (lf 3408193) (lf 3408193))) (node (node (lf 7315234853) (lf 8855301933377975222302) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 131954281152576) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329300533) (lf 138001997496390) (lf 68727329300533) (lf 68727329300533)) (node (lf 3187075) (lf 140749837746214) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 1135001672419401772) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578662) (lf 1117015860944044072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8389369933) (lf 9372081028500401651824) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050138345532) (lf 9076861008551869251592) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12080816274) (lf 1116998268757762112) (lf 12080816274) (lf 12080816274)) (node (lf 16980123837) (lf 8264952088618760306734) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 137998239399950) (lf 15906709733) (lf 15906709733)) (node (lf 3244303) (lf 675621313334919188) (lf 3244303) (lf 3244303))) (node (node (lf 88255274378863047984037892) (lf 1135039060579942512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 9298122882434240004148) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057873069) (lf 1130512369261789222) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342663) (lf 9076861016248450646038) (lf 3342663) (lf 3342663))) (node (node (lf 1433647) (lf 136350046027806) (lf 1433647) (lf 1433647)) (node (lf 13557612686) (lf 123158724870216) (lf 13557612686) (lf 13557612686)) (node (lf 1135041812513980596) (lf 134150821412944) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 89620801191966) (lf 1107993272821661764) (lf 89620801191966) (lf 89620801191966))))) (node (node (node (node (lf 1089541) (lf 1080971123556745246) (lf 107759522152516) (lf 1089541)) (node (lf 4362461225) (lf 918828887084204072) (lf 4362461225) (lf 4362461225)) (node (lf 7986667543) (lf 138552156323916) (lf 7986667543) (lf 7986667543)) (node (lf 136905775440055) (lf 140754334679156) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 13758472325) (lf 1144009973803499566) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651826838) (lf 7896026213243641315372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2089183) (lf 1062934733338279944) (lf 2089183) (lf 2089183)) (node (lf 141304359002353) (lf 747674509326467084) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 118209782145159) (lf 963882481382768716) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292319) (lf 8855355985369596788782) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 1130533258775068692) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 882786896194338836) (lf 3309861) (lf 3309861))) (node (node (lf 819750800901554310) (lf 94568603549726) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899512329) (lf 131953610063926) (lf 4899512329) (lf 4899512329)) (node (lf 13503521126143666995246) (lf 138004280049768) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3228003) (lf 7305793448880598712356) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11074117765) (lf 109962102112296) (lf 1108013059601662032) (lf 11074117765)) (node (lf 16308953267) (lf 12214255656) (lf 16308953267) (lf 16308953267)) (node (lf 991319) (lf 131956428636256) (lf 991319) (lf 991319)) (node (lf 66528440393833) (lf 1153003977105915912) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745222791) (lf 1144013272338382900) (lf 11745222791) (lf 11745222791)) (node (lf 1548467) (lf 9298059827641410191404) (lf 1548467) (lf 1548467)) (node (lf 942115) (lf 1130494775330652172) (lf 942115) (lf 942115)) (node (lf 141303956250817) (lf 6124994650483552600078) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 156136825651220) (lf 16107462768) (lf 156136825651220) (lf 156136825651220)) (node (lf 680003) (lf 9150666020136072118318) (lf 680003) (lf 680003)) (node (lf 108807751488355205353373736) (lf 85222218383382) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424565) (lf 738672807629848598) (lf 3424565) (lf 3424565))) (node (node (lf 1400875) (lf 98966650126366) (lf 1400875) (lf 1400875)) (node (lf 12175328511995280900106) (lf 109964048269376) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 17181843692) (lf 1130531062973005892) (lf 17181843692) (lf 17181843692)) (node (lf 3342703) (lf 1044925280886259748) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4765048839) (lf 900827139401121836) (lf 4765048839) (lf 4765048839)) (node (lf 134702859460757) (lf 1080976068271767592) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827019) (lf 9372026971011221946454) (lf 1827019) (lf 1827019)) (node (lf 1153058410315284664) (lf 7305793433487435923464) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1543675923) (lf 1135007172595253302) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 9371909854331165917228) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 1130537656284774412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 101164599869454) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1135024764781297750) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 9371846808334429126708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726059) (lf 137999716040740) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 140749837615126) (lf 3547567) (lf 3547567))) (node (node (lf 95119232770189) (lf 7896107270340352737310) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629957) (lf 8855401031261475225664) (lf 130306960629957) (lf 130306960629957)) (node (lf 13724936103172250566708) (lf 1130533262130511942) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3416479) (lf 891803991053746214) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13490004101) (lf 878301994572759086) (lf 13490004101) (lf 13490004101)) (node (lf 101717107957927) (lf 1144050653250650152) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 1130480481410842632) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 639588118269378572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237015) (lf 918844280247222307) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8855256906177794457646) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 140754333843470) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 7305649324896429572116) (lf 3408153) (lf 3408153))) (node (node (lf 125906229502117) (lf 1135043458626453624) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 9371954894725486215220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091621) (lf 1130531060959739942) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178833) (lf 7231871364596804927524) (lf 3178833) (lf 3178833))) (node (node (lf 7449468967) (lf 8855401012569777553438) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 139651399532616) (lf 53331750395977) (lf 53331750395977)) (node (lf 69827109511255) (lf 1062977065811017832) (lf 69827109511255) (lf 69827109511255)) (node (lf 878297595452440606) (lf 127555697705040) (lf 878297595452440606) (lf 878297595452440606)))))))
set_option maxRecDepth 524288 in
private def p29730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e443bb872906da463c20c841d231a3e0a8b3cfb32316459a8dfc3ab0a9d1e763ec879d09811f463c887d0a37b05ac0d246d78dae1da28ddc7d70f9546e629283ab236f13ec2a851b5a3423e4a8c5cf93231606bc7c151b384ba17d28c5c52723153ef62928fbca3630eac2a551af851606928bbc12f22ed46ae0aa82ae9f7b13dc7de51a98a4244227decfbd0a9946962e3867b0bdd3ef62db8fbca31b18dc14a8f3ea2cf3ecc8b3918d1f0601448d286e90f221ca437287d90ec646a402881630a4a0d0c1bf91ab1f76147c8d6c19503fe3eda8d5c42b231146a61d58fa1234f0ce40138350a34b0d0c03d801f004e3e841d591a389f60d828c6c5252319468632c8fbca33f1c14388519d839a0b6a88bd1170ec5466e0139162a2cf459c7d9519982c614840cb51978a4e43528cac51d221146460fe8194a31f0cec0b18521032e0db413784190c6d459e8c48fa9231e3e0c029919122cd464e7d4852102c6014c7dd91850eea1db43c887d70e521b8c0cb807b04e645de098801f22ed464637587530eee44728c7c527231b3e4c8c5d0d5231304bc79f5187807a43d28c2c33b0a3a106c1b65183a2ba06528c0c5c50c1d45768ae872aa2ff09b47dc517d82623c028bdc35122f3425c3b751779e7e43d478051758ea61dda8b9c25d01f145c6005801301e945be3c88728a2db117c1f1516ba25a1d828b3d16700f545a629d90fd0f49001e0378f8300e23ea429080691d9e000c0008005000e07f48a6819502861cac3a9877706da106420d8125051a3eea8b3c0231e02038400f80f4a2cb07fc0ca5163867213c41a851618dd644163a9877706d50da619d8368886b0d0c1d69104886710cc22e8434a2bf171c28284dea0c30d04830514384e6450a8aec7530f5a14da8adc51d08460db28acc7910dd1455e0318080853f14a4033837e853b0a74163829ea2ab13e432b8550a2a701540428008a287058c8a151518072453e0338080a29b058c0fe8195015a452e39391498f9a1bda8a3c00d001604828a2c00b0245450e28a805b032d09b62e3864b0c6d09a613682bf04d14506334848906261a2c89fd05b029144f624c8371085942560399094a277127c3495139864a428a094c45908a60c8434b41258252004c09250cf8c36433a89bc169007e060a2fcc3c107e917ce2fc84c70be51cce3e08732a26b144c29d5133863a0a5a898c0e1024544ae8958ffea25f1d4c3d6512d8fae1db41b541db8a2614547ef417782c200ac0ed8176a2571914801463981c203e231ac635099e18e2894c16b034f14ac0d35127862e4292892c34108fa0d8a3a8c7f105761d7c3a847458faa1d12891c3410a120d8a890c6330c620a5421747c38fb21f0a88fc16d038e0072884c05322114476290836b86760daa3e2c7bb0f89446e11b82daa2331d74371471b80f61c6c88bc7d90dc944563d487398f9a1ce2889c53922230654887c75d0f491e163c88784a21b1f5c39a510ba1fa1dfa884c33b06d601ec3b687d70dc5441e0e2820ea20b00ec1b0510389be19bc2e5846ca2030b8c195434f86720d3a87fc33b06cd43f63eb876ca1f705840bb45c98cde172287cc33909ce0e641a745c98b9211b287bc4e7073a14ea87ac0e101e943ce25183270d3143c6336849b0c5a1a5a877c30b020a0522876c5490b8543ae177856f0ced43a63cb87990eb5439e18d86988d07120434150e5878e19c424f86990592158207ec66b0d021a0c2e384ff09bd03de07b800d01f9438e0b480390a0e096c0c450e1808a0d72368c0090da21b3a86fc4a70d1a43763f387928e031f5438050db864a1a6a86cc4fb06b5435e27e854ea1ab05ac14481a4a1a716ac287853ca1a313a40bb50cf86421a52866c60f096614ea865c4f90a99432611f82daa18f08dc14c50c5808a03e2861c0e1024d1a6e336869aa1830d040b4804700391f1e28083df06c51ede3eb87b68daf1b5c3e350bfa1221e9a85ec509008e0d7a85dc7910ed142463ec871a8e43090c15546db8db61c82046c13901191c3e848870ea17311f485bc3c107c942d623d847515c942a6854870e8dc31c3c3708793094d42ce33681a70a561a6a858c52b034942be0b581a6a15b038409050ab81a20852854c7e90f25429e26a85f0a14b071410a5093a126129a851c66d093e1a62850c16b0a5a069a84fc7650de31f3437847b18f9a1ec284ec5c70bdd426e23e83e4a13319ac34150978fb21d8a84ac52d0349424e3ee8794a1231fa43ed508f8ed21e4438f508d89020faa3c3c7630fb21e1a845c73f0faa1c1a34ac66d0d2942263b187d90f4d421e2ea82eb0ce942160e282108aab130c31945538aa6130c2aa50838dba1f8a840c08f0ac641ea836c2ed20d941fe3f387daa0f30ba483c507d82da05bc16d507b838a07c2831c66720c541e6333847b0baa19d283bd065065541d63ab87058fbe1c12839c2f903d51cf63ef873ca0e30d141a3846ca0df093c834506d88f615ac33b506b846e41a60e282f905b5419e23d813ea0cb1f743ab506388f619d2830c50506c11e6e38c875d8fae1c8a36fc6df0eb91b36366879b09811f763ef87dca0bf1d5482ec7e90e1d416e3f787158f321c523f3c7e90fcd416604781f0a0af0afc14c505585f207b2829c7e70fd21d5236ec6dd0e15414623a82e3027d413e24583050291) (ReplayFast.packedGroup 6 0x4447dc80dd22e547d601d83ad010147ce04280b0a3e300c41a851138362444a8f7c03b076547b68b98fb8a2cf14048b3506b863a41aa385c70b05761e643a751eb8a6a16ac7db51e98dd2479e06b83f6a3cb090c07c51df80ca1ee2888c7530e55434e0d8816321a607fc88851db87820fa28d9c0d70dd1444e0b181ff0b56444a8d7d10f0a7146b619a82aea34b00c487b908906a1468e887853aa16305ac14a90b0a313119421b516182d60a2c29581a0a19b0f041f947b982d61ee23dfc64b0f7d0d4619c84e706a1430e19d91a29f530ce41a84e4582c6065a0d3c06f02d60a540d347ad89fe4692374ce45000e06ec1d490c308321ba47d48f9322c246247c18515025e3cfc038842b1f76190c8d981311e021eb413790ad0286053c767914d000601ea3d6c51502c6065c39587530f5a1f4c8665189a25e46223b6c4b10a711ba600383a903760cec289805306da1dd43b687910fae1eac37190c50dd23ee2862c4e50c8a44d2861c0071c8a0ea40dd91af1f2645840978f3f00e244bc7c18515235a1cac3a987ad02623c0407090c3051a3eec32190f70a763e842728fb904ba4312897c16b225d46b6003851502c606ec8d651d5819600728d9c00703761bac3a987ad21a63eda8d7c0071c8a14c41dd800703760ea452751a3883a0db28d0c52d1f063edc8b2c16322c94586028916102d63e0a8bec25d066a0ac28b0c051009e3e0c79f912f8512425286fc51523213ece273850f0b5614e23dfc5c70a0a46ca3dcc52b235d1b6602290f487f71bac897853886c344bc37540079f663e4c8d0800707020d8472283fb00ce3ecc8db8f0123723e8419c85250db245840404361800e3ecc1b084fb073e3e821b0c3fb0686001c1c0839f1f420d848be43f187e211b237dc34300e210ac1bf44bd8b3e12f43074361808a0d82211c48921bd0fee7d98fa90676477c02583fb0c7a468c722806300ca3cfc7c185211f26194432b8fbb1f72107413985c50c1e476c3e743fba3be012c7d4833b1f66468c722806300ca018479f8f831d9e058c29086fb0a463edc7dd820b084609cc1fd46fba34639147d980071f520e042a884f71f6a477c0308ecf00ca3e0c0318f3f00963edc0fe852102c60cec8ea87b90f7e1f343a987710e4e1bec1b78199021e02d28eac5570b4e167a8d1d1df0016005c7d4800707023ecc1c491a31f411ebe3ec87ae87f747540cc43f787ee117c1fd51e389e217728f0c1430245477e7d4800707020e4c1c28e451f42477601d8080a3b71eec3b9836ea3b31f5c37951858f9a1ee23b4c1d909da0f5c8d846d9800e0e047d985530b42154427084f71f6a07641eb91850ed21e443d986d8a3af443411751d58e561d4c3bb836ea38f058c8e351b7806e02028dac59f0e561d4c3df518589f63e84270803106a53ef60fe81950e4e1f3437b80b1010a3ef28b0c0351d291d263f48749057506961c08080800f069400380671c8a01c48c447d18a4a4582003c1a500963ecc7d48f93000e018c0328f3f1f0646d4290863d0ca2195c7dd8fb9083a46142e282730fa146d60328f8300c23b3c0fe804b00c63cfc2908163067610741b6876f0eea1f643c887630e5206641378273055a3eec29191b71f4204b4780825d1f72458c0168fbd81b23a52003c1a51f523ef47c185211c8a3e4c00391b4a3a70be4135400780d23b3c02581af23221c8c3eb86e3000e01ea8c8c163035e46428dad1891c8946ae24a84aca2f7171c3184fbd9c8a01bc79f800b002604ac07a8f00852312bc1b541a5852239147d981a5236a3ef28bac16b2129456e8a580b0a2a7188414e4fbd8a4a0ebc8dc85530aa23e842d084e109ee0ce47da8081003e00d474a83d706a21da43c887b303b21b662b885571f6d06967d991b51f520a447228fb31f26069479f91971f063ef41d88fa101b23a5401686d89f7b069479f91971f060204290805f02c646ac06b826f1d9e07f47de41a5867601748ba83b11f42107406c8e95005a035c7678085034a3e0c290915303fa0db408091d30ee1069602e833b02d6149c0d281a3051607dc7dd91cf22b545d602e833b0102003c00f803b006e00d47d08f011d2a037c06b8ecf22a63e0c29381a50aa20a2c2708fbb22f6456a36cc52100be058c19d80d71d9e02140fe91d5055e0554090812501ba1064004836d22ea1b628eac52102c609bc14681991f761cac8ba9184a3a71f3437b80aca35746ac8a351538a42017c0b1833b010a07f48a986d90daa1b3c3a987910fb21ddc39486f506da066408780aca3a30d041b051cf816245243b851cd8a4615328e5c46508be10b28e4c0d71d9d471e0ca8231221b443439151b7876246da8b3c3410082459a3e8c7750fa2183a8e2c25d0561470e14682aea3830f041fc51b18aae15c28c9c25d01ed463e27d854ca31b0cec139915b233245be8b78774a3170d0c27b80410756459e1f0835ea2c313ec8d851058a320daa148cfb322ce462c1484fbd833244143954291a36a0a4225ac61109bd0a4625a8fbd22c10a3e147829105b545de2579108a2c33ea4029916122ee01ea8b0c4af22c112d67da84ed1f4246e47d484b50a4e148c8c98f82896b014c7da84eb1f721ba437587530eee46147dd85c709691ba603d812f0262007c7c98f3f1e02097431c44b5896a12bc37586e90ea6)) (q (ReplayFast.packedGroup 6 0x1dc41b584af0a3a3e9c74d917387a60d3a8b4c0591d1a3dfc8af8085015e0a4637a9149212e1dc4148834e8167455c00680630246050c093914d21a21f7c01a803b003e000c7668e931f3e02141e991690a4e068c0fb834d0ec2476405951699d9a3a4c042826f1f023e4402b81fd051a02b47d791490a3e45a28a6c06321a21f7c8ab803b210e000a879c7650f0616d420450d1a1a20fda878c0591f061dc48a481fd016943867d581b11f0143460019157001a00ec01a90d100c60dfc3f4850d0246049c0a1831f09420fe410b83c121c23b4473e8ecb1d8e0f4c0d88a4ca1c34384878915f1f12080c58750f1836207f47d18e9707a62c3a870ca4d21c2457a868c06321e64534868808506fe1fa428690f100ae048c093814304de02bc8a481fd22d31c9c0cc515f9d1a0f4c7bf515da1124412887d10f2209456e7c783d31d1d43468688fab07323e7a8a6ce9707323a428a5c3a3072e3e8a89dd10509ce00c4891c7a72243425c7d4511d879a1022889c05703fa14540ca4785881a1e143d5510589ce14e2879ced107323b2a878cf8507323dfa875c5130b6a0dac885840ca1cf0e8c76850e180ae07f40ca914b0169437e2da85ad1f7d436e7c190d9a2de3e8282bd057066d434e1e990f8a1a30e341c18fa2a12b42547c150c588ba11941fa50bd89f64742859cf830a4207f484a50b18fba1e42850c0b12296065284ac77722220652843c39707163e7a3ecc4530fb141b68ad8198a0c716d47d54fbd892a17e27ddc26f02493ee68c2859e9f6f0e8c1c58faa8fd314b41bf47df8a4a0dfa3ecc45707e91f5e29591208fab145488947cf8a2a434a3e6c04722451f060b590b28f770e4486247ad809a437a3b4c5a70ed11e8e02891908f430d048af479f80be46323ccc16121a11e5e33390ea8cf3199c33c417b82c205ea0bac16102e905e60b0817886970ce41a5434d86720d321a9c33906a506660b181988323058c0c8436d86760db20cac1630329064e0b181928d1319a4344468f8cd21a3a345c6690d151e46333906c8f1f199c84346758cce19d21b7c33b06dd19de33386768d1b19a4346478d873a47c23afc6470f591c5e3af87168e1b1d7c386474d8f321d323bec7990f2d1d4e3cc877c8dd71d4c37546d58f221b523bac7910ee91be63c886f88ef71f043bd473f8faa1cfa3a5c7df0e951cbe3ef872e8e9f1fa43a747418fd21d023c5c7bb0f9d1b4e3e686d28f071f343c143bf8fb20efa377c7d90ddd1b2e3eb86ca89831e8c26047898f4213023bcc79f098111463c784508e9f1e24228474d8f1a11423a5c78b08a10efe3bc83be85771d3c15d47318e9a0aea397c74b0575070e39881c28da71cbc0e140098da60022365c6cb00111b5636a80089f6b01648824fa180be466214fc343053d05de27781769f2719b489d4f8380be4472341c66b0d053c061a090e09d9f19b487347c786821f1a74ac34121b1039e09b80e68b9f19bc2e746938cda1a4a34bc66d0d2d1a663368698834705ac0d141a182d606820c4c169031106160b48184830f05a40c3419f82d6067a1aec34106b90d8e1a083628ac319c42b046818cd61a0233fc66b0cfd19f6335867c86ff0d0c1bf4417868e105a0c1c1690305054e09a81528d0b19ac34247d385e2418a1afc34106bd0d6e1a0835a8ec701bc8584723893e436a37dc5290df51bf603791968def0c8487846f38cda43ca25fc07321410d9e1a090bc84db016402f8ec6832f0b3c16482988007000c8f4418f8a260cec8b48366822329cc3318a710d7e2922001c26d0222000c8978f92800f47643b040039f06001c0d880070dd2000c1d68fa107023e0c28a8111234a43dc78087a501c21f5c39180070a2a058c374811100c60dc40c78123032e053c02b8ece80073e0c0038f93036246cc00385150dd204440318ecf00ae1bf420c842b1f7612fc3798fa104de0e7487b91a50f4e3c043ec90ad0ec6050c37b800322991bf67678057000e14541a186e90222018c1bf8fb509623edc0fe85ab236a468205bc0b7003912fe02b8e95000e14540b181fd097e460a379ce95000e14540b186e90de61bf40cb472b873a469237ec39d0e563e843a986fd0fa646047dc4fb58dd20444031834306fe3edc00385151d9e015c0d885ab22ba468279fc4b10b3d3a56374800709ca139c7dc86fd1f4109b608880070c8619147c98fbb1f7210ac294828d04d91bde08880e10dd200dc37b46f38a2a058c8d1819684a7094c16d418f84de1ba41d68fa10702001c1b88373031e190c3228f9322fe3eea0c7c0070a2a09bc374811100c6049c09280e102863c048f891a50ec206343eb86f3018a3b3c0c780b483eb090c07b41ef83de0b040fa47cb88ae0fe237ec505086912fe37480070b623ed4280843482231ba479f811100aa4722088c6e9097e019479f91e9025a3c048db8381075a044225fcf3f1f0646cc25f8ece8def458c8f646cf8b4614d225fc00703621ba402d851502c63ef2088c0071f42139c19c91e902d61ba47c9909504de3cfc8ef8fbb083e190c28880d91d2a035c0168ecf010a044408091eb0f4e1e943ec87d70d9e1f2c00484bf0c1d044679f86e923d2019c7c9812d1e02036474a803701ae3b3c042802d02d614b40d181f7212a09bc8ef8fbb083e02b437a86f70fb21f343b186fd22c6) (ReplayFast.packedGroup 6 0x46ec1368e851d363a6420f851109791e067c880b500ca14b40d181f700b60eb41c0800301b21e142cfcfa31d2e00b41e98fbf21be10243c0877f212e1edc1a784b1095e167a3c2c05b0702000c2da8f8f22b63bfc747429f8a7a0a7c3c247bd9e763a4402a91f28df3073426f4199a3b21be43d287bd03313b4e10a82cf03960074073845d08ca0fe2766d0890a793b1e20f860e9d271e9c29a4e8d88c611ac1fa46ef8406167a25dc4a102a506660cc84e7052314d428785111f32477c7e341999f4a143c2cf84b10a6a190c7c791df1f4d03763c690890a6902d605a8ec70006016c0cc8ecd07020a4425d8ed107620374765435388860d4a06ecf830ee21e0c20483d301b912ee1c0829103623e0c86d90fd04de1e9476b853d1d9218f48d642918b5a3b4a0ccc381075e0eb47688ecb0a2a06c42da91050f4e425c13680dd81b239f205ac003016a0a4402c805b0702037479b841d06d21dbc3b886ef22921e0c0cc83b101b23dfc746915f010a00b42048097043a02c20ccc05b07020a4405a8f850332021406c8e8c81bb0e0403180d91d1a021406e83b103323e1206ece8d00b23dfc8af802d01ba0d3425d916a83330164289836b0ee2452405882031f1102d6148805900b60e047c18777222214840fe81990ee2452405a81050522016402d83811f061ddc888852103fa1dc48a480b1010a3b5474980b48523016c1c0800305223e041d783ad1f0a03647bf85b522be3a3477fc409229609b262dc4ed010a00b40ec86f5812e427c1a743538876316a14fc43b14e10a46001805b1e060a441d88f9f07020a7c0fe80570de90a460fe805707023eac870906321420a4488991c70c7a1d7419487a50a7213947d68f910c860ac4157835304ba0a3477f812d23413c0e1c083af075a036402b8f030a2a06c42da9113210e1d7404287a5220a3a42781c1fd00ae3e8c74b86f5810a00b41e980b10dea476484b86ef0efe0d3c04b8409095e089c8434ebd894a0572749c1431f7606625e0c4f70a990a4687082911f552c4e1e890f8939b452c204490d87820f8a41ec25d0caa0ac23ecc7d9235514fe27185af0a69037619c808507a603743b0834c81bb476436580af01ba47821a9c05721663eba1a8d1130b6a443a148d1130b6a1d7429f420ba1fa3e0a059c47d07c5016e0598fb700b601943f4820b1d7a0d4c766420b800602cc7db805b00ca1fa41058081003e00ec01a8527034607dc148835306a1001e058800706990d4e20e8bf486a301547cf8e931f2202148a6915501623eb437a84f1212e0d4a148cf3d1e763a1402c808507a60a44058420b80b601943f48fb70166000c10580550102007c01d8035006e20f44868351025a3c0a1a8c51306d61dbc84b8350921b04b477e483d80aa3eac7cf8e931dfe0ce413683d3010a037c3b0876523b21b2c378890d107a025c0838219015909b601690d2841701943f48081007600d48c1405b939a016c8c08ecd1d8e02cc75e8fb700063e0c3b887831f82036473e8b1304da102413781090456082c0aa8bc096270f341e990e71d95273602d8fb70166000c4e6805916263cdc7e080d91d1a02147c380af22921dc420e83689f0f021402c833b0202041c48683690ede1dc436891490f0600b40588f7f044244748734b13939a01640598fb70a423e0c3bb91111f0e43c40828b129f0f3e0c3b8914900b207f405880851dab036474249cd80b646047c081fd01663cf402a80031f6e3e4406c8e93010a453405891d90efe10242d08fb10cb2154a14fc0d91d25082e10589df020a2e2a105c109020e273202dcfb70166000c1058ebd1d8e3b442da81b100b63b3420e8a5080b706c428a805b053e3b54769914303fe1f5439384b11f71082e7db80b30006082c06c91a100aa3f048708f8b1f0a3a3428980850b6a0dac3b891490f0602bc0588409020e08641e6915f07aa300c55c803b1f0e160c1af4f8b80aa42847c190f10eee04148888b1383fa0662105cfb70166000c033829f06fe14341058fc1232e000c7c590df1806170419a8bc1044a087c55c8b13038a084a7e0d1851e8646327c5cfc103623e2a7e0c41f1f81082e7a08f370362082a8c6ca51020e26328c2ca51021228f27c5c41f1f153d0e250831f02a51db60fe819484173d0479b8f4300ae082c2d481950e4e1d748c287a50eda167a8bfd18d016145361e683d31f3e439e01d84fb06bd43460429086a14314542908faaa10f07f48504fb78006421c7db90e723020e2c7665087a10e00ec836c06501013ede0019087016645348d28fb721a203648bf8085071613ec8e480551f0207f48d98faf04e641b28e4c5230ca215428d9c50d0a3e15443288faea29b000c8a691a5a10e468e01d914ea3433cdc02b8f3d1e8206c4859517b8a4619248bd519982d600728cbcf9503623df28c8c4af069d46368a48008a2f345e41b651839d0a3d0479e8f3b0a260164016916b21a5452e3c18764a10f421c03387df229514fe3d2853d8a7e12bc29e518180ce1f7a8bfc38b1d2545a62518152a29b0e2c7c850d187163cf2059c00300c6455c006801f007600d4868914d0246049c0a1826f016645a473e8ecb07a609b437e8ec884db09b476390db1f0614843b887770f0644442048221033145a602c90f122d21d8c29381a303ee02d437a9149212e))) (q (q (ReplayFast.packedGroup 6 0xfc06d4f77834641ac8de4f3180de4352130c0430a0e09840c44e9b80820d7273bc50506c53846274829e89631d5c19543fb8e7208ba041c513072a009427483fa800f412c7c4808320923ebc7088fc3000e13a42878e9a800f3ee47bb80071cee1eac8ac84b09de313a428785ab0dea0a7a75bc021009a01ea708c0832092412c7088eb722b21eac7d7904b010641242878f89220a14e481384e109ca011c826903720193ade7dc8f77000e39dc258c4b1009601440268feb1de2053c0038e7702623cc48068289215912c67d780071cee12c475b80211f1201ea7dccfaf000e39dc2588eb700423e24027807b201a3ee47e1808320921b9484b84b11d6e410c1369027008e001c73b904b1f123ebc0278f9909ca4134270903784b606227e5c509008e47427dcc0071cee013c7d784b11d6e412c04190491f1213a47cc90429f631eac7d5d15900f53e66010850f0b520fee1fd807a8963020c82480071cee12c41d390429f0f0f341a74e9b8a7238462d49042896338447c480071cee0354778804d00f60354778904b010641242878f890dc645643db87ab0b5612c429c4e11803e001c73b80251f86008c798812f1eee4034142c0e11f55020e0038e77050a40dc7cc904b050a40dc7c480831d363faa041cf87204e412c14290370a32001c73b80831f123844707806b1f623f0c01291089f63011c7bf4fa7808a41827c3d04b050a40dc28c80071cee3e240139108850b001c73b8285009e01447c38f76850b0a147d84f0389e60a7a142d043000e39dc7818285003e00940138fc3204e13f41d591d09e07001c1d28e76850b412c82185ad1f12001c73b807b0dca1b9c84b87831e060a1475b4f039e06010c0228fc31f82409a781c409079a0f4c81384fb1f4d0fc61f783f08eff146c8b2428581aa020e7c4904b000e39dc778804d0406403484f90a10eba43f48ec8fcb1fd6149c0588083010a3adc3bf903700e645d40d18285042a0714781803d014a0f3482185ad1f7201ec20487830dcd3c0e778900d000e39dc82590a10eba3f2c7f586fd1e054286806909f000e39dc0268f890dc601ec7d7c0071f5e39da84fc0071cee007c01280231f863cc484ac4fd20c709640c4477f8efe3ed27e5c51b0f453f261e68fc789ea0d3a7e0c4f522e53efe28c802122110f0e1e185609f7708dc14d4f8187023e02105c20b0dc53ee60038e7707020e6c813804121793ec67d88f309f6f44640ca4fad8a3244227c4cf891f5a41240038e77035e06d47f5900d1f861bf40218f039e063dda7d8c007026239da7d7c3a520853eb600381bb1ced3eae12c80f29f4f0eac1af4fa58a5a068a7c4c0071cee3e240da8fc29f330e3c8214f89800e39dc8068f89035e3faa7c4c0071cee06ec82484fd0dfa06247bb82591e0704ac79846ed8d961bb404b4ed18f06102255cc34f211214e225ec05721a10a7e01581d521f5063e2838188800f403425e818f1f86001c14f8feb04b244bc78140079f1216f40034351845e445429e429f897a3e641d68f8920922ae4768835083cb114c2184007897a3e641d69027031e3f0c01c81890a0e41347c490490c8a130c0c190430b6a2ae40338e111c1e0dc414f81b1201a3fac897917503463a647bb827f050a07dc0e28ef100aa0b6c0f280071d6d3e6625e8067031e3f0c7c8c03901013e2e17c907a9f1312f4033818f1f8600e41d78080957312f4033818f1f86069601c81a4897b40dc25e877f8716410a25ec77f097a40da511c4fd030d1dfe06b8ef0897b036475b8085097a412a37ad0910f4e14e20c7c0d72086288c7bb8f891de21bd40b8877f01b23adc0f781d5157240dc1c58f8b0762063a7c5c06323b9063e21d8443209213a40c74ab9875a110455b477f8efe015c02c8feb1f2240da3bfcab90efe3e2c824477f874616d4875840d206e1dfc3ae91131fd63e46897900c9f1700ec85e4a2381b2288a55cc381075a0ec481b90eb2091288e37a81711d6e07bc0ea8a232086468c07f9037086610741c58ab894473adc0ea817103de03fc37a83ad076240dc2199049083a06dc51146f5a04e00cc27a80d701b23bc48218eb7072e07541e980850de93e260db81a920923e1e7f586fd20193b461c083ad075e409c824904303623b427c0c4f521f6423c7d44f039e063dda7bfc52709fa3cf68de81a3031241ac0c34f3b8a120622781c12d1e611bc616481f080131bc40044eff8a12061a76bc03903053b5624c91c09da712642164ed18a2a034c75b85b51d090d46821902703620d447784ecb806647940bc43518a2a0d421f6c515036606521f3c3e708ae0fb274dc52100be07fc84a434d80620d3274cc52d018e068a74bc5890b793a4685b83c108a60fca742d15d04d9173620a85cd01cd39f602e90c2816b178426f405b87ee02d402d838100060ebc1d68ed11d96036473e83d321e609b205ac05b016a0ebc1fb47bd820a02ba003c085005a001a3c2c085000f0f4c00346ef862a0cda258c4b10ddd1e06280859f87c20d8a25ec0591f6a080c8e740b5816a0d941fb4291846e098a0ccc52b034502d61fb805b00fe1e0405a80650a5a068c8ba828504de44bc02d83ad0686000c1c090df03ee000c03280d902d63b4c2cf80d923be066431e86430c8a3f2c8be8fc8833306643de84e705221e9c3d290970f6e) (ReplayFast.packedGroup 6 0xb427381370a761cac3d38c83212e42448b1904d194e321412e804301f5496e2da8c969bef144428785b5192e466c6fb8e1924b31d7c70d52578a22190c29d525582fa07aa929c26d0eca1e0c1e983990811490606b83f890cb0ec48e843eb899a165a0bbc17705860b540f8886524aa37049298c9f0072490422d846b07d633546f783d31585494e0bb886524aa370400f8cd524ae35640219252a4af06d4826871f2176495c7e08deea4af0e6c6f752558076327c022925382623472922c393074a3752921c0ef1a15466688b807a98b70f5c62d4f998f6642ec1a7417785aa0b2c90f8176950b34c46c98a278512451a3dac289024105de43282c305aa07c47cc92412332169c3da8177190a2a1451391b51a91289e7cc87b502ee2a1416182d503e221948cc85a7248249145134a85990a491c0dd81a30a4e35520bbc7b51f3205dc92381b5036e068c2938c9a82ef2a1416182d503e221947cc91990aae49042d384ef02ee1c743d8857107aa1ce411781ff1af211ac2318fa507e52a163da82c305aa07c44328f992332169c9208cb918fa06d416182d503e2490c513924519791ed616182d503e221947cc919924821ed465c8a85036e06a4668913b19792a16277803b0b4e155c00f925321f51ed622d846b10ca00ec1f582c305aa07c47cc91990b4e155c92087b5150a13bc0bb92538e3a1ec49248570a49b080c1174a85807649346a847b58076169c3da8d5107ae2a1456381ff248a35223dac03b036e06a43da83d71b7a44ec6b847b5835213bc01b85a70aae007c2b88ac70f6a1b6c922817b01de341a8ccd24108d6116c66c8d5d24a6328c01d83eb1b8a0f5c50f81b703524662929ccd908d6116c0da81311a4201141f58dc5249b0f5c50f4f9990ca0b0c16a81f108d604dc22d8139218200e41f58f991b8a336465183d703b2287c0d781bb23333614701913b8a4e068a7ccc45b08d604e409b90c107d6219401c801f05860b540f885570b4e3e6463e9199197a068c286852719a206ec89d5199835e46627ccc5a703b23e641eb84ed0ed22a1456387b303fe42ec1a7924519120e6c6bc52458346149c2de4f9983b232449218d71034614b42938db51b7a014c1ca84e303763e646dc524383fe06bc50d51b583fe146c028822f221a06528ccc1ff0a3601448da819490cb0b0c16a81f1249a0b0c16a81f1026e0b2c09c9245248221948cc821102d600741a09249068233549218dc0a333490443281370272215492991991c1207fc6c0816b003a13440d1519990aa2194235813708c604e41ea8df307e607fc1a191991af1494e42a81370272335466c81ff197a05ac00e834124914906929924119a9494e0ea81d91ab14946231834307e9493609b8139249944b61c0912ca49f446403d524d830e05a4264801ca4970c141954865826e04e443088650039492692483d507a23312924cccd07ae36e2923d247035206d464452479a9206bc642524588d6116c1f4524387a637ba37ac1b70dea1e6242ac13702722154429801ca483075c65c513b827204dc8608cc50072010c63e8cb3074244ea0c2c25b030948fe04a81408aeb15d42c084dea47b0d1c1a1842ea47711cc83b8676a4731d143ac523782da05ac107523588ea437a919c11502360072918c4890cd211d43a5522f83960852916c341068a0f8a915c57f0ae6137a914c5e50bda137a913c4cf098617d285ec30d21794896232845f0861488e82e83130296029c1fe5189893246241fe522181820df41fb51858cce461210bc61909361a5a109c2170592084a90fc0c70429487635286191f25486e30c8722a43301b41bf52178d56484a8c2d1850ced485636f8450a4270c9434c51fd88fe47f2908c18b062e0842907c52b0341483620980e6a4170df42fc520985ee4262903c06b033d48168ba83f6a4071664900c31309221a328ffc503030d45960749164a3fb1aec84c51fb88ee19da3a8c6690c0208d43a8868aa3f30744123468f851201bc856414d8d1e416c0a651f7814e08528f9c49f1d9d47c6037819ea3db140c0c251eb8c361a5a8f4c72f0e8609d28f2c6fb07ed42f624490bc8f2f11dc3cb42498572074412451e1818e0fe28eec6b3239317a43405133879202ec0464583833644ca2bbc5830aee137a8c0c48d230146fe183868aa2b70bf48ad51a5813a46928d9c1c5018e0c9410a51ad8b321a328d2c0990039468e22f83e8a3430f948c6c50123a146163a687e2a18717ec07f829c8ea7124486143d98ea60f628c1c7450e25456e23f86b722b546062ff868aa2fb0bc423d85630ced45ae1bd84dea2cb1744133515f831a09da8aec0e904d1456e2c39098a29b162405081f0a23b031c893511584ba17ca887c311062626ba879c3130d1643c682d814aa1c3023c0b881eaa1bf03bc09f50db84d6435616781eca1a70b240f643db889a0f6a868c60d0d15430e18690bd8c021a2a85bc52703411bfe37f81328ea71d4c3f150b38a0e061237fc7050dfd42860f581c90b25060e0218182a13f03fc2fd829aa12b13f40c2504d89ea0a7a825c4fd0072061a824c3af2301410e27d91bea06f12bc0ca5027804a1c6c708500d8a2a13a47f5c5b50a7107d684881f49f87008c1cf8fa89f7300fc0c34fab8e520e047d54faf808642520fac1f502f13b2e27a8eca9f13)) (q (ReplayFast.packedGroup 6 0x2b604880d519a9024604780ad19fa04340488e0e821b1cd425c8c9f08d6116c04783e907020e6c1b38dc0812312e464f81af0972327c0568cfd011e05dc010805100f61b8c87e875d0dca058c235845b011e0fa409a806d00d2377469e833b0a423e841b6810f021a263c04886d08e6b12e464f8d590e6a37fc1d381b91c8a360402890269c8b02b467e808f00d605da39ac0ad19fa023c39a8e0f9b0201ac01547359ab21cd46e08e450972327c0d58e0e9c8b11ac22d808f07d20e0474a4e0f8972327c02884fb004211ac22d808f07d201ec37190fd1c1e0d7c00581769c1f0eac7c18ddc8e6b12e464f86cb80421cd225cc0ad19fa023c7d840ad88d6023c0568c9f08c6029c1fa806702ed02b6053846b011e118c056802b021701cc1fa40ad9b0206bc04780ad08d6116c1f48381074e0e6c6ff8e951b8102b6042804d1b02042c69e80211d6e1b8c0fe80ac82173604010804d02160e9475b86e50dc6425c87e8f831bba1b2c3ae8e4504de12e2365c4af0a2a147c6ff8e0f0df60eac8b98dc089731b8c87e8137026a3e0c6ee80710241042e0d78d80815b058c8ec875d032a064405684b902161b2a7e0c49102953ec603081769f4b452c1a74f3f89c606cc29c4cab99ca32ac6dc4e999be61dfc6bc4d3f825e34fa70dc47b05e219da70bd05f065538460398fa49ba311ac231802b1ba236d406d4df7871a43aa6e8c0c1005537360d781bb1af936d603383f48ea712443a9905b21dd32060158db5018232026e4c1ff23ae1dfa6dac0a701b5366630c842c9a7300cc27a8d392099363e02b90869b132c545148227150534e6847834e87f71a3c1fd871c9a630d0c1f94d158b6e1532015c02b194533366a481fd19d1328e235846307f132460fe88328057035c0154c8988d6118c63ec0d707e928ae06b820e90ab06bc8d447b7818e036a39bc07b0dca425c8bb834e805700ac64144098b5a102239ac39b1b1e34c2015c02b05aa0b2c7d28e990429146e1cf83a51b7107d60fa86e482eb124487940fb818e42ba015c137027205d463e8c971912215407d8ca303fe146c2d68a2b2182321401581d5045e1cdc39a90910f6e3cfc87d4a2b992e0e5c64840fb90aa05d46448c7d01f60b5409b82c3059604e41088ca303fe28ac86083ab03d632140ea8a829457325c63e846b08b60f9464883d3145521560ba8c89192e31f423582d5026e0b2c22d8139248e43041f28c9107a60844651834d83fe2c6a0bac0fb02ea06bc9238d6d1f5e341a0bac175197a01441a68ccd198a2152666c34d02ea32f402881370272430465c885599b2102e03d91190efd0d360ba83a5199905d61a68175074a35e20bac34d01f6149469c817709ee05d41d28df282eb014416182d5027204dc86081eb07020084165813503fe146c3bf82110e4a1c9c848878302ea16b48e3832902ba129468a840a82eb04e409b90c1000607540ba885501de011468c4d3982ee34e46c480510a3607fc231845b026a36642d085b7238e0ca4256815c9b330e046c9c4f70a9d36266bc839b1ae134e66f9839b1b890d3669c8021068604dc09c8d8902d200740218d9300a201ec37286e3212e1d743bf8df31b8a34841e9834c9b27362409c8137068605a400e80431a0f04c46834d89804236246bc8d711a9241346c7d08f1f813626010805100f61b9437190910eba1dfc6ae904d1b8934e607d817705aa04dc161813921820eac0f58d3900a2362269cc139026e430469c8d899af236146a485ad03aa2aec2db8d8e9a73008403d86e30eba04e409b90c10efe35740ea8a1c81f703ec6688c9b1bd635f47018051035e008409b81390b5a07fc3bf87270e521ce48ac822f00f607541cd8d55218236f2513ca271a71331601080271989359685385949ac306d46a64cb9804a008465c4d31836a4132693c39f072636d268ac3cd06b5339667283a1074e36e2672cc970732324207dc0fb07520e8c64b4cab9f624412041c0530105320e235846307e51ed602f87d48d1f06dc70840fb826e04e407d868f18fa32448608c85036e3bc4651468f83761a3c3da8cc5190614f42da8db8990700840dd87ab22b201ec097805300a2364c6988db5225e35c23dac1bb026e04e486087b5197213a40128c830f4e42440bc8243025e04c465b8cb3194f011431c4c838a7a16d466647b5990604e409b90c103761ed48ac87ab0a7a16d400147b5804204dc09a807b025e01446a68d270f6a3522641c1bb1c223bc484887a7190614f2347c1bb02ee04dc09c86450c861a3c8608cab194e33746b08ef11c2d32ae0dd8ce11aca3bc470c4ca7827204dc86081bb0ebe33946b48ef124b11a3e6e48dd10ebe373207dc17701f619143218ca703761a3a653cca7195e1d7c655468f82ee03ec6c4868f212e1e9c7d986430c8a34540bb4d89804e139c6a0d1210dc9345670c8e1b0ebe385a680c05306d903ee07d81bb1a021b948ac90970f5614f46fb90f69a0303ec0dd868f212e1e9c29e8fb3190716d46f9468f8376009c3c691630d1e33041368d988d1f01ec34780511b12464c683468f826a01ec097805319061a3c07b825d1a81320e68a912f1a0103ee2738c7d191a00b407d81b703623214644925b0f1a458c6418261194d496e3dc8cab0a22425c3d3925b0a6903ee07d85110a2a32ac3dc8c8881f7) (ReplayFast.packedGroup 6 0x425c3ae840b0f3e0f347e3834f199a40da3cfc191003e0d0c38d816905960b541078139014a073c0bb8ccd1065102e09c8d490f5a102c0bb47278f0208c4048918b0686007c38d8191009612bc3cf87271b723a64013924e8f3f04e46ae8dc5004a05dc03d81cf0dca029484b8fc88e4f04e42d6879f039e02941e687ad0efe3b4439347ad9a9235c401291991f8d1e7e6e48d4902ee35c23c0c7d103221e04015804b1992008403d86e30eba3a340358d750efe37823c0c2310f020084011879f197232cc7d78cc08f031e043cfc3650e6d1e0601583651d1a01a40358053032201ec37190fd00a621541b4841d1a511cde23584630dd303541fa440b879a1ed200fc00b04620b54165801f0a4e102c10a81a28817002c1f6c0d50055007e20583ed0322007a2cfc0c7041d007e005802b008235c46ba8389003e3eb46c2440b801600ac02083ed1a4e064400f805100f61b8c3ae90fd0efe3e0c6f043ed826208c4005802b012200f42928d0b0dce348a1f0c0ef02750e5606a83f8846301dc048839504620e048b38ce504620e54048838122ce36f41cd8dea84630644118859f1afa0f846ec840b0a420fb2205c2310b3e35f402883950122102c2578d5487c308c42cf8d7d00a20e541f08dbd004e064404881390dd2002c036840b19f201ec6aa86e50dc607a484b875d014a1db41e691908dd30d0c1188395026e04e43748d550e3f05a401f801c8dd30e542cf82311afa064402883e11b7a009c03d86e5212e13d47d4459f84620e5409a86e906861c6c2cf8d9d009e289a2cfc231072a0f846de86e906861c6c01f8d5509ea167a374c3e11b7a009c0c880910272376402986e91aaa07a401f80a5079a1cda374c3e11b7a13d4029859f804e06446a0807a88170f846de84f5004e064409c807b02ee1b940e790971f0e02921f0c0910a0201042cf4231872a01dc048813904620f8400f8027004a1e7c05281e90dd10f861ca8c8307c20d0c205871b008200f438f440b990608c43c08191026e04e420590c1000637cc6bc84e90e411e060c8804b00e601b46bc8cf5249e1eb2390c0510fa9102e03b8df30a1e16ac6bc805119550f860c8823109ce448c7d98df284630e540c8878107c2002c020803d007e102c2da871f09ce448c7d991050a7a357469085110c7a38646d2828b225207dc3c687650ed61ce436d823102f20ca4390471f826a34440958a8488170e541f0803d0f020644205807b00a2341a205c39507c200fc020819122b21eac205871f22b21eac0c8898e8e3f06448ac87ab2019102e6a88d4909ce16d428a853887c31e046418343072a0644048813702721c6c38f83cd07c231ec642807b0dca1b8c84b875d21f235446b881690f5a0074036840a990b04dc09c804b00a200740b48d4898f70e543c0871f19060d0c38d8191190a02441f083cd03221b948ac90970f5643e48068d708e3f320c1a1871b0f020e540c88139014a073c63d87990e3e4564642c07b00a2013406a8cea98f7024409c80a503d2073c1a1871b032235242da80511b9235723c0c3950122007c01380250f0212bc6a847b5839e02923cfc3e11b71102e09c8cef19d20f840f480a487db007c8844395832200ac3e88c7b00d632141ca8cbd1aea3efc6c24395832200ac63d806b0fa23214205806907da3314010802319920e5466c8cb30f6a139466087bf19b90fb6015804b032201ec371875d07da07fc01580691a7d102e015804b19a235f4701802108150e566688cb7197a33841ca879e990b32141ca838f1bd532166ec83a71ba931ee3e88e8c931f35f46c28fb31ae11f4603b802b00da036a39ad0930ced06460488735032237343e884af005601cc39a81910fa212bc0158dcd00d63a323e8c1bb036a35520c8c7350322320464d84af036e321239ac7351ba212be01f84ae8e6b064492385270e6a32343738cae8e6b064492381b51ac2149c6b486e789ee196468a46d78c5a0a8225cc6d723c512be28181e9030d0cee32891cc83230644105c0d900550646235846300c236d2085c03701e902b61528120812337bc056809101b23352056cc9f074a368409c809119aa082c02082d502160b0c0f680a5079a35640da80ad19fa0134012834118f601ec37286e30dce42443ae87390f060cec6ee84b9081e1c6c6c0876d03fa12bc0c88231045e05e411a82e1060207443a484750e06050238dc137027205ac039801c8973082c2d085b51bfe384c32c87d08677042c6ac8025036a02b467e804d00f61b8c87e8fb51c11082e0858d591b8213d4019845b08d60f8c0568cfd0122335409c833b193e0e6c026820b00f605dc37281cf212e029401e8fc31a390cee16a82c3027200d40f680a48417042c0da8d5882ef13d4019810d8e3643ea085c09119aa04dc09c8169007e042c6c0810d02ee430400e8dc10686377410580d3193e009c42a420b8122335409c803f08d604dc0bb816924a200720bbc17708d6118c1fa8061193e042c6c081771bba04340d7820b009601ec01191711a3905de0388d3d00ce04bc64f410d821a0e9464f410d821a0e040488cd5007e019c6ee838d070637fc6e08a230142439a086c09119aa00fc0b481370272430400e83431b820e0c6ee410b88d6118c086806b021504360488cd5007e05a4235813708c604e400e834307ea)))) (q (q (q (ReplayFast.packedGroup 6 0x3441095275821204144fe5273814e084a902d2050425135626a84cd0c6d49c627f8594a4bf05b40b582108b07066c2c180690425033e067925ea4df126c34d526da30609d2878d20106261244878526b84c649140c35269846e17ac2f18614a33b19c48ce526789ee1534266859484e319a4185905d0fce3f0413880a70e9206fc10a52658232044c00e526384ce4986132804321e9497e109922f03360072138c30d092232dc1388148a4bb174c366525b9672496621f8b2ea4a3104c236516b87f20fdc1e3916aa0df0c7c8374fb9a48a3ee4131524f8fb619da746c491062641743f38e8ca3d70c848f5524584c6141c133523f8bf610da91dc31f0531350611b8d40a41f1e9c29b470184ca140c6e641338e261c040994019803203d28fed1810fde1c5464151fb8fce32da344c3090fce1d043448748a3ef41943e951d98a5218ca8ebc37b07e5475618483111765473618d86ad066d45ce3869172a38f0c3c1888a0ca35f0c6c35690a2a0eb41d419551ad8f621ea2869d0d3066d46a633582f91ac207b422d825b0d09439e17c817d21cd468e293854ca33706ec0d78fd0a3330bc4833519586e60fda8c9c5410cc5464620886130bc637426e0c5771b82137a89fc313092244fc900518b846e0a5a8bcd05d20191f46178847b0fa145de0968e32a2e71f9433c5169a106419a8b2c54d2297148c34d512986e2448e24c83f2a2430b3c0f54db5893236d288cc0f504c5444e295806b034544262a685230d2943e62478313195e043c89f46ff85e21bfc83350f380c6049a875c74504f5439e01a81eaa1bf05fc4c750d5a41e1a52868c0650331430603291bca0b7416c68350ab870214ea853c61b144d427e2468d06a1270714843c323215541be310811d0535410e0828278a06f1114620502789323e1e1908f86a01b12448774fc988ee0f5433b4fc7a18a10ba7e1d20f097e067c03784329f7f0c9c35290a29f630c041954d5581d235523e0c4a3064e1f027d6c2e50ce93e1e316869a9aa3161c35889d08d1335443444f43814e051279fc54907753bfe2c481ee9de30dcc1da4db59b6a10ba768c37107691f063e08d5c9d97127c8e04eb78b0a1a0a74cc37107ed3a3665b909f02913a1625080d1238139160b78dbc9c3347dc7e04e1388a6468a066c67103920b6a05bc0cd016d383e23d86769aa30ae410382769923354464840cf819e4752704c137047241a2701c47b05e204fc84187d29bff17bc1324df380de068a6f7c5ef04cd37ae1828e171905378682f814a84a30be4167825103d51f060d387c100d60f7a6eec2cf058209926eccba3020e273a6e8c23b0b9d12e625c8cdc9b9b09941338043030d37162b58ac49b830f1c2b04dbd847200726aac5d104d518ae3158d549b6b11941f94da58422360410a4da1864a19b431586250df1367602083bc8df341f437c82da9b0b00fc5114d8180d646f26bec4c7098618da0f9c1f304d534c61a28d309ac30be46b04d799c2e43ba6bac065033d35c60e282f9003e41bc0f54d6982fa07ba6b0c1ed049f093c16d4d5d89460c9c34d4d598bba1f143c44d558c4a137a1e1c1c90785354630d87229a930c140a54d41863e0b6a69fc10f091e052269ec56923f5187e04791da8c2b137c30a819d053107ce16781f28c2b185430f84de9a5312641fc4d27838a07b2211c6690845348e24a8c8484fb0e1c13e4d218a2a3cfa68ec2e5247534561c9919484930b9c1244d1187323a12683c31123591b3e28786ce99fb0ba486f4cf9836e3bc2041c1b901051db602b876c8da7059436943bf867a0efa0e1c165038533d61768cc0996f124465b4caf861a32ba677c495238133ae24a8c8893a30bec4e8485585e2215241ac49f106933a623e91da830b141c0c24ce58a4a410a670c39f23353376018916299b306c48894ca38942328a39bc5050e6d1c6e1a1871a99ab011c77f4cd185ee47f2666c3b121cd1fa603987e899930c4c82e87e7092232dc0a485fb01fe10c2662c4710806129a660c479247d32f623c832b20ea48fa65cc36722ce07aa65bc3130d1532ce178847b0e0a1f7409f91650fa532be24690d09957125c190869699470c8c0688152993f1ab47674c9b893e0c9c062869b23ca0f7a648c6c92271323608e8f42991311f42564c8587f2115c2564c83891e041c0a44c818916129c3c9905d224e31ee053814a950b0f04240859107d1289e25183270d2d27462f4867e931f0be486a826490ab11ec0a048358c2e1a4a3e8c1410e1a1f9433b47b58b221a0a3d6c6e102951e7e1928694896b185c25a43df864e45a21eec3dd07be11b213ec513004e139c13e9135087e45e47d4427d804e448a13dc27d056e09ea3c0d0911d951cde02283628d9f138c367443589f610d2393c1070212274238fc13702721c7a371d1af0329007e00f8ca28a37139c1ce87d4803f007c28d86e300ce082a372c0a10b251b8e644801f0e6e320228dc0d51901102e01984f521f508c609b8139106620d400e401f803e49142358463046200ac03683f88463007c1c0809122ce146a00fc01f0e6e1e0200fc78101aa0d0c00f871b046201440268cea84630b2c1a1801f0e360b541078139026e1c9c00e8781046202448c58191081633bc6488d70881705a4118809123160d0c00f871b0322009c03d86e50dc6) (ReplayFast.packedGroup 6 0x47b489b83e680eb311418a81330cd60bdc19b818902aa30fc3da81bd01da0f8413f822100e90f86063933881db116c96a819080eb1ed418a82f7066e19ac0aa89b51122224c58e831309224c1c23c8b2f19fa03b4381905d0fce3f040a4868b014e03fc2fd807523120b3c70882a084ff055418a8c3f02664c6417b81890f6a06f419b866b141225ac4b48c290626124423c8cfd01da1c0c82e8c831f82052462a80a701fe01d40e28221167106f653d899314ba124423c8cfd0e0641743f38fc11a0e029c8528a30831330fc5328227159904ce61f818905ea04cc61f818905ea0b7415f831502aa0a9c99281bd14f6089c57341bd81e24cf411392b32685062661f8315256a06240aa827f10924a4c8458171216a4b8406392b1038a421463692f1031614cc381872d037a0f8403b808f01b542d62488d070fd61c14971508b84424b840e281eb25e2023c38183e090930ba450592b701de45a213fc1cf14f6264c424884514f200249588a3083134ad461f813381e2089c57290b5254a2b8a078c2e9144a29e4077933e81db0bdc3358171031200fc07692fb00160784119802b05b501d60f581ed01b2158c0c882db047a09fc03a91a481db0bdc07782e90cfe48242e8846f21160932055c23501de02ac04b81ab026502ae11a82e901de403494d8246812f0c4c082926c8013166417492010fd61fbc38287dd0e2a21548338d3d1f82021407880ed012e02ac0044e0f85e21c143ee88551c1e023c97f50b1a1621c429a0c23520861d049a352a7866e0bd49a092a72583087496053519a0e41fc69e534f89222bf468387eb0fde1c1438a934d1f820f0405383f8a68f1c0c39d9346a69b2e549a5c47919f94d2617480ef08f2460a9a3c2e901de33f4125846f0ba21a02936d26d2019081682e87410e9205141028274a53b4a744e7533fa0ce420c3c85325a67e4c945bf89c316fa2a5457b849108f615ac6839345a0fe19da992d33f26824cf49928ae71d1a4d0e85a929ea64b087459e8e8d26494d0659d821d15c94cf64d1933d14154cfe6358a0716f24b947468702a67b11ec9488790a67708d49845339838a0b6c13f820e9acb28ec6b28a24a66f2bdc4da8afd021e2cba6ecd2751bb14cd628385f0a667310c2ea8b68a663141c2fb532f9c4a04c47414189831e0624281867ea65b3c1c78a81ad1df54cae0b7801b002a048c15045e78b1a179c33f532986360bdc88484f909ee19fa087c2350616043a993c22713254c963ed8790a647264c0828a40a64306b4737531f863a4aca98eca7502e62b826b2ca7514ee29e42ea856b1ac942ce85991ed0cfd04ce1868491020a04cc0a4531b8c42048a95ac31525694c6617b92e7862a4b9a98bc2df04950df608e8ca280eb0df403a531185ca19da309c61326214c56208846ca627184c30e8576a62318742ba41f983f209d2881c52922054c3e80686010e264c363a29042a6170c2c1898bb2a6130704173872ea08708d48215307862647f26b2d00f1aca404a93ecdc518562b942b68c689b8b49f42b48dc4a4fb49f457047b585fa1ed2982c2fd05b54c0e2818592a603319c21f8c52a58b467c67e50e1846a0ba40e28a0b01de041496287030e760f848708246a5ff158c0f752fd81de0932398c0ef05d24bec123844b0e61422e8458cfc8e1708d438552fb85d203bc13cc27919f94be68408756a5630c5c17a92b0a0bf0c4c82f47cb88a61f2a97bc4150b9d4bd619180d1246d4bce337824105b54bc682e8e18a5cb0ba49728c6887c30ba41f0529d846a4a72977c2df25bd1a2611a8688a5db0dc41dd52eb85d634f2974d07519f94b9e35a92b5854e0cda949cc7125264ad2972c0ef20cd4b8e9518c42a53b03bc174847b253a419a344c6690c021a22970d2a716754b7e183832aa5bb1d543f39180a5b70c041838bb2a5b312d4968c48125a14b5e2478c58a5ab158c90452d38e821d2413a81bf0316083a968c58b0d07179c33e40b589021a0c34085790b1602d2967c52509bd4b36240858523b54b2e15f829aa14f1a748534cc1846a1c2c66047318e7e1cc2964c3210c364b1e3548696a0af0c54354861b20ad4b16185874120ba09d40a2818b014e083a961c3210c361aa434a52c195c64aa695492a29acb13fc6b252bf81de092a95ec1ed007e4aee27e8188a57300e40c452b7938641e450452b596fe41e463752b3a0ba3a341678e18a563071484087111c311bfe07786fea55f13f40f752ad8b4a19da955c56307cd4aa638687e520f14a9e23d8b39254b4a4483c52a388f633f26c0c5271b014a8638287571f614206178847b0e0a1f748404e198626386294fc70319f94a76383870d0e7e1f94123867702e2158c0f64d3f861634fa840c855210219da8c1c705027d3cee0238f3a84f31c1c39f8246821f043c24782792306052294dc73f0e254a6627c85f0a52f06fc3a45295862e0cda949c47b25231f8c36e8cfca2e711ec178917310a94a3e0f881ed007e063a946c1b7036a3962945c03f007a098a944c69f0de547ee80685dfa33e33d22edd1fb0ea912ce2ef84b30bb54a1e133804304c94a163519138a507124418981489f830c4c7e05281a4d600e41315037a06e2fda82fc32b20be403293fc7db0fa549f62b78c26a2bb17448ae527b89fa13e4134527986e23f1e24c8fc6a4ef)) (q (ReplayFast.packedGroup 6 0x13f42a386510c9a4d3c0ad856b0ad237148698441156937168698dc4a69f13dc328864d201d4d1e03281a2a6871fa43109174a68313dc2a185470ca219349a0934319d64d1a869c2f521a54d1e32686510a8e13f42a184f726824d0c9a3900f0ad64b94512934d814207ba9a3c5470a864d1a9a1c15b26864d1e52a844114e94d0e9a18569201d4d0e526844114b94d0632484f70c9a4cfc535516d88fa45b4256533f85ee19fa99ec6bb0d014aae3ca87050fba215470d808f25554ce68cc919f02914cde67e919f19054cb635a9208a3af17a48eb53298b0a1a7c33e40b58d3a02d2993c2f70d723ada97bc6a30ded48d6035913a837306e41fb427d80a609f26fbc0591bed179e17e85e685ab0ba491a424184824bda161c2d5003e158c16181f0a64b00940014c81862632028c2c2e52309488e24892228ea30c343a8473588e61cd28c1d1830ead4c8e2208bbea0eb0b8c83a530b836e06a47f052f3826e4bca31bc6370e21437e27c90de814b1884216401980320292980c43b08822fd234bc3070d2d4bfe25080c523814b962208a4e9cb30d0c0b58e5898c710ec63152e3888610ec56d52e184ca3e9c13152d985de19d2487c2ed0281231e48788c7122e43e44055075a0ea050296acfcd035e3952969c4890916121c50252c188c20fd295bd0830f2d4ace1828c82a54f01bc8985059996621541679058a2030c1488052a589320ff294ec7e907ed0fe6230846907f14a6e24c842ea52701c41bf49899312129a936c52d09bd304e2218441182506e6694837e835706e40d58fe0a4b717ac92d41f383e60d7292dc17f0a15370626f81c91b814926261837ea3af0bec342519b891246fa8c3c3c907e945a616382bd04c9457e0d481b51c9d42a60b490a8a1cb0c1c21150e188c211a41f94cf9874e33e26a0c1351a8132f61768cbca1b7323c0dd8d9ea1ab12648eb50b58912129a854c16d03d9422e2388bc8a0cf140c2cb4eb19f960f9a307c78b0c1d396629685749c33075c0ea8eb09bff06d472b4def98da16f26b2c4f909fa0992558c43b17a52a8621d8c3a83e7011c0f9489388a6224a4c5d19b131606c4725498ba33639624b4c48107c5234e07a926a8dc3069c216414789161b840a3435f86be003c26f475f813e00721f5c4c307d51a46419821b1061151624f85451542470231bc705028118965e78cf5156115162a28c9b131515162528aa10d5a15146ae815c8a8b0fdc35286ad0d3e127c69883f908d60f1c1e4919506ea0dc42a283af0b7a01fc33686910ebe234c0ae83df238643d4134454581b605741938d5d07be470c8c385450c6e171c6b282688a8b08dc31281bd12d20be42a28d9d014937863828cf48123492404848d382d2140c46985969b7b0be486d4d6589ba00fc052801d05f2077c97948d385f207840be88d298db14041ad4ae1857a09aa39dc03704d50f861f0873a954303144c5c4a50d5a05724c4d0a9029109561828de0849f095412741f385f2010402281f2930f0b3c160826a92d70dfc267841692d3137c2f7816904d1235e221844117f5234e6de82da8e8705a40b787429127115c1f94849888627da3a1c4dd099637fa39dc98b135a08644cd469785c20caa2b7c56f1a39112e2218bd887c30f844c4821b130d0f8610f8225132d06f613385c7037909fe21d8205888630e20ded2451bdd04ce21d844317c1043e82e81c5063a3862078c30f040902d641a849f016a15e487240b5816a4b6415e86968013002489c80f1147604cc5bc40f1801244e418d81bd01e2127c0aa86970bf609fc17a8337055a085c087427f8e76002489c849f02aa06f4078831b055a09fc17b92a684ff0c6c34b85fb0e860ab486a844b10920f8413f4849a1664ca407b80ef26590f8618792c117620f845724743855a264c5208a311aca0c2417b93408e77002489c849f02aa0c6c0de80f10d2e085c2fd810f821e088499b410f932629040878a6e837b002424f91eb0dee03c489c81bd0442496a398c30f1905112e99389a2837b29bc21f8a7681e3002489c8b37093e0554503830f14ea0c6c34b85fb01e22eb411a915f0e861d04382821915c20bd49a392e481e3002424f86f723d64c0203ac18b210900260048075152a2de451d8221223a2bda03ac00916f2089c51d400980ea05540de800914f628345d9930b01e20bd43988235020a112c13a47318316063459e872d862e4212225c0ef05d21d0c3a08705268e419c63840f194f62b9c0b98bb3046a0554506930b05d21cb418b80c701de041412392fb0e76112c96940098e6203c40de81550012447442447b5818e4292004c73102aa01d40de80f100121ed44e7934d0e0641747e080a7224e01d40aa89cf26161cc40de80f100121ed49a6870320ba320c5d18499269d002617a800910920c5c0e290e125624a72424c221015626d2004c1cf11a6235c4e78bb100124ac457e473181e206f403a81550e62089c05589a28e63089c550472d844209fe1138a8881e301d40aa80f105ea290411a899305d203bc806871120ba1c149a3906714f103c603a81bd148208d40aa899326160ba4334827f264603c418b80c725a60bdc9a341bd80ea05540de4533a0fe41e21f0c173038208d4398427f944a087451841bd98d629d450380ab175901d603a8b688267088457b40ed99aa) (ReplayFast.packedGroup 6 0x1ee49b18cad000a32a216cc02d0b4a158c0d28061145e138c2de857107a21da43d780d305b2141c25c8cde8f5f297c16b82cd042a384458f820319d915c627185a505ae0b342b880d3042a33c470886e31ae515c62b182d7058a07c466383d503b22b1a25cc4b91ff10b6601c8187039e138c016836500c205a416c9359198e168c1ea86cf235a15c216cc039030e073c230834302d21164338846905b2440c28784e3005a01841e885710f661ebc85d87a704da14fc3218ce2945f00b42d285631b7e0f44366c1a50b7a306a0b1c50d0a46149c6f18de71aee155c2e281630d9928a63228daa8973425c32287a70d9d12ce12c818286ef07dc0ff8e111915064e88b9010830b06bc0288fb7202100fe8b1908921ed00b61b280610ce20b5c234866f05b2118416684590cd619b40b481a51bae36ec1a18d091bda00fc0168df10a06164c2bb8565220614346bd82111bf637d40d881ff1f6628d451487a506ee1d74517860d032500b66cd83651bae34246f681851bf219146dd84e700c200b46bd9175225e09bc1458d371bf6171428885b10a6a1e948dd8ec6805b0d946eb8d091bda06146fc86451b7634246f684e700c212cc3d39097005a333c2d886e301aa33da259c5150b6214d20c2c66f0cd6141c9b08d9a807f0d946eb8d091bda0694030803f199e12dc6f884b3030a37e2259c4b31b3512de338866b20cd12ce3228dbb07ae12cc3358c1e896736ec273802d212e1e9c1eb8dfd0966193c6fd85110a6a15ac56144b383b22b2201fc3651bae34246f68dbb034a0184257803f226e37c40c382430a0e37e43228d9b04b2346c66e84b9096e1d9c2e287c51bf637f4259864f0ad215ac56444b789ce337425c9097096e3a4a0c2c1851b3533b667d81b119d9372e338866b2605362e23492c09a6703546784cb59c1a12bc66f402d805a4d3a3e1c0d919ad0d961b290e08c7f347c2578cb4871f141c1c7434b8cde19b4295828b0c65001627385c50c7e14d43d390970f86469c7d4834b0bb200146504d138086418a1c7c66f0cd617ba1c4c1ff145101861c080611a660d9c6898d8b071e0e246dd4d8b99320e0c6494d1380c20e0469983671a2632546db839b1bad34ce1c08fcb034b11a422c83e5095e0f8a030c1a500c21184689846907e9344e1c08d1322a234ca689cd131a120e046c58fcb1b7d372668481690a1215946bf8cd5035e4d6a6c5cd1307020e9c6c545a38c7a18fc6ca93351b9515c62ab85a30ae1362e7e58dba9a67344c1c093409a5716ac0d880571b91344e689839907420e048a88c989a2734249af8c9d07024542684c16909fa4b3a589c5af0a721e9c84b879d1a2604ac699479d804e2c4a2b2c6710cde0d0c93640058aca00143ce4ce186860e84338846905b2118422c81691a12363488185030a0e360c6c585b119c219147664d098742139c013866f0cd6144432192570e561e9c684909704b2458c9988d8a850b011c09781311a560a1468451d98cde19b48ec53358cde19ac99a50f78c8a43da9b2c509068219c423482d908c211640b48feb09ca4d946f283a70b6a440c29e86431c394da63228dcaa34f139c1d091a69fd74da41d38feaa6d319c423482d908c211646eb8df9220637ec6fa863f0b5614da9b3c77f1be94d962728df8a6c719bc335825b26614d8612d85f686c314e41b09010a66b096c99a535f873637b29aec5a71b914d6e70281cf00a237242d68deca59f19c43378343259d4d66338846905b2118422c8dcf1b6e0d0c88153538042008c65a534f87ae0d3a9a0cfcb19254cf61398d2ea58f18346d752958722365a8eec39d074636ea886c6431b5d406e80d838d073236da80dcdd7070e36ea7fec6710cde05a41a0850909bd3fe627583d106953e966b78d950a2a44142da8d9a881f0f442768fa5081d1e6e29081a90eda1e6c2054f9985ee4cf2371c057036207f43714f838d7e0aa494a4ee1880615a439a453b8a2a14ea371c5150dc53a962cc842290cb0bbc2b587348a8f0bec23f91dc886b0c6c963440980c646da116c05f03fe1dfc886822c87570eac20486510c9a0e0421a8e5d07263ff437d8f98886b10d47fe838b200d0eae20486510c9a151c1d58e5d007621923d1c1fd1dc10eae32686511f321024328864d0f463ff41d586fa8f47193432887631fae194432687a30eee3e0a3d1c52122223a943d18ee09d4b01a4888814f035e04c47d08f1b04de42b23b5c1311e35102632686511ff2192480984091cba33843b586eb004e406c8088ea51fad404602881af00f53e660978f5e9d4b04bc3b18f5e8813406c32886490c9a404c7fc84f1200e036475283d306961d943c183d3081240423b4c3d7005a3e643b4501b8ca219349a08ff89b8b0e5c1c5901a8a8f4d3c2a3417b806605ea2a3c547149e4d4c2a38dc504562efa9abc7dd1c354d563829198a6a7151c2a18bf9269f193432884fb1ff219443269341872e401a98ed31d16f1371627b854309fa151c32886490c9a4d046e2934ea1bb122c25390dd196d4d3e99f90d3269e30341138abea69f4cfc0ad8441188537166e28543269e056c61f534f9b8a150c2a3916d88822fe222ec45d095945a61799169066d3e5e72d81b51f2d3716326865109ee403c3268dc50a8e13f427b84fb0ad64d348b68ab708822b326e2c4f70a86))) (q (q (ReplayFast.packedGroup 6 0x53c04884a912160d0c1a083472046405404483b30c9a408420d913d12ad02261a18091068240546dc8dbb029e12a423d86730cce113425387930f2a41743f387050fba215470d808f0ac60f9c2419071093e126449b84a108421d3c1e780890ab20efc40789310ede3f047da92008843108440a8cb712a911361a18347090a122c2438489099220646cc882e829f0244254847b06860d1449e844d10aa1c143ca84a7090a122c40a85a907ea053c91e444d9292023c0488341095224f4485847b06860d1426b844d0fa61f8c3be84a7090a31f41da444d812212a449e891d089a0d046dc8dbb204619cc26884db0baa120c4a188af20e2151424c863112aa24dc2ff902089af0d041a18e90889b0bc423d8ee11a7a15a422683d889530d048118dbb1b7212a2048c091121513261a183450942138a048c4c906860d041da809101ae1f62048c091099218fc3ab82f10d561b044aa92df11d513262b8893c812315c449e8091096f11f425b40918ce6135c26485931286024438687e50b66386a048c855011e24742af84950682024436783d52052370c36646cf86823aac66386cc8c7f0d0431f44a989521b3625590708c7f1c143ee85a310aa386c047856307ce24722b8c571087624da2d4c937087225222d1c2f10e0a1f747e488548ae30d14894455f87a60f443e8453fa106386a28dc5d101d2380a271c0c507e912de1a28341245a0f942b1808f0fa112ce1a18341074a0e4c80a440f806a367206ec511073a139c32180dc871f157c10a437780ca46da1b2c04d074e01ea086c053004a04321b0c4e90a710d46177856b08e619da1a7c3d31a710d362de81ef15750b661b380a119a90a160198fa884db11fc7cc40058a521e82000c0051b360a1400280011e7633543e6826d1bda37d42d58e97058a19ac16c82a9054a299c6248bd7173e087c1788fb125f22c9a16ccc470b5637d2142c00500023ff479d8d9b04b637e432286411bf6148c6f641a59cfa34ba0c9c2f120ee386a030c1b11add0016002806101ae362a030c001075a4542002c0010a120d940c98d13069a00146e480011ffa14340308ddb1a2e149c0118de3034a35da002c34d000214240c98d131e76096c1b28ffd0a1a33540e7834100c205a40028de51a2e139401181bb0b6a06cc7f58d770f521ce46f1822f249a04ac0fb8cf31a6a0a24903400582d200042848565069a064c14280011ffa3cec1a681bb0326096c1b280050a1a018402882d900f645643d59364869b000479d819304b60d9466a81cf0a1201840b48c95195234242b28c9d191616d4652864503620ddc1a84193991e0d940008ffd032614b46cb4193800a368c25780011ffa143403081931b4e06946b742d9800214240118193095e347c6898da283270004284802126a6344c6614163885e18d2016c051035e4d72002c00119aa1f3423484590ac602841f4400182d200140c9856509c2058c6848001005a018416c8dbf004e0f441a785b313990b660b18001005a018416c879d212e1e9c01385af037614f4221840e85b3365401680010376058c2d78169000a064c2b284e11c2207dc8ba8061225e0a2c6e785a30a220d4458981cf0965064e0b180051a12000401680610326138c16c8d7300a21f546e342d9805a058c0308001000a34240c985af0f3a425c3d38d21037633847d241939b7e35fc01384ed07a2064c1a741b3836614542da836082c7058c7058163000a0b5c16682d91b06487c70842d982c6370c0028d091c02139c00080610e41058e0b180051a120004016806102d212bc281856505b20f4c6698cdb197e139c39042d982d2001428185651a1200041b280611b7e371c9ac8d730b4601443e741a583fe06120b1c00100ee001468483bd034a018452680051a120d0c00081a50cde05a40dd81af1c0235fc6e584b70a5a15da002c00100ee00b40d2836500c236dc0028ddb076e058c6ef84af19960f4c0dd8a4c82c70d946db80051bb6139c016800100ee0edc19c81a500c219ac1e8879d17e623fc3b090970f4e365c9b18de51bc6155c287925d0d9d001600083651b6e009c0168061000a377c27683d1069e1d943d88163039e378c2d291b082c70d946db802d000a377c1e88001004e0184276834f0ec213f419c86710cde05a484a8a230022137c0b18de504b6365a000c00104db3424870400586ca34240d28dcb0b6e37a2000d0e1005a06940b4800505b200046508c93095e140c6e5834d18fe15942d0850f04da322a000c0011b8e382c1a6c343005a0694338866f02d212bc2818dcb0aca137c2d0850d19b6361c136c1b11a21000601681a506ca01840b485a90002370c28184b70aca4d640e78d730b4606c40ff83508003143c01685a900c2139c1a685350f4e425c136878d000232d4130863e80030184287802d0b52139c1a685350f4e425c136816922c600043e184af0a06159428d8cbe869b0d0c0d2866f02d218f41c786450c86383470e8dcb096e14a42bb42d9800a00b40d282d7059a05a47008dbf095e140c669856507a635fc702821106990016030800505b214fc6df80d719f6036462d8cd28a7f371c01683d10b5e158c36644b99ff2191484b87a70a7d0b666528005805a0b6464983d10672327428785a50ac6069403082d7059a0ddc2de8b1f14be1ebc10890db00da) (ReplayFast.packedGroup 6 0x196e0008d5f03ae382a0d6c1ad21c10a1684b828486bf1ddc3759010835b00046b5835f035a06dc70341ad86be222469281ad1c4636cc0008d6b058a19ac169852522aa387c13582450cb6374c5b788ab259e13dc70a85c509e619048f18b6d0f92150c36d8b6b0ad605ea32dc0111a4a00046b58e1f048a0b4c162826b0ce219bc27d88ab09bd14ee0ff83fa86bf0d7c6e9888f149d0d7e1af85251c0e14ec0d6835f0a5a149432d80011ad6381c27488c31c45196e7118e070c86364423082cd05a6119c6a384310542107c1398ba7025a228432d435f835a388c0008d6b08c2119c1af8e0709d220fc92b87a50eba231c6a3843122861fa46c848c7835a388c1af8e07000235ac274883f1187495c3d2875d0f4e42444618cb1000235ac7118e0709d2495c3d39091004a05e41218131194e3492461cdb3000235ac8978d9119b21a3c67f80d319cd20fe1af853b1c0d0d7e00886710cde13ec26f835f19d620fc2208846835b06b452786fb1a8e22240968d24835b06b470383ab2372223c6e941ad835a14ee1d18dfc835b36cc4618cb123be36440008d6b035a13a4463853b0f4e424406c868f19cd231e6d986fb1a8e19ac31e86451c3e04b488a8d2491871bec0978d4691433e9c692489d898618c2447c3971bf922260008d6b036a06a465883771b2120be18d926e90530b3c160826287f706dc0ea83fa8ebf004404d875e903f03bc51c480f95622f523ffc0110e3e00aa367c00d228916a61718fb089931d5492544a1a0ba4aca21ad0e9029d0d16172832a80231284264801102b90d0e24b8692851f15242de414f85c64b7a044c1b519490046367881f094224f40aa843512fe129c3c987e70022053c1478089130a20a46838c8111390a3e367881f094224f40aa843512fe129c3c987e70022053c335828f105e341c88e87fe851f1b3c40f84a1127a055421a897f094e1e4c3f3905d00220d0c1a2828f0b520c3c68381490296041c05392a512c90a3e367881f094224f40aa843512fe129c3ca87050f2641740a782f5062e449c0e2872d1902029c0a3814b21de0b5407f82b311ca230c09f8cad051e04ac06b8c968b5341741a1834511420c4c9118c830932223a21ad1f30d46128449e84351291004640f84a1127a0044407897b086a25dc661849b0b51207e2508a34901f00440aa881f0626128449e848b0d9e0d0c253879320ba1f9c0a58149196e029c07f85fb2312320c4ad46cf82aa053c00882f5094224f41a1834507e6127c24c86cf103e25ec4ad897721f210e446d92e712e51b3e250893d08060d0c1fb80c7014e0d141f9849f090a0554008814f11a21b3c4078931118e2222468c8ff130a2274463d05b1f8122be18a8cac89a30a8c86343418912341a116c3111d49005e18d88d08023053c17a8ccb0d7e4ad44578343002e00441a2834102aa177c040822d07e612646e288c6845b005c268814f05ea1afc95a8cdd215e16840e78329068639d481a90451fd206bc1164cdd829e0bd495a84d1062e07146d24ccb894224f4665894988862522665c14f0b0e1ae42df4cc38d463b3a65ac6b513a132b61518fba922f0c4c6414905a32e06dc0d48fd090bf1afc2a4866290170c6c34a4421818e084a0a7c14f06860d042108e908bbf15242e04421868611320a7c4d10686005c1a2814f07e606e4264849f014e108442f8905122e202c2ef8fc0901f203c201881e829f0d0c1fb8341029d325600081d7000528be16b8a2e98fb457c0014c5b836a06a40db8e5097e73df40d78e408ddf0bcc3774b1f83ae3a72589c4e7006606dc55c4a5fa68a48024bbc08912ed293605090b8946b11d449e4a2f800207b24e6c2fb2391262617681d902812616044898492ff1224245882e91a30bdc3518336886b132421a48b385ca34f243fc2df1f61206638282d4886b3af4354831b042e10d421d8818886b1aa489c92c3086a0c2c43f44358916127c21a85fb0d520c6c10b897f0e261d14485843b11a2410c459490b85e6242a4bfd0ef1906234244ec0891139255e2a290a292ab37843ca4949811225fa4a1c327042d24de0db8ffe90ff0c3c43f491d861e4cda485c2a9066d23fe044882891d708d497d48af86860d1424f83f2902b000479e47d585fa161c33f47cf857a428a3e1c6a300111ece35c858724111ebe2c38d268f4341949254721860e1c82377c2a30ddd1e761728dea8f1b180c7ae43d387a63d5a31fc2f30c7d1d962f4876185f6099a390c2df25ba4b7a299c533196d1b3e1a283410b22028484646cda0460f5c75a463f846e0a8c13345ff85ca3ec22b8cfed035e39e22afc2370546156618a82968a7f11fc24b86a10959138e249842e89b70c5c883442188420e0400b80110101135e23f8493095912de1c983a9073e405a259c3850722398a254c48b06162622250c4951a611086210834306821282226c0d507ed02260448381002e0044040808906860d0422684a1890e397c1c58e60890f0e5c1c28e68889b0224210c39f09650f6629f9198879f4adc67a43bf82ca059c397434785e63e0a048c47b07b2386a044c091127a12dc04482f1123a0efc3ab815b02ae23ac9258814829f035c1da4091812211ec0a78347123a0d04955434781120d1c3ca83bf8e0a1f7442a83d71c350d1e048847b029f129c2428d308113)) (q (ReplayFast.packedGroup 6 0xd2e0008061058a0b4c20482630696061451c434b8812000416982c504c60b5c337866b0bee13fc0f69157006a034c51042858cd617ca0bbc3a31b35020e0008d4e805b020c0bb81ad000e00b414284fb045e0d2c527422f845e323a142c00105ae0b14166828502d6134c92f854f0b6e1afc0f6834d01f608bc643434d8d2220ea117c001036a353a016c22f09f613dc26190e108d200b47088073018e06e21a5cd95073e323a117c22f050b4b3c870422f89a615420d9c653253106160008d4f1b560914687417788d21184920410d8a4e430207dc1a91add03762db85948107001c6cf4025800206dc0d88d4a800f001c012803b231a020a044c47b20e9020e0038025007611a422c80d907d20d72027c1b7035235fa025c7f70ff608643fc4025a1c2001c04481ad0002012c0128083009e355c0eb8e008107000464381d71941013e0d68089000e012c012804f074e06ec2da85bd14a9013e64a8df0804b012c000808301f6000c6f88c99036e13a401285b10f321c64848875d0f4e013c6bd816b0aca14146fc86450a6e144406e40fb810600fc02585b50b7a0e8c55d40838106012c0008d571bda380464e85b309de06d401290fb0e3a1ec474d83cd23623812041c04b007e11a422c83e901a6020c6f68e0119a616cc1ea850c8107012c04185b501a600041d1834c81a7000406983891ab5034e0eb81d519ad020e00080031be2326466781b70b621a3c1fd871903ee1d740278e111af5013e0289366809700fc00086710cde19ac28091670b2a165c2d08e590096013c0018ccf1bea14ec6bd404f85ae0b3410880830362013a041c0011916352c6c38cf9197d013e0008515009e020c6438d5f19760e9c0ff80210309020e27481d5097231fa027ca1d14360e9c0ff8ca4809700046ab8c9d19a638146bf8c5b03aa46d201fc00105ae0b140f59167145d001e0448001000e355c6f68dbf09ea00fc0e78083193a0e6c0da8177021a012c026804f00a2376c67d8d3b1afe0a2429680fa81070b5c162800101b207aa01fc089000e36fc6f683970112001c52780011aae06d464e82d7059a2adc0ea821919a62c440698214800f001c00086710cd6020c0018dbb006606dc6fa850f0b5606cc8ee8b13079a165c27f803f1bf106ce2d58001000606dc6dd803305ae0b140e781eb0f321c7484887390f4e3ecc1d08c9907ae35ec0ff822e81bb37ec32786ea8107001c1a580830732000406e8d5f036e03641f140dd8b6a00040d982850362352c1bb91df1a0a03746b342858732293a0d9c50f073216d4338866b036e0d3c5898361079a1e9c848840b039e165c27f81b301a60fe20d9c033007e337a041c00706960e6427385b500020d941428027037606cc1f1850f1a2232ec0418cbe87c700046af834f19b50a166528001190e06dc01986710cd6143c7d98b130f4e0f34848840b039e165c27f803f1951020e041846908c20a146f18395a3c23842142c1bb09ce3ecc14287a686cb11a42308394869716d40008d5309d20d2c0ea8cc706ca35cc1f18c9309730e9c01281b287c735cc0008d5309d2477437180d319e10d960008d5306960754663836501b2324a1b2c16b0002354c0db85b5010636dc2b284ff0002354c01283a726d214f43d5915906ca34ca1a5c0011aa613a40db85b50696324c1d380250366020c3cc8d731b6e42440b585650f4e13fc9b4853c86970b5c1628001069607ac6e383d71ae6034c6958cf087af004401a82d308ce05ac1bb806522ae039c8d2434b8002354c0db91dd1439001e04480071b7e47746df80011aa606dc6e181d705ae0b140f68a1c800f116423483e3011206b4000800709da0d2c28583d70db616c425c80031bf2325401981b70f324244322920e89731b6c00083990cb612e46b146db80020b5c16281ed1aae37b40eb83d10b6614362de8ac687af004422c846907c6000416b82c503da19c4337850d09be0f5c6ab8ded03ae0f4443043d782d614548ee8d7b07a224021a5c1ad0112001c22c846907c6000416b82c503da195436d83d70a2214548ee86eb07a22ad40eb8d670696352a375cdfb069635ea36dc00105ae0b140f680891aae37b40eb83d1072e2ad21ebc45908d20f8c00082d7058a07b436d839920360e840018c99036e019c37583d7199e00d404046eb992a287a36dc5b109da000432d800307a22ad40ec8cbb0db606ec06c8c868db700043358ab900624454682465b8b6213b401981d70de9001e000866b1be2356c70085b5006613d40db83990cb6195400391050f4e42440bc82430be5001e2888515000e0d2c6c1465b8022380400086710cde142c706865b0a1a145426f816b1b05196e0008d5b006600fa044c08907f248d4270c46908c247821c4c1d9197502260d690e10a4a196437382d7059a0844292855109c2000416281ed08b211a48dc83e3005a019c0dc80d30712000c6fa80891af50e2600083891abe361c705865b1b8e06a41e88a1e871300041c481ff0112356c6a983d116350e266c18d73197e0e5c3b44089835207fc516402d85ae0b341088001058a07b4016808907120e7c1cb8c9887132adc37581d70db60e246c146eb8002352c0ff8b108113000416b82c503da357c0448ca51bea196c1d28a1c805b00046b98dc31926354c6e381d700591b6e0d481b51915) (q (ReplayFast.packedGroup 6 0xaa488c40cb82da05bc06582f705b6116c00f856319a24cb4105816b02d2491c31140cb8196219a0ecc16b02d217da065c0cb03b2082e0b6801502de082c16d41d98666032c23580d902d2076458f40cb88d6032c19882f3046220c430a885684630b440b5816903ae2fca065c24502d6003c0b6801502de05a416d83370056491c065815b011e188c09a800f002a0a9c15487f7109e20c41188839106e0bb4333885503820c3c385424582da05bc19982db066a05a40b5924702b60914311c847088621322ecc94b0aef15dc455446b803e41f4179816b001e00540b482d1066224142ec862301ae0364040838107620ebc00d800f01e605ac314817308d63c3c75c8f070f363c42314c16b02d2000c7648efb1efa3a3c7c781fd00ae00a43c2462385e60b442ec861586620bcc0b5816917e6006c00780f302d605cc0d481b508d638a22ecc85702d605b410c821110f515de2ea89448ae711ec9488e1a85a3213c23d82f3106e0cc40aa815b0fee211c67e848b0e061c3482e87e521de41e441c82d1109915662c882fd215113860b58015003605bc091923b024d0b460b58015003605bc18a82d109c1139e38287dd08b113860b5816f0ab10d3e353894285970c14183882a84e705ac0b7831f023a188415041d383a6081e07788aa83a7056c0e188ab11ce0ba40ab81d3104a137c8cc882b0e0a1a9c23387571f6220120e9c30507fa11ec4a541c38d66130a09dc6b319d5021e25b88ab01de006c00784b701e63c6c11a801b001e12dc07982450c7a05ac0b6816f02d20b2c16d82ff04e603bc1748d0d1df63c1c1a784e107fa137c0a784490eaa1d5c3f387490e0a1cf4345868d02764c5c30382070ab6074c04384f30bb21f140e144e1865e239a1a7c2ff069e0ff419788fc87fb0ba4974434f88ea11ec4b786b3130509ce18d82728597132c26e83fd030909ce19386a702b90916007801b096e03cc1a788ab0036005409a82cb024205ac0b48d6d1a9a34b46858273048a36b46d486471b610d3e00d82cb001e12dc079924311450b2e165813502d6005400d816f069d12de007801b02de05a488c446b81de215a22fc64d0a990d3e14b82d1a6360a62128c57304a21a64229845f21320b042b04251857a0b2484c84570ac1083e31484e6827309fc81b40cb826e04e400e83ed246d01ae18b82f3038a094403582d108c611ac1618263069e083c374406b862e01ac0e2857680d7138418b9069038a0bcc0f5817d00d60fec065821480d7449c035872c84a3071427082f3062e185412882c305b5083e0368073041d12ce25b84870966397a30ac31709c200f470480f48c274a347ca81bb1c8117de48288308aef035410a457589320dc42fc45659c2e052229dc4f9213914de314862301c1143e183850da302414c0a7450b892a10c422a84ac89df0b8c8c1814e89db03a49aa44e789361a4a26fc307099f0b7c266c47b25d1130e23f91aa8973125c34c41e7851235d20f0c1e103ce0b6a1afc52106be340225ad0c5227911a60d7877e869713341528237099e130c1a544678c3632aa230c7030fb61162217c47b20ea10bc0c9445990aa386c217c08f0ac633a2205d05d1f82029c67743fd85a619ac162800104c617da008c0111b810fee0088e44816b004405a43f9802249921f4c0110c250f8e0089312819f004406743d7802249a21d0c01122d502de00880b6872b004437c4389802218aa1b2c0111b410d8600884b4869f004438f434d802215da1a5c0110c290b360089232850b0044915427d802215d20d6c0112451069600891a482ef004488f40fd802203f2070c01109bd0076008801c80c30a94863403fa67a35ba016d0910d1d001e01d835c800b00b40038671007e05ac03080e1221a28a400281ac81c3018401f802d0a62001c07081770cc24d0c234846107fa031c889417782d611a423085050aca0fca070c17717f5020e0cc829b033d01860bb803f005a001c03080831b2a06b46cb81b70a2613a413e91350e56323c3d387a51a1e038487e81a4835b19bc230866d08ce18f43eb910c81c3038401b878080c300fc2348461072900fe0168007007e01841d48c8e80c300b40038061149d058e83f8cb682231f8c36e82d4807f001c000802d00c201dc162866b05a600fc07f80630812098c040803b23ba295c37f8a36807f0444003802d00c200fc0d682cd0cd619b4169829702c61af40bb8a3d14ae29641a78a53148a17ec8cd82e50fe21b7c7d84177800e05dc0164163859a0b4c14b806108c219b42338163221a10c41a78a7f148629cc30683a31bf5044601f81ad0d7e0ca40038001005a01842d082c505a605540888063081202041318285007606148ee8a36822314c40308461059a19b41698467052e058c8868431022229fc4ca90f91485058e230866d08ce058a01fc02d000e0b5c1668061069a00fc1a58a55143a08745158d88869700ec16682d306960a5c030846108ce0d841b2914f085d0d96169803b059a0a5c337866d0c76130c8e843618a6211843368467221a10c41b08661148629fc53e8a730b6a18346fd436188ce1184218803b007e19c422c866b05a63e9c93880e706ba4a54033837f09a61d7c8ed4163a3b2058a1a7c66d14b20b341698297147a11842338431258e29421a6c007005a018452791dd0059) (ReplayFast.packedGroup 6 0x143442a808f20e60742286c70d0fca386c2b1816d02d241540e8c1d1060a14320e8c2e306561d5c3ee81d11bd6143640e82290ff1081e2bb82071c0512860b7816923a505360af86a70f9e1a9c0e9800f003605bc0b484b701ea09ac3258f9281f703ec0e9814c81f7257c0af850d05f203ec412859f0c0a12843814605925611e4171816d02d2050404781ea8b3f143417c816d02d202840f5450d82be21d4114821b12ea17c444c404b82d605b42cf804a89db17443ab84ed04d108c60b7816904610746435879112b1057e0af81d309a605ac00a801b09ba05bc0e8863b054a12dc15e82970247055c091448d860e0b8c23d850c83a3057c0e9801b002a1234093816b02d2181417c860f11be257c4c1884f0c1a04240e8460f83a6055c3074609860e1822307c2cb0c122542302c15f03a61234171860502ae0b2c30784e189c221e2307c32b0eaa1f9c6578deb10091826171816f02d211ec1988d5509dd18160af81d3091a0b8c467896320be055c40b450d8662457427744e1844a2142246c16b054a13820afc2e302be183c4a883070a1a1fd44be895d091a137c0a7819306621d5427587e70d1a46fc2ab86090c0a3562270c4e1053914364a883070c2a14344af461592a20c1c26e84d30c620b8c0b5816f02d211ec287833109de17442ea80e9116209ac15e81572655183e307896311c216a43aa905d1a7e055c415460f85c605bc0b48307029e1d543ab87e70e0a1f74307918112be064c198919910aa41e42b185d101d2023c458826b19d20be448f809510d5183e4ae8caf11b9116624b84588bef1aac37945f1892e485a2edc75520ba0b422ebc2e5249511ae35e8c8888b711cc17287a10f1d11663558c888667122c8774331a3ee0caa07dc13501f50b469398fc084db21643fc875310f109260628c8c845f0c7c0b5816f023a1b5a0ecc481265106ce92587570e0a1f744338305197a246422c894a829b25f421f895e81f719b4193907c81bb0c9492f404f8bb6053a025c04b10a6220411488948097012c42d822310e1012e10d821d11e10096012804f00960af4154808701f5012e01283170636037426e802506360c54269863301f60c5c18c82ff02d6005400d8121009612440d98833109a18040828f5103fa07fc0a641b382d605a40d98601020a07467a281a91ea106ce4398219112d06160b58169112e20cc3008fd503523e6a07dc025062a216441c8315062e086443e404f804a0c6402783170095013e027802506360c5c06ec89f10f20864428404f809e009418b80dd10a60c5418b887d10f619a408280fb0e224a0a07dc315062e21f411a82e705fe1cf4124872e81bb03740128315119619a401282ff10ce4cec45540dd8922009417f816b0fd61c440a580a705fe1a341978244809f009418b831506360c6417f80fb009e21d44c188bd104a237c06e8898809f06140128317062a0c6c17f866703a2122c02788bf10f2238444f82eb038208d4397871121dd013e0e881b3004a013c18a831710fa0c6400a801b024204141968f5e809f06140e8848b0366013c31e8025062a0c6417f815f002a006c0ec868b2402341c2e285170b3608bc2eb812104da1fcc3c4843b0c1d09b60b581ff020a3d4a122c20303fe3b6a117c1b3030a013c45c85df0882229a0ecc1d1030a009418a87ef0e2a076480688a283b320643f541d1804a0c6440841b3865e00920c2c04f03a6009418b831506360c6417f886f12de206c46a889101ba22da07dc5d1009e1ad401282bd0d0212042378317062a0c6c18c82ff10ce254407d8801114622a404a80cb121d03ee17386691116232c48c81c11981037611a866926121c4480640cba2f21c0a027c5d1004a0c5418d831905fe1764136804f10f2215c43987f910b221bc30090bd261a1fb2027c5d9004a0c6c18a831705fe013c45d898111ba225c1738669046a07043a4870319ea0874493932712e1013e2e8826d062e0c5418d83190196254424488ab05ce222c02788ca819725bc40d88d51122032c45b40d39042175440040cb85ce1244027c1c10ea10096065804f004a056c06984cb09ba19ac2f885d91c3d034e00d800f01e6132c26e866b0be20cd40c2803f9176110c45b4025819600fc01280dd10610096065803f009e074c01282a701a603760b5816905a1034e332866b0cda05a441b884f10a2211c41c82eb08e608d41868d6b03a2075c3a4924e807f0cd4012c04f03a6032c162866b0cda136426583370d7e165401f802503b2213c4288847109612242b588650b6a380201fc4d9099619ac2ca816b001e13740b781b30c9a0a6406e80d301f620dc41c81851b5e18e401f40fb81b208ba06ec16b02d220c407d8d4e809f032c162816f02d2091402782a9066e194c132404f81960b143358743048a032c151804f01ba21cc0b5816d0432084444b40dd81960374336887902d605b410c8211113d037626e866d09a618cc0b5816901ba0b466c881a91ad5037633584d9099605ac0b6816901ba08441688d5f1a96359c0ff860110f90b460b581a91b1a360c30081d710b1013e151804e848b032c162820b004a0b14335816f02d2213c02782a30463099428d8262809f2134162866b0e8620e426e866d09a618cc4288601066a388a012c16b02d200940278d568417003c00d816f02d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32da243c7050fba19e45728cf5185511a6240868488cf019401c8507102910e602a808522fd0f5e11e920c82d3082c82584fd02d2412429283af0a9e15448c88010878701cc12743a18a12344a16ec4f909ee19f20c7c25b031d049e006800b024d0b6e01c906c859704dc0d282c2858b3cec1f342b5926e000a159c31d214909d61b880a701fe3f1a136c2e30eaa1d5c82e8705209e04b409f40cf863a033a0d9c2a5036509ae35e85de83c300040f0425785be37aa128c39f090d093e0008f7e848b0144234423f8d3e094210bc31509a105ee27a817a84231a9c233420b89fa4ae20f9c2c5145d07462be83c2819f497c06741b3863a0f5a0c2c499074105be63681f282db0c2c987416b89ee437a09ec001049d03ee153905681e7126c66140dd847e173a043d31f0ea9012e34f8eb6807f0c6c354821680371a8425c401581423bfa007c1d102d605b40b7816901ba005417a90a903d6158c00f800f01a60cb418a832f003603541228ef303fa3fba00dc2f52152158c00f803f09a6137444f887d010e18cc0c2400f82da05a417a81eb011e42a42b1800f00361f4444c401b85ea42a42b1816d02d207ac04787d1003500fe0b6816f0cda0c6c16d401b82da05a417a81eb011e02844958479003600fc0a0813d05660ad4074804b0546213c07987470e2a1df407d40f391be063413a810502aa209201fc7030e0a41743ca80fa80370bd4105400f807e226445e82e902da05a417a81eb011e05ac007801b04d60284495847902821c0c382905d0f2a03ec35f884f01e64ad407788df031a3c3207dc16d02d20bd40f580a1125625f407d815b12d903ee21c895f02aa2094187848b094e052c0a483ff014e03fc93c8910807f05b40b482f503d6023c85485630fa100560e8816d02d20054854905505fa00fc473401581ba07440b681690ac603ec10882bd05fe07ac04781b3002a156412b8231110906ce0b6816903d6023c2c48231036508462b1801f02da05bc06982110029034e3359304802b09ac16e82f901a600541818223099a25d200ac015113222440888e1a8423158c0b681690b0e0054108889911221f4470d808f0fc607ac36e82f904d908462c3821f0422213a136c2d501a5084618182078ac6064a0d9c885043e210207dc56301ba074407d808f03661f4447c41b39102161c4788221107503ee2b181d102da05a40f582fd05f223e42b988a481bb03ec0e8816b02da05a406e82f508b6136a06ed2f5100e06cc06e88f88367201c0b6816f0cd60bf48548563003e0b6c18e8325118a23f40ae8753036623d206ec16b02d2383c38882d101ba23f207dc1d102d205ac171820704da0c14108924b0eaa1d5c82e87051c1e0b2c07d904f025a4142165c16d02de05a433582fd0ab242a40f58563011e007c11882db064a24b2136d2f50fed081e17192f502d208ac136881d040e037441282cb1c1e12c222dc0d503d509b68d9826d045605a44bc924b040e1d5c707898284db05ac10841d1804a216c418821f10a64bd40e842118bb6492a0e8c02510b6037416588790ff205ac0b681d110e609b418e821083a30d3c435849102d605bc171905f0aca216407f862103a10d3e1718dea84e73f04101920084d71364265816d02d207ac37290a884af088c491823188f241d2117cbf3035206d4725420785fa1eba0e9c3710969074618e82a08367151c0e9415f85c611e409f414d8b3244fa07dc01512d9034e01f88a4809705bc0b482f904c500fe00a804b007e012c00a89390bb22514171894b08b60cc44088307060225444658439045e24ca025c04b115611d41fe830506022044465843b04e624ca025c939002b034c00a894b01f6012c0b5816f02d21234118814d057a0a643168950829b05a4246814d10b223841e782291192116446c414d85c60c047d884ed0661012e4a5804b040d03ee4a5804b040e252c00a80fa809700540e984b705f2012c43a8225109d012e0e98015096e0be415e80d302d2012c10b814d091a21e20a6c0d3002a074c25b82bd05f20534025c3290d7a012a0a6c3cf092608946448840802b06cc0af85fb01a6252c0e982a5001e006c07a814d04ae1954304801512a106ce286815705c6132c007801b09ba03d42f78811094206ca0afc15f01a6252c13581d0802b005400d834f0242142a135c1d305c6003c00d80f5029a174412b86550662388471182ff20f905360e9816f02d209ac15e814d03a6138435e859e83a3252c103894b0aee0c1c182815f0996003c00d84dd02de05a407a85ef102209ac0e889510d56289a2bbc2e306560cc43ab85d10e0a46640748207094210bc2bb415f81a6057c0e9864f0c96252c2cfc493001e006c64480f5094215de48c83cf10cd1386270897904562142270c609029e0be43ab87dd127e1e4443341d185f224fc114886682bf132c26e815f0bde1434007801b01ea12840e887550fce254465b84e08a1b081c4a544e182ae20420e8c14f09c1057e06983290c5a0aba0a6c6a7042d03ee17c823081a7057c07d814d02ae074435585f105c605bc0b480d30aee1fec18183310a1a0caa2bbc2e302de05a4182924b066214363ab85d10e0a46640748ae1214507460e880d388f60b8c28687e50cea034c1828deb25d222c2286c2e30dbe1c34925919901de20020e8c16d02d2) (ReplayFast.packedGroup 6 0xe243cf40f98026002c07c473588862802341c27f1869167e35882fd0b0e167c3ea4617847e484c229879f0c2e184439a82850d051cd61b0879e882f172c07284168af716342bd80e08e5b43ac3f646ed86061bb236ac6ad2425130636a84c08e3f1c1482c46d38da61c7a38ec4eb0bbb17743e2871c8e5719bc8644439860e0c145024091812210e238fc0910ef1130604884c08e3b02443c446d581221b52368c0910da11c5e182830313651c4e674918d21711c2e17a811c8dff03bc5b346f986421aac85146f58d4e44e2376c30115f51bae18183fc8dd32b6c1e78c228dcb0bac77046e38d7e242a054c6a501511b6e11b8cb28cfb0a8c33e46d795ea4aa459946cd99fa2d2a35dc0ff0bf622bc57a46af820a2e9a34cc8af254e085a0fcc7110e261cbc3a281f88d271a74851451b8a360992348c7570bfd1a36154806a828315243ef40a99f26184441a834d0022150c2dc405580aa02a438287dd02811a1e3aa832a82830244178847b2332050469e80df00521bb233ec2f3046e19e6659833c8ccb17a435a91688cb71afc2ef460f88f61c0c3ed89891c35182616092b48c0b255466244b7857a3a3219ec7110fd632dc94185fb01fe22ba08ec6bf25690246048860f0cb5024608e8953012212dc19e44518e061e4c3ed88551f92129a19ec6050cb5024619e8090867f18b445740918122057219ec11d0cb61824307411d8cb6183c32d847508a21c3467e8665067a0c4c18688130c0a22b4466811d0c4222ba19ec65b0882242432d86050cb60cfc19e92310912192a332c8e90cb60cfc19e92310eae053a228c65b08ea0cfc19e86690912114232dc091127519561b883c12245192e3f58638893b1274166815287d3152433183e921d918fe9128d288c730dc434585fb0c55183e22189468c1310ec4a9803f1269181621d89348b9f16f433d85c0891f127c6614461854a173a048c09102b623a2217c12d1c590d7609691988123024424789088123111404843398816118209dc305085d02464a380910c0a04ea048c091067104ee4a9815701220ce409d8812867311f448d413b86ba04ec24984ad0d66253209dc091091e0ce41ae813b12c210f4489435d892211ec1ae4339920610f44904331878211f42c286b7259a25a433e804120c1024604889410672182490e86870661182619c848f0d56125c7c98c85095a224c2949218899311e41fe435d85ca0cf419f866909910ce60ab89530cd20c1c4098491067e0cf423c874f0c721c0c096815e8663124c2478953128e1aac37b9213119a22341808331129a456c10d886886630b8c23c83cd2552064c19883cf20ea22b42e88869011e0f540b786cc864b0d741ad800b249102461928143079a0242192c48f0c120c9423c848f0672055c413882d10120c1c1fe88030a8e11144114325864a123c304c40102ae2022192c609064e0c9411187fc8c130ce400d860886730ce419e860e8c13055c41340918122246c304894d092214fc4a946098c1214fc1148877044646cc44d46098c1219a44a9460988f20b8c19f833d09910246247863f08f60c1424780910ad2192c304892e8c97088c114848f012215a432a409184520cfc19e91850922088c3258091125e195644391b310c5024619c833d08020242325c883122a46cc42e463f86720cf4404880d0802183a247c48f02ae204a314c23720dd188e1b88db4891f123c29f8953091e18a435986bb0c4623dc319843f11d9188e314848f0d66188c319863b1252143c490463b88161d540a746298986123a311c48f08fe46ac24786bb0c66188c2488669067e0cf4476814f08f24852311c491062619a408384790c71123e31d8623129a24d4333848f020e254c23d843f0c72251c18582111199188e31d8623020e24d2311c491062618a44a686670c4618e231dc629092612b422b91288c730cfc19e84510e2e0522319ce990c63029c0ba85fb06e218ae8e591288c532534314862b0922254a315c6290c55159618285648c57199c19f833d08f60bc43a7874b0e061d543ed8711233233f433a90ef0ba218ac92588e88c5703a40969283118218fc47146298d5618ac31444c98e9e1322315c305128210bc0c98569123518a635788e88c4711bc8d546098922182230ac5691c35183e2b480908c13199c19f833d0e9a46143f785a70d19181624b86a7095917be179911a83bf077c09e45db8a4a0fda2ecd05d0fce09ca2e7c2370ec1167e0e2928e8af30bc439a45778af203822b9c06d0fbd156623f86848a8b4ccc620453780ce0ebc8db450d894e1426244848b13f5049e09391568a0f028470944ed82ae279a270c6a910150d0e353834289bb125486644d981de2d62269c5c50c823b1a268c5230c9a152a165c1b702f1003e00782ca899b003c29b434b801e0d2a265c00f0ebd00460078010816b003c05a43f9801e0fe21f4c00f07d10f8e00783e28367003c0d94185801e061205bc00f016d0e26007838886c3003c1b0434d801e0d32166c00f05990a16007828484fb003c13e41ad801e06b20d2c00f034903f600780fc81c3003c070401d801e00720c3c1e1030d12e60da8e52804b06bc724400f897200940e7800e8973239c4218225001d12de30c8d5c896b151437944b18ad2064a246c7e720ba12442468148894303fc91f448da186)) (q (ReplayFast.packedGroup 6 0xbdc0b787af0d72202c16683ff256a4b947e1842309b31ae417b85e913a2354448582a9058e1c02211c4d901ee3c340d481b1035e3c14797820b1c650b3623882cd02de03243a886e10622108c3d786b91005202e0b788d690071704910913b10151ebe0b782cd08e245b43a887af0dc31104588441987fe100c2218c0a839306942bd81f103de07240bb818101c10d7e370929a82df206c280816f0192206c35a8371059a10644128e9901ee0d7c41384031006122431c87eb0e0a0b545b548279e5a035c0988e7486bf312c2018381206a035406b8eb51cea0eec049835f246a3fa240dc2cd02de08f4408c633109112863f3905d0932488c9418cb708ca1282401c311062626da3e7c44313711c6e5a189bd151e122c3024613a08a07fc10185c11fd248d477745039fc607f477542cd81e603220b7c155019104562218b2915a2087462340c9894a05740b78115059a0324406436f80a60dba0c3c503030d09b623a826c879b0cd4309416f879a05ba348c8031f8516c62d985b08cff0ba43e7466585521992165c4e9059517be18a85ee8b3f35442cf46178d3a185a29dc6490a750f0e38d83c286970c741a5462b85fa161c34242cd859a05bc2b7c44308822fc208ac11502de0b345f784051835133622189ee859b204475e416f822a1a44266816f0c560b342b783ff13ba20c45fe456fa43a1d42166c81b02de1a4408a84cd0c564874413847107fe1ac4414884082df13343488115103620dc7df82cd0cfe0c1c1ff847102de20fc541856f162d20fe10d8ab682df05bc420467f87fe30540628c8d0cfe2e4a166cfbf08e20ffc35882cd105220fc183884187fa2d6241fc3ff10772c6410d8ac0906f133408a862b88060ffc5fc44cd8d22045440d88110c5620dc28088390c661334628483993621eb610f89908a030dc42a483b30f5a0d8c28086b10b8520de41384031d32029c4fa848b02961c543f78639189520ce18183051371209e1818307060a26f2348c4a502ba204446b467f8b461a42142c69f047e0a12266c47105ca09b4925428585f6209c0d684550cfe15fc14284cd1ba120c62d1882d8fd61c4431fccb725063f042fd80ff014e18fa40dc81b105a11045de482d822a206c1ff8bbe9037129440d815c8c570dc430c862a9037112c08a881b01930dc4064482b81de4ce2414d19113a22734142845721a9209e17d81ad0d01209644989cc9047029c74c481b97920ffc201881117891fde96290ee88e715a4988443581be02421acc2f9055e1c7a08acebd103603146468359022a11cc40a843515f217fc3ad877d094e12245964435886a2d221acc81b018a323423a881506b21fda410c44318f105be062919107ee3a641bd816e8e97110c626416f82de1d2a40dc0c51d324c8a40ac81119351fde06287f68403110c5a34115822a080406284750fee10d62448435094d204e36f814e8fef110474c8bfe86b343940ff820307ee12fc76c4115822a0d643d8c443165104561008359022a110c10d8ad0822b0314193928906b2206c08a88d700fe1fda100cb050402208440987b1102a1ac407b8f2d102f03bc5a848158882110c4088bc690270314100882108961ec435888128f6311d440b882319ea08743828beb0f2a42d2100c821018a323441282010f620b3635882cc8f6311d440a4201855611d476f82010406108c3d848259042112c6a8908b1029208e5e8822d179920861ac844a903b0be438f481b864e027404c80d50939205e557822d156520565eb822d17b9204e3e589cc90230dc406283f6901b11045f740c98a92032479f480b83fe3fa238fc7dd0e3d202601c80371052439a403c2f11dc120167eb81af1cb9051e05380ff028d200e7089161051210ca400d30b00051c7e8be871e8faf18843eb477f81c215ec3bf436786ce32e40f641a18342149c2dd436f8a320dbc8b782448ffb17042df83f709ee0dc41bd85508237189c317811a83e707cc17a8d61066d1fee2218c1c8dcb43bc58043c9a44e19fa141d0ef172504f609e81ea82370a0c37241158976045424e83c902351fe627b92ae81cf0b3c07381768fef0dc424c83bb1da2452c8c74555898e15523ebc62d0d85037620880dc8b2707c43eb859287af045c1eb40dd8c4e03723fad2bd03e11dae3b58e5c8fe716c481c85ab208116c62d385b120751fb685081ee8fc7393c0d88e6e8faf07c428181ea88e711cc2388b208dcb03340704509964e14245958b1b0dca2bca3e7c235257d1f261d4839d1cc11ec62218bec8f5f100c11647658bd249843b247ad876600ec1dd47a18b8216fc3cdc54106991e6611b8621063a0a949318fba8b6f15ec4e840c9a3de0322294c5290a460eea0b7c35b0a0a05ba2b0c5b70a8215823c4c44318611786352894286b31a744a142cd8b0e179c0e8c7d50bc200442a085ba81930dc424c8623059a03248c340a38afa028c1f381d106b203823c2c13724a11e061dd83b509f60d8a3bfc1c903e11de672b81af1f9d1da624587ac823f047c08b801c8ec337740f54629854a18a20f2c45503c915862b080e08ebf08dc150457d8b1e15f4070464f8c8e193c133411b82360b340bb808c8ea311045ff474f9ebe04bc72e474d9ee604bc73a423d8886313a069c23d01a51d2e1a680110a86496a25cc4b91f191d0e16a8b748e73) (ReplayFast.packedGroup 6 0x51e18b81470d6a4c64485848d20ba1f9c7e09283196e0b4405380ff0bf645d48c4448d891611c4381879319fa33145b5414789160c5c0a3905d25e243bc16781c50dca1e820a3c48b08e21c0c3c98cfd19ea33145c0868d15d1050e20c82cd0192050c24689f88287106416680c9028e122c1a3803f08e2050c2cf93190c961c0c82e90ef1741050e245803f17060b54381905d21de2eec22081431829051e20c80c9059a051c246d3190583031c90241478d7e123416081c5023a11042ef8146891b0c5c90f4419859a032428184190e3612342219285142d1c6e244911d0886283c30289a68cbb284430289a8891b110c50a44198a060b3406484190cba1d34221871b19ea12323d0caa50c0a2eda3a6c48b0e9a4bdc2218aef0c0a31d23a6c48b08862bb43028c728cbb032431f865d08861d323b4ce092352158c6b881a50ecb02fc10a474d88e21d3408284a9080603cc63a474d81e62ee238dc48b0e061c1482e879521de33145da465d819246cc410463f818e0aca20cc48b062e11c420c87930f2a41743f392f10e0a43bc9418cb7038a33f467a80ff0bf62a4c4578a9c8833122c23884a710221062281c503109116de67e8cf51331140e064856f0a06304c2bcc0c71d31140e064911d0a0641743f3863e8a071c0c67a84410886204455e42cd8b6e140c064803f0ce60f3c32e871b135626942448403059a15e238dc65d007e19cc346871b0912202c08889c88e3719741788ee113e9197617883cf007e0c5c2458ee10cba2bac22892f104e20b3c55186e5854e3a32228c2f108e2114232ec2f109163b8401f92b11895192e67e8cf515310c2e082830b105516de28180c9079e44744cf83cf0d7e0d1c01f8471091616dc25385a30e2243bc325882d154d192e18b811d0c270b0490f45b78f261e5482e870521de33f454c8825152115be24d86d48a1b031c3fe45038886140a284c2a300d5140e064911d018e3a641e784411579140624d8ece894313e42e14437939a114c22a82a9232217a417b85b712161874163865d0eca149421b428389162e843fb8b7084030c5431082a7259604720a3cabf23f62e420a1c621028d03260a18b1b040203240a18283080b00fc610428382861fea100c475019205540a189e90402050c60d8341045a1fbc20287150e9a2fba100c0c9235e050c61082830402050c2208c1f0a022fba141c0c902860554408856e840303240a187fb0d7e055410084410bbe276a100c82d0fba1afc70d816f8ac616fa0a3c2a710bd050e141814308060ffc0b780c9028e080458a8b4106e21e5c0aa87db136e128438d420182de0a0c0a3814308060324100850318ee00fc284450382aa100c1ff87970fb64174372803f181e1d3450942018a06051e0a183ff01921434100850d01920a0c0a183ff02de05540a386bf0bbe2c5c8878612828f05540e787cf105a1f7422181468a1b0324141814307fe05bc28691af0c961afc2ef83cf1829192e1e7864a8e9b122c187882902951436064828302860ffc0b7831102aa143435f86130bbe27946f0882c8c2712243cb87db0fba1f9c416863913b914360aa83110a1a12243cb87db0fba1f9c41686390f5d0a0e0a184030506184c593471b968600fc2218b3e8c270a0c0a183ff0192184c100d1af1632196c100461381920a0c0a183ff02de1c6c35f86130bbe2c5a309c0c902de050c141871b02aa184a38dc1550f9e20c42218b448507050c20183ff02de0324141871b007e1d346078c7702aa3a6450980a709160c3c0a585a30e211d3614185038286100c0b780c918920554188848908060ffc418850313c11c6e14181430dcb100c2218c468a13110c639428382860ffc0b780c90a1200fc35f81550dca0a0c2ef8c14850700fc56a86bf007e0ffc38585df13ce168c38882828dcb03240b7814307fe14240aa86e515a61afc2ef89e5105a1c1416a87a123222d72372c0c902de050c28486138192050c1ff88310d7e177c4ee450987fe1424309864ba35e2082309c1550a1b20442218c108a1314248d7823c8a130554188848910621ebc281c5a30c9512362218ad0828f2d143cb8a8c8287051c0a180c902aa26c20a3c0c9028e00fc0a1848d103605bc0aa84710a1a1e4c3ca87e70fba140c24483110c71051e0a1874d0191050e0a3861308e2122c25387950fba1e4c82e848d02de050c8778aff0c2a2c0a0a1c0c9007e050c0b78315054e1c6c28481430dc91c6e18a8143057e0bd4746871a8dcb08dc7468b490e3e1c6a0a3c61308e2122c253879320ba206c37284710ed218b41b88e99028e10ca3b4c4710916129c3c9905d0402208c7e046138ed2206a246c81b0192184c24681550cb61f3a309c0c90c26032440d848d0e9b0554424448d8cb61da424691af040112363b484710916129c3c987e720ba4a0c65b80ff0bf610cc24686e58916110c372448d8f26417494180ff091a17041d7874c891b0c4c19a8e1109191da6238848b094e1e4c82e830f0ed220a613a81489037206c370482785521c7a412c315054e4ad415f8e8c9037032446b803f0c2611c440d87508507122c2208282903708b48b646138d7e184a405ca1913924bac509480385ea0ab48e647af888611044f147019c221282281ca190c2a284a211c503040607fc76c42cd8ad215b44d4416f8192))) (q (q (ReplayFast.packedGroup 6 0x11c4054843b03a646cc25a8b350dd62dda054c43b065212948d980a9034e12d40ae41a788e208b46ae80c507be069c36b8303084634741ea9074845b0b9438b832b0eae1c1414741d384da280a099cf73066a3d5a088c133039a0324088822d06ba10ec1938471155633d404a87090e0a1dec3ca895703a50d7675e822d82aa10ec11643238d52242a116c1110266073411686a3019246bc2cf82a9186e100c803422d839a03248d783ff093e4b2439a864b0916181408ac44315b5044609981cd019204440aa843b022a11c41168aab0e121c1404a877b0f2a4a240e9cbdf080633140a3c56d07b50446252811102b9045621d8aab079e2f8a088c133039a03248d7843b02221a8c24f9139022a4b2461b835d0916268410e89b2822311c4088864b091633143ca87050fba18540a3413383a604cc191843b02aa073418d80c9094a46bc1ff86a312161a0a1ffc3ff13e104ce0e981cd0192114421d847116a62e1c11681330e061c3482e87e50666275419386931f7e140c5f1435d88e20d743c9879520ba1c1436690ef0c0d11460e980c9039a10ec22884a506361a4c3414451a35e0ffc0aa811193fe2704088860887ff122c22841d383a60c8e0648ab083a710ec19182a3039a0324168801702aa074c1ff848b0e69074e06487950886074a191c1cd01920c8c21d84a308e205545a9822d0e1a1f9409990a723d62f8c3528503a5d62f7a191c43b06460ffc242848b13aa4b2439a43ff998a0ffc16880a917bd0b4617a82d087ff04cc8d78352864711c43ca8705045a0bd414782d18d524ad2147c4430e8508b667e8b52839b07340648566839b10ec147822d0192073416887570e0a33d456542d18d2e0a0e2d48a9e839b0b4411680c9091207340a787570eb61c143be8cc519ea2b620e6c307039a053c3ab8705197a414497180e90505073611b848908e2110c1ff8461063a053c3aa87570eb61f9c3be919b094e17ec19182a5018e487c2c183f7039a05040d9866088c32a1c1e78b3487ff086c565428f851e0b4411680c9087611841ff814e88c33544102428f845a0324147843b091211c40a787570eb61df42538cc50b4631721ffc4890eb61df41aeccc5186d0a3e11680c9087611c40a787570fba110413f8aa117ea0b9414786768647168c63042d1845a032421d8471060e0ff45b342838bd21182116c35d019208b428180c902aa10ec9698a0518be33143c9879520ba1f7487786151756319498c8322845b0d7406484a50506057421d848908e22f7c201822d0c0a2c1c8498aaa850710ec0aa848908e20b442218c370806331411686050f261e5482e87dd164618541418c8121de2a7a168c155091211c432d8c37198a18143ca82d113421c14284860685a31e4c3ca82d1021e1c1441283fe8cb712242388c370806331411687930f2a26cc82e870521ba4a0c67e86ba88a311c432d810521de12a482e840308a23172141c2831401196e5d488071749192e62e83cf15b1182630a8a028c0f33f44e045b7818201f406d435d81920d742cf84cd15610ffe67a92e286bb10ec064859f06ba05545e9435da5a60d741ff8567887630f2281c43b17c90ffe21d850313e21ac42388567094e0ffc2ef8bf48acf1e4c3ca905d0e0a403467e8cf51696354454f4503894a057408ec2f702390d76969835d0a0610ec9698bab18ca159c502450388762f94385850286bb10ec2db835d13aa2f8c5c3917908a10d7623886bf08820d7425386070bbe277a303c6bf0c0e1c4487785df1715181e2d1865b18090d763ca870519fa33d430387950e0a1e4c82e90ef25060d745d4460793420bd45018827138116de23884a50b6e129c0ae83150d7e0474153870b12160afc30387eb0c1217ec65b868b062226ca304c66305360a642a08df28c0f1c142d181468b6f1e4c3ca870519fa33d42db8be315562d4c152881c8b6f1afc38588251341167e064827e8acf43bc82e84508a0731941e78ade880b110c21d86e918c10c8e2218c6283a71c143a18be118c20a8c40e4143860a35e2064c0c90a06486c0a181d3080a308423a8bc9060e0c8c0619075011e48bc06d849d00fe2032147c563051d0f0e06383f70b7a0f0c109440583a63af2166c6b51399074e0aa81430a0610140a189e90192050c28180c7059a481498c82a70c424c7c3ed844103a6307c958879115690b3616681431835140e0a187fa899b1afc18b921f0c120b02166c0c90582133435f80c926321c2c16644cd82861334064856f0f111336064850d02aa1ae406481430b6e11d418b84cd0c96167c28182430cba159c61787531731159e22182ef124a2e5c13881050fb6450470d92d90c16181c27585670bb9197656487531535140e23a85028c97110c9588c2e8b6f1ae42db82f3046e0a8c2218c2f0cf227ba2dbc4cd08ea140c2cfc7051059140e2218cfd16c91236068920488330c1c65e4143828603240618c8d05810b4619a931e859b12648f085c10b7e0f1c2a185968287050c75e426d85c609b4925414799fa33d454b4143883200fc16680c90286051c4fd81470507122418b847105061ad448582d10f2a447438285b685a333144fa428394221974662868d0f2a20644e34147807e051c245831708e20b4435a931912160a0a168c47118ee18146628af10f2a1a343828cfd1705) (ReplayFast.packedGroup 6 0x34e0098198817f19ac159906b017e003a045c08b07fe2cdc10f8a74812f13bc622408b96122f9c1108a4a80eb04740aa8b69002e0474069808b062e07140788115046a27cc03a8096822b2e544e7847925e24a7a078cc450382022a069c017023a022c18b81c5056602fc00782fd01a61cac0e4819d2109022e00b811d01161ad42f384730b0e0742045c11d011603c45b4801710060554622817323aa005c62286690f6611bc2c382fd173a08d409f40f18116047408a80f1169a2de45bf8155096a270a078c08b023a03c40aa817302da2ebc63384b5141105ce25189b482db05b40b98bac82db0ba4344816d0e064d2c4f64173972a05cc4e740f18116045408e8b3d185a2ecc8ea847902aa08d41748a0d19fa0414381905d080603c208ac7c30239022e00b811d05fa0c5404585870d721f541e483370b86455427c85f50b8e077459c811508e107765b486b9002e1f542c382fd07920c5419b85c309f217d42e391550f6611bc0aa811508e2282448e8c54822b005c3d984552279022e08e8155022a022c57b8b7916f62dfc4e193070b322dcc90087ef0e2a3f040538e99088a2d6a045cc1913e6005c08e811508f2073c0ee823f19fa1c0c3f3905d062a19a4941920106263f0465b80ff0bf6022c11987010541022e28b8cfd0e0e1cfc36e80ef05d24bec12582bb02c213cc2e2808b0ab60824369423f822a31120eec47919fa1c0c3f3905d089e077448b8b2f1a0e314a0eecb3d123a316208ac017023a1a8c08a8008823b005c08e909302b907068d98016827f03bc17492fb027e05c4381929703d9062606280110bb616f20b9d20326921faa08ecbd516d2306423c83fd06062c9206fc0a11509005e0c480df264e2f5400b80df090206242c291d7023a31040b98655206d05ce2878c34823b062400b82fb01be012c62240df959a005c0c480df09b22f541128a6481bf037c0c4801702e61ae4377815505da30645ce89f308f2025431b900c81fb1a0c21f8c4081bf005c0c480fd01be311207ecc450312005c0b986b90dde055407e811d09122e74184870320ba30d464189f282e72f540e0817302ba1bcc622417382e60706170830709420caa0b9c1890d3e089453d41478fd61c44139411d96722cf406f925881871ac475b82bd25a208fc1b08694810f02e49174017802e2b3201ed19f2505005e0618189010e00f49938155002e3114244870320ba40344f9401781ee055499386b9002e140493a812505da12245b486dd046a2c9407781c10612340c15d40c3807a2e72043cacd16d22f540c4803d02ba021c17380c305be4a8424440c3844a2902043c2ab01ee03bc6868b9d060208d494480870eae4bbc622408785ce1cf48fc872e807b062401e811d02aa1ae49938087028e030c54a89a3158a2b9c23c8313266e143456b40c3828e1ae40aa9327023a030c4e18b6316fe33d4189870320ba320c2868b728187030c0b986b905ce4c9c07784890e121c1c399873f048e093415c85d1267e158c0ee80951831030e35c811d14ee10fc2868a6e810f2b345328219164900f65ea81890bb2051c0618ae7007a021a16fc6b10b0a16fa043c307152a0b7c158859f010e0df44d140c383121764303803d8d6205740618c8d0079181e0c485d9028e05740618c8d044a181653b8a7b0a1e29ba2ecc5d9155a292c10c8b088bb317a42ec44a189421d5a2f4c225043628c22ecca89043e28922cfca9515c61c8456b44bb818a12ea2bfc75318cd146e0638ed48a070a8c11b8d650a9a468c2918216896b403438a87ef0ea6480c59c44a395fa2bdc0b68b3889431c14244ccf5183111ce35a800888e310fc34144618026002c469445182e6264a227c49125ad108e24d91c0850b127c107c0c72381053e1828cbc810f021c19540df8d3e083c142409381820072048c2e3060e19a40a78757077e12441718479060e053c83a856509de1d5404980df20ba02440a5432186421a6a202c17f0a364912201c44f02910ffe11582231461059e0e3913282cb05940b3874887bf166452f43dba5f2175a1aec5d90e05051e34f814686a70bf42c684f90d090d1680e839f1cdd034e0e2831d01a50d0e128901e86531f9436f85d6864f18641a141a78e1e185207ec23f05ee1b543cf8453034e03f216ec31b06450a3e0778b608507122438187050e1a1f9c3ca87e524024ab4253422da2fa43b20e9c2a50db502a621d80c90152305a01ec0c324ee177c94e4019807a00620e6c2f52399069e29185c08213042408389ca802f005c30b82ac828f08fc909873908a615fc094c2dd0b75045611f87b30b0e1f5409484a1071104464db8229132d02a60d380a90222073406481150d3a44e4867843b0dda32f456541158222069c05481cd019210ec238822d2512045467a80950e121dec1a98403028e18120d3c1d3015204440e680c908760b8c1948471094a069c7df864b04461184648828f0eae3ec414183cf17510a3e38287dd19ea11cc56e41d38152032420241a784da074c1e789a0815304440e680c9015210ec19484a5034e1a4c193815c834f46cc0d3822308862cca116c44304da28020d3c329186e1294944815c815304440e680c90152069c21d8c5d2366088c59a41a7887603240e68111015246cc5918471034e1d5c3ee8473186d069e18183448153)) (q (ReplayFast.packedGroup 6 0x11d416680a9050a20cc1fe42cd8566112a162d2391f610aee75e82b385660ae614280a88567123c06482b3057200fc21d8b668573110c5b642b382aa0acc01f86a905aa1c0c82e843b219e27c41998b9a85670ae40aa82d50e06417495484a501fa1ec415989f6857310ec16a870320ba1d2c354803f02aa433c501833317510ace245830f0296052413a88d685433cdc0d88f40852f1084063929c84e302842c882fd20f5012e054932700963af212fc9bb04462842049c1670125070630681c084b30bcc28140c38a861582025c04b018503f613f80fc8393235c81b4189813a0722060c0c10311094e245844e849b03d457b41678132059a125ce19000508e698f87da83d3417463d8574828348740a041d381fe15920a9c153129d04460b9811083973dc420e903283831cb4657416d896e074a0a9c669077d04fe8e59122827b097c129406b815212940648153027e057417c81c5062e01ac05082c3027904fe126816d027e03241a3827f0ade07a20b6c13f01920d1c0a98848827f02a40a984a502ba070406481cb0472312c0e5813f03823124567815313ea092c179816c84972e7c199905d0c1d070606481cb038208e618b83228383070411c843b159508e60e085670382092c09f80c9062e08e419e87dd06a22a8211cc43b15420d4417787db04e22e6a0e0c24b03822b5406481cb05520bcc09f8239046e096419e8dcd0fba174423a8ad305e219d211cc13f019211d414b8a9d020a0ccc254913f0e2216949ab41c18396464412580c9027e070411c8c5106a21f6c82e8333174108e61a5862104b203843388238838304fc064829703820d4214bc44104e708145fe425985e617ac3cc424b82a6092c0a981d0827f02a40e5813f049b054c75e424b887627c20e5c1cb0151091e0d88d8e8397072c13f423f800606d473a41cb8192081446b409b839602e41e2809b011908f606c898a847308dc18b82f3042e22bc0ce819b022e0e54104c4cb00550816063857483f746740d941f980721cea0a3cd651b99027e06c91a1013e051a0eec0391f1107260e282f924a9054e0548e850191051e01d83e4819310ec07a8115028a03240e489f102a60bcc8d7820505521afc48582c7154232cc0a38c3c839303d40a280c9039230dc0ee82f303f208141548c3d06821fac38f8aa083f30b7410241dd81be02a20e4c0f501922b2c10e8c3683831f7441640c9838203240a281c903ba07a48c886bf03b1077624d8c9e839303d417981c903ba07a40fc916d0ea21664416913f0882074c0828b8883f30c3c06481c903d20aa424582f30aea029c0a5871120ba1c543f7860f0c721c7c56a41e9819208f446b86310ae907760e480c9061e122c0ee87ef0e2a052c0538ed483bb077409f8c51240631220eec443047a480c62341c9819200fc32a88d68383051407a81150382072435f80c905520fa40cf41d98b7e17042a0827c83a319540cf41c9807e032409f89f9055227ec4fa83410fd61f741a882f30e3e267a0e0c115109106b61e78aa882831a941e08ecb093e3e4c41a80c107e618440a0827d0b71067e22089dc80970bec02540a38142059c1e09221224600741bd80a2833315ac17783de831f02ec1fa41898932482a0b9c1730446086c4d2417393ae08744cd416d83a60cf20a9d327015103d621d8b2301ea02a2041c0830abd051608a8ebc827f12041664135920a3b5c4c54129956202a406281550aea4c8a08ec3190dc5030e34f8a270902030c0ec85850b8e04a42fa4015814216247588014823708a45654115a5fe02a207ac6550dc103ce32a8b5881e304140fc814503fa07ec8f440e781421624162801481a747b484a85ba817f02fc3e48344817f0e5c1d183a51cc502f673783911cd1025e4d184511385022e03f807d003901d62a29012802f005c06f8017017e424c05f8155012e005c03a8d510115025e00b8097027e022a05bc09d1ad1025e00b80bf00ea022c2c380970bca17b40c44097802e02fc03a808b0d3e2c9405e82af0b0e0bf44c7817d012e099c16382cf047207c405b8099093a2f5410f8604812f01d400b808b164a02f41578587131e05f45ce82fd01d203d487a8013033e034c16481f100ea005c2c3898f0f9a18ac237869f01b2025a069c075002e161c4c787cd0c5611bc229869f017e054c06b8097812e2f2c525818d0ef24b541e88fd2817b02fc09a8075002e0bf43358237063e350406681c7017a06b4069817d031e0fe47dd852b052d034e03a80bf063e005c09a82fd046e033405e81ad0cd635040e3858703de02741fc80d301e2039c14840f18a4e173a073c0750bda02fc18f80170d3e161c09a82fd0ebe046c8bd85bc81a708dc12e80f51f76034c14b40bd8cd60bf46a081c7063e08dc2c3862b08aa114c078817d07f2054c05e80e704b2020c14b40f183de36f404e90f501aa054a05fc075002e19ac0ae80bf038a01ac18b8768817f005c0ae80bf00ea04740788d51196a199421b82a90f9a07a40928dd91eaa3a1c1e9811481e302fc0ae811d01e6005c078813f8b0e16fa079c0f301f904760ae80bf0d6a1ae435180f1827e0474078413f95fa2eb41108a40823b311425a857e817f02fc0ae40f1940e26d41108992817f01d400b86ef017e1ae40784115984e2c741108a5c81e329945928221187d) (ReplayFast.packedGroup 6 0x8dc457815b05e60ae4354864f01d219f42dc82728573056c00b86c3067e0ae421d822706a10ae621f82b9044e0b9a2e1c15b0b17005c2274555816e0572297c3cb02b9143674a8dee83a315540e8835b017d0dbe7ed901506de398224ec0ef16d50c461888f1d073a3c92188c391070a3c82167cf39025e3902141c17f059e0c44141417f860e0c0c12440b7816e005c1e580c502aa11c40bf849d0b860efc28684a78992129a286c51b0bd212dc10d8ad2893b05fc0aa8471016e133c1e9417f82aa11c40628c8d102a14320a5c3cb057502de40a83cb018a05542388c8d0a1a179c0b3814b04e6170c0448193011e158c08a80b70939052e06285e70bd2424c646815508e23f0c0a5919102fe15041bd861d0a5d05fe0b382f9018a00441a6817f03da02dc164849c8297005c362814b0b160abc3d1414b802e1b1425084b705be0abc0a545e98aea00522f3c5e7018a32340aa84710582012c26c45e782aa11c410f821b0681162e36282af1fad15de2c585768bcb17947f983a31fe917961ce83971ffd0f2e0aa84710796088c11583448797424c054822902aa11c20a4c2f1079605222ccc223012101562cc9203227e43c402a87ea8293124433481488bb3161c2a943a99eae04bc72b423b85f208ec2f182648357000c0d593211c9d02f605e83a507460e2c73540bd817a0ea41c9902a8b271b3c8ab43cb89224d421c1cf6f1ed60e0c7b241c7986e10fc62340999c2248d41dd408d838e026404683cb0b25173e07483d88b87005c25a45bb834a1fe22dcc56b07b116c6110821d06810bb60ab815507d208ac17645a982fa1fb20a4c569029105b615282370eaa05b43ab456d8d6e11fc25641fb862e0bcc11b81fb04c913fe27f826488d30bbc1a0856d0ad60bdc234831885a711f4486412b9eb23c5c0958e5a84c738dc0988ef480030b4c00082628b470acc95483fc886b12cc4c582ec829716a43ab85a3200d0526178861507b21f443ed802920ba05940a48435029501d636480748b4b16c43f985ad0b6a411a2cfc2b307ea185420345919f0a06bc7234587a32a15322bfc2bf224115be05083e71f964d32051c7850822028a025c04b0bd1005e02580168a8b012c2a244878096121a2b3c04b263915860258dd88013012c004455b809649f2286c04b25b5140e02591c68a03012c6fb44f380962e8a26fc04b10d913660258a8889a3012c4da44b780962cea25ac04b18d112a60258966894f012c61544a5809630a2206c04b0819111e02584468947012c61a44a180962bf224cc04b1699123e0258b8c8917012c5d7448980962ec2242c04b176512060258c1888eb012c4f9447380962e72238c04b17a911460258b24889f012c621444b80963112221c04b15ad11060258c008877012c62944378096315a211c04b18b1101e02589ec8807012c4e743ff8096270a1fec04b14110fd60258a0687d3012c5e143e5809622d21efc04b15290f4e0258b6887a3012c5b943c980962d521e2c04b16f50efe0258b7c872b012c5bf437d8096268a1b0c04b15c50d76025884486a3012c537434b809628ea1a2c04b14610d060258a248667012c4c943238096290218cc04b14f10c060258a7a85f7012c53242f780962972177c04b14e90bb60258a5285cf012c53b42e18096101a16fc04b16390b560258b2e859f012c58442cd80962ce215dc04b187d0ae60258c668567012c505428380962fa213fc04b141909ce0258c6a84e3012c616426d809631c212fc04b18dd09260258b3c845b012c5734205809630220f4c04b180d07462aa84d081130c1c044419f9e020114389414588fe1acc25641438cde19c407041419e9206bc71b412989fa153208ac2bd0de103d602589fd141a427c4da40f380962fda064c0a119d102a60258acc80eb012c2f98074812f012c04b406b892a11b2025c06b019202a402580f2819310ec5b3804b8192045407a80a90a36012c252827f0ace0b5498084df0e1a203c3f286bf0459045616a8705088203d405480c9022a04a426f8205105a2efc0aa819e825302a4064804b040a1d4208ac2d508760ba423a804b094a159c61b84df0506203c0aa89f081eb03d422080a9019209cc55040f58192051418b82f7015209c424080f50d6a4c6419b8681216603dc32b85d105aa03bc3838f051e5e1cfc0db867f147d03d605480c9094a09fc10281c88193045406480a9087607444f840c981ea032409480a9087605045b380f3888203ca0a0c35d05a904a606480a909160c3c025812916e20b543a881e90e0504a62b3804b80d6012a05ac6a5219d012e08a80b5137e04a405481410916097c21d80b500960b94221814316ea409c5a7404b84be012c05a824884bf04a421d80b505662d4c221921d16ad012e0258129857204a2124c26d138d04a605a80f50252032408a824904462712124c26d025302d415980c916a102d616680b51f7e0aea05ac2b9025211d41fe8303164e0b5438687e5016a386c094847507fa0c0c3828795087616cc2538485049202a406285f916460dc43704249825211d41fe830304da26c205ac0a9050a04a423a83fd06060b54382875710fe09b421d80a9059a02d412f8b0304922cd2094c2b302520b54381905d08760acc4e98bd30666409c5c242cd859a02a425280c50876108c34142cd8886)))) (q (q (q (ReplayFast.packedGroup 6 0x39dc2ac412380160034091416f8926472c1f941598dde00220a8c1b50681053e95484b68277125410741018b02040413e410381ee17cc2a2819d1e3104060a19314819f055c05b80cf194503ce15281b304d101e603c809e817b0eec05e809e819f0a5c246815707960aec0798549019e01fc20787b6819f044c06740f382ae03f2068c3b70966027e04f8bbf02b603ca04fc1030202027c17680d1029e04ec45987e50dbe088c2eb89ae827704ec04f80d104462c3a0a7c09f01a2088c58b413b8276088c04f413b813e0bb406880f3135e04ec58b41018a7e03ca04fc09f17f204040688b108203040c181821f14ae03cc355816f0325027e068809f01e62fe48ad853f10750346080822901e6034408185f1092e083c60d40d181a2053c080410f8e0a1d5c8804103813e2ffa068c09f01a213b407940d181e617c4068815113c10406081809f01e6040456089e7021e30548ad8c0f04562962087c305013e043c2678b5e821f0be41ed410181e617c408091b3157504068d9815881a3328c06891e50e45027e08081d3013e079c08785991569043e0f382e3021e417c5c4410f83d2079c1718307021e1a1a0f4c10103ce088c04f8599161d027e0e9810105da03cc23e83c103d2267406480a1044626bc04f87b683d318ec07941d3845204065fc810101e6456c1838ab7197a0cc45f7410183ce2ff4172849101e604042498bf920be2e240f48bfb0d7a18840e081d3086107a6483804e820304040f3c0f302ae2772081c15701e504061718deb17e9013e172830706561d543f39201092241746a485650eae1f7438291991c361f4c42a84eb0ba600a40278103020202142fe85570981070622a845c837f055c00b419d81de0f4a035c06b1ede3d8c1c38f6883373f2c9704159845208ac50e415184562632093cf31024e14b4295813e824f44bc0a886fd024e0eec0cd828905da04920a8c6fd024e0eec0cd815102b206745fc415982a21bf409383bb03360a240c580ff037e300c5c78c0b0c0609ec3a387450e2a1d6415d853f181a2e3c6018d3f13c205642ff8bc4837f054437e81270776066c144818b01fe06fc2f885c10882123c2c581e90d5a180c1f4827b05ca0b120dfc15105121f04092419d85121a943b1879f23e1054637e81270776066c144818b01fe0544144815702490546220848f03820812093c6fd051243cc86081e7024a049c09b80e52126055c1d983cb002e0aec84385bd05ae0fac0a883dc83371bf41448381024e02f2041c237062a020a0ccc601061a19a411a87410d121d2413b84d1037e48420c1c5c50aae182c38e416388f6066402a413d8d6e135a09ac4910ac904ae096856481db2b4c10c8318812f0e543a983c480d70e0c1cc838d1ec100060ad800080b7131c44e400180b61334035800107a501ae0aa805b0b16000417580ed01ce01ac1fe80970baa41e43f0873f25f901ae0fd858b033a01ac2fd8cb70fd61c14951858a81db05540fd858b00d617ec076840704e214cc25240ed8b1611ec0aa81fb025603b43c7825f25620ff2095c3170f6a1f6c3f3815503f601ac2fd812b045a32dc1be412b879e162a076c4770f2e1e3c1b0405b8c7e07ec2c5806b0bf6016c1a082ef06020bc423d81550ad619dc0b1833280b70554000813d054e01ac1d5805b201606ec0db8e5d1dae3e7202dc00100d604f415383ab026a0a5431081fb0b1603b41e680d700b60ad42b38097044e16cc0cd822c81db005c8f681831dae03b4095413d83f6000400b813c83f701ac316861b01f903b6076855a837b16b4804406b82b601ac2c5419188fe005a012c4b90352009209ec6c3001101ae339806b054e000407b85f3027a056c2a283d301de3cd209ec33500d700040aa815b002e04f40c883ff00d644741ef406b877e01ac0cd87230729064609e815b002e0554000911d0321066e11c8e1a83230c740c884b50ace0fd423d92a325f61c0c11982b720ba0a6c64180ff08764a0c41782728323064495187030e1a1f9483c879106fa0d8498f84e10459064618c822715a504f609e86bf0d5a06440ad8017033609b40ced2a904bd066e0aa815b002e04f435f86ad0322168c98f87032546113a0c8c15b002e055400083bf07fe0e54958931f0c1e0f7a09ec31d0c260cda043c37d227e08b2035c3bf0ad62daa021c47d078201aa000c191042e06740cd8155027a1a64457815b002e1bbc151823705e60c74043882f0002047c361928b008600ac0fd419182b61bbc28481bd052a064405441bd85460c748c582370546055409e81bd02b6005c377858300021f5c89841bd8c5e160c898413d85e61bbc11b813d0c9e0a8c0ad8017037904f617982a3046e099c148815b002e05543778509063a085c457819b033a49ac3ff86cf233a06cc41786c30003056c00b82370546160c17985090d7e04f4000829104ce06f43ff82170bde119c7dc820d01b504f60ad8017046e0a8c2c1815505e60c7404380e92262047c9459287008600dc022802b0ba2099410b82b9079a359406d8143041a04f215cce030631099614a842b0a760ee421a419182b6005c11b82a305e622bc2e181910d7e06f407483d91c06158c2e88265250e0f0a0dec237037906461518237115e056c00b815505e60ae419983f50ad606441ec80e90c9e49141b286c28573) (ReplayFast.packedGroup 6 0x409c07e42d987960b6415f42e18666088426842d9820a11ca16bc2b3020a12220f1c017033a0aec227847307a611ec1ec823503c6158c2b4856b02e212049a680a8858b14642d681a08397072c20f841b1ed109de77482391dc5099e75382391d5d053e166814f049908ee86c82768343068413941cd8382138a0d0d10b0511063600080cf02b901e60c680791c69047608e820303fa3d3a08ecebf03fe3b0a059ccd5016612bc84d411585ce0c043a98322819720141994081823a0afc35f85df05520d1c35f890b05ea0b248a6870b0196056c2c582ff058e073408e836703421214248808104ce045407481eb267209842b083e30cbd0206154808083430aa41a386bf12160bd4164870b0196056c2c582c705fe073408e81a10103035c404808100ce0fda0d0d14d020a0d9c13380e9022a07ac130865f07c6094c99c4115895e08ec3cd80e28197056c2c581cd0e161afc86981a1022a43b416c808f01b20b5c16283010196215216bc323058b1de40c292d484cf099c02485e3024a0f8c8c9834c857f022423a815b057e274a044c47505c227ec162899f01120b92162c47502b6274c16b82c513d10b960ad89d285c311d42f889b102b61eb44e942d785ae10644fd42d788ea17c410d89b0858b11d409d89b1058a086c4cf42b981ae4bb2044c01b13f20c1c15c89f910261f9470d85630112023c7c58838858b11f4050858923b50afe4fa822b13210ae626789be856f0ccc90183008297052c88442b5843a137c116805506f909fe211827f0e62092214dc1950e521dd4139429984662f620c7c495031d07c617c81f0852f20040f381851fba06a47d1407b870201ea14ac3810a690a4e1c0853885130e04206427b87023ea213cc381088d09de1c0836c84e70e041b54265870243fa131c38106d1097e1c0853c84a30e04170409f873e027a11cc39d013d08ce222809e844b0e6c04f420f874a027a106c393013d08161c8809e83f70e2c04f41f9870a027a0f4c3a7013d079e1d1809e83c70ba413c41d385f21d82041c2a3010504a629381288387109c20b41bd8a8e005a078c30901e104ae248847b025613ba0c0c03f03022f7a01fc327007d066610e8aa8830b0e5c04f403f830a00fc0ae41858796178415d404b8096136410f834082e714bc15d411182e604444d64181830a07dc8d98180830b2c9c10f8a668303060454582251465060637a82ba82eb065c0308299057e1fd204bc2f108f6025c1fe840304fe0ffc3c781990fb5025e04b825f25520e5204bc491012e122c9548498812f0c2c04b414b8a46117a06fc157029502fe212842907b902766ff80028027003400980808093098c096812f1c55007e00f812d026238ea01bce31025a38f200fcef7025e38ba00dc017003e02748ad80df0c7a06040f7858d003600dc02280be8037005c17e801f013a456c0ad80df0c7a06040f582c9003607bc0ab84950322012401d80db014e061415884ad0cf606cc77d8f190c8205d40da8e2a82eb29b40ba89908367127440b822b103d061600f809d002e456c06f863d030207bc17e81eb092a06440c289868093005c17e801f013a456c0ad80df0c7a06040f7857f092a0644024807f03660ac40fc81858cf612b20c0c0390302011c05fc1bd017d037e00f801702ae12540ad915b01be05f401c8047028a061405fc09f0aa602fa0c2ced116da2f644fb82571871037e17e801f01be005c04e815702b6456c0f582c9003605bc0c241bd877a3bc42a641b3813e154c2f24185988e313c5ec8c1d0b3227da0b7c1c3002d024e200809e803f005c24a815b22b6024c00f853f028a3a640b781e3002e456c06f815b02ae024c29f8495028a007c74c816f087e30f45e98c170b3227c2035c06b037a3ffa035c5b50b56400200fc093002e12540c8801f030a12b200fc09f003e024c06d81b303a645c4031806700d604b418841e394d208ac5ec41d3803e024c04080da8127005c24a814501ae06cc04980e3877a02fc04f4093802e1254049852507e61194291852701c6037c06b80a702ae06cc29f83b5085a027c0e981e3068609441b741e3880216b461290f113d5074e1da81d1887a027a049c01f0ff2005c06b8093058606cc8ad819105fa19ac3bf854b082a0fc41da40e3802e12540a28017092a064407184ac82df2f5c61b8c4b0a1e311a071c0170d42037c06b8093003e0b0c0d9915b032219ac07181d31da2104c1eb809f07e207440b741d3802e456c0e340e3802e035c049801f058606cc8ad81910cd6038c1f880d1076a154a00fc0d5003d061600b86b322b606441a981d2803f005c0c882fd003e426435985590366456c06c8185232a432c1de4185802e1acc8ad8191013e078c1a980be803f03640f480170d6606142b1801f0b1a06cc0b3915b032219ac0fd820506ea007407183f103cd07ee06a81e3813e074c05f418583d2005c8ad81b30b1a1acc0c28093034a078c1ba820483c7027c0e980d9017d074e2ed854a830b005c06f858d0d421acc33d81e322b60bf4009818503f615ec106809f01b203540e9420d86e6081606c83b4830b061406c8ed083f7090497985cd052618d20c2c3d7013e036406a81d1048206120f4c4c3002d079e00b858d22b61acc2c383bc83a702fc3ef83f68367037c0d9858d06c506ce17e801701be)) (q (ReplayFast.packedGroup 6 0x78a040cf790cb23d62012c0cb0842009404080fb054e03c4326829d01fe02dc08c8217029a025407783d90ac605d484a414d80f20aec02583ff072a053412640b780f20aec0258017016e0aca078c07902b1020601280950096005c040803f0d5215840928d4512163d4c71f81af06960d14199832301e20c62040c025012a01e415d804b022a05ac19a8081056a058a08cc22f0295020608a807905760b6408c808102e208bc0ae4119822a012c40e8711023213449418248823301e408a81190295020623d80790576012c16c817f030612440a680810499060e24288eb0729052e03c82bb00960ccc1ae814b068905ae03c890b0011025616382bd065a0c5c18d8315065e025408a416389a2092425084d9216240320a5c1630601045603c82bb0096005c15982d7016f09b40a684b6812b20141a28079100a0aec025800919661fac15b4025804a025418d8315065e02da04ac095004a02ae03c82bb0096005c18c833305ce4aa41a582f304b2045416c80ab02d613e427b927b08d2173a055c2e7064601e4025814b24de0d44092878c812b009403c804b002e2014117832f0d8613f48b2814b093602542b081250281025603c804b04b20a7436792ba804b01e419a832d0156009427e9109012a05640a3409580f2005c109908501aa025466a83e70ab615c20a3c04b034a01e408cc221057502ae196833500f2012c05580ed05460ccc08a910909ee13f404b87d11cf23f1404787f9023103b619a8079001102ae00b8318812f005c18c8079057615a42b582f7269a0d0204ac079002e499a03cc0cb235e01e2040c82b06160c3c2504079812e1afc02580170b7e17042ef85630a86150403c81830156464404082a905e6242c070827d058e0bfc2c5855d05e211ec0a385d122e6121c23080950e223d0c0dc40ab812e0bec076870b015503b60c18155002e063407684b704920934189819c81db0bec0c6818301da012c2818219045a0f7c0cec4911055060e04b807901fe080417d8183033a02aa0c6c04b02aa13440c682fa833b055402584d1012e02040c6c219037d060e07f8105012e01e4100847280f3025c35f85df03a2025c35f85c10bbe0554025835105aa060c2b08125216e13cc03c80d70239060e0aa82d506a2025c385821908850576025833306460c040e4834a82ab063416040ab809611cc15f844b01560f4a09ac04b057d025e09a844b00960afc0aa80cb0b16012c04b824302ba12a4245900d020a1c4438a913f0fba1fbc3e98e1b030632da0ccc59d0b3617720aec75308e5055600b844f019603f415182f3046e012c6598155067a0afa0aac135089503f600b8545002e0674701844e81db005c07640cb8096057205bc04b100a0454065404b82aa03f4225804b033211cc65780b7094506662c582f101fa033c14187f10dbe0cac23840fd879603f415d40a388e2055c15f820d17a6028c5ee833917b607940cc40a388e2055c051420d88e2055c10680a3814633aa106c47102ae0afc5ee83390c662f6c198801b17ae146c554821d1609079615f831308e21acc8fe8bd8833333ac23840a383ca08340cc8b0508e21a845ed84970cda0afc0508a4d01920f0416183dd09ce1c4439880a317a506661068b0508e21aac0cc8bd6841b11c43508bdb23660a1455483cf17910796255847083bb083c0c28e43035239320ecc20f03f6061472f4149862605220e4c491061503c6175823501e102561be8095080d06fe0aa837c834b128416682490ea613420cdc345094209341248155015613420bfc40311d60ffa025c15502fe19cc0258470832338441fb417f837e113a0a8c1d1094504e662d82a0826b46bc0ae80fd8de61a9440a80fc82570f5460d4051835e01447d58244823307540a841179fe6027c72b41138226398410690148227027c0fc8e6881cf08cc62340df93aa04145c3407b881630f2026c04d00f50346516821b1441030e0619023041e399a061c185013e39d200ac0d1002a12ac37b815b02ae0644229845501860afc310865f03ca174407f80df17b62f74664927e81bf037c62882e30269037e23783291f59034600a84ab0dee056c0ab8191054a030e1198299057e022e627808b189902d622b845323c21a42052cbd71892312c045c2e3025501860718f91052d00560c680a50116064422b8e11016a0a948c88621032e005406181d90905005611b80b5054a18840528e1100c20af40cd9153022e022c0c88483002a038c0859280816b029470880df016a064436280d081bf157c37d821681a3029404585c10a4a03162a884f70b7d029604580df018a037c0528191046e039c17982a30002066c06881130abe455c20480390521029605286ef0aa902960c880a501ce04643178527042d029622984550149046611b80e70aa20bcc1518d648227114c22a835e81cf02d436240c58d7e031206fc6ef03920316314815c8117064415d83cb08a6022c0628f870d8503160c8845308aa00fc31086c7042e0004708842c81171bbc0ae404b82ba022c067804a8117057418f80b701be059c25d80c50232044c1fc81a501b6022c40482a50271037e05a80e704da0efc18380df094d039e18f80b502ce033c25d80c502fe046408983f9034a077410381ee81bf039c06f425585f210120b9c255220102d60b980b505cb) (ReplayFast.packedGroup 6 0x56004801500c6079c0c2800900ca0b6c1bb80710a4e154c086906d0a9e364c009913b000203c401a84c50b760f9c0fb80cf01e6024c15f8efd1d020754044407182ae00cc2968f311fe9018e031807101220ddc045409182ae04b40ad912f1ec608e47b7408b9e3e08e4794408995522b540488ac280e30b6c03280090a4e0434836854f1b26004c89d8001006a16ec1258aa9144208ac56740638012005607181130aa61fa408b86fd0ca2196409d400980c6005406c80090111018e8f38112802302a40898013028a0534216806302420a3403a4009841e061406c8113001201c48b8842f1c710026004852500220dfa044c0090226149400887df252645c400f40158012005406d80112091005600480d7022600442b94009814200240ac85c08023004404a809d0111004604580a90a4a0154041804b08ae03142a18163016a194409d807123c2057406e80110b7e03440aa80d323fe00548a340d181a2291a06ec24101ba04820b1c0a90106057408b40c58112149401f80c4811304f4044408b811602a404180c302bb035c3e5408b827a194c0454093893a024c1474159812a022e04e80898466012c02a808901162f62089c1d90225055e0ac81e702ad05660ac81fb030a405a0acc1592039056e7f982391ffd05660fc902a82af081411c901482ab077463e4117822e06141078e5482a301143e3407582a207ec03a41519fe607e47fd40098ada00220a7c2d3001101ee03d8008829b073400440b3816600220a5c18f0011051e3ec80088247048c00441458382002209ec13d001104ee28580088087010c00440c98192002209ac145001104a637c8008823f067c004411d8bee002208cc7130011045627380088207137400440ff9f7a002207ec46b001103ee135800881f317c400440f588b20022078c211001103be691800881db14fc00440cd99de0022065cc89001102e66758008816f33a400440aba24a0022054c4930011028624a8008813b1aac004409b892e002204bc6a10011025635e8008811b1b0400440878d4e0022041c4ad00110206255800880f311f40044075830a3fc2037c13b001101ae73d85ad1ce901560ad80088097055c0044049809245dc71f4049826204bc77c40339e4204b47b2402580663e0200bd08f04f5003e8d58008801742e4004c15508a2162c09a8009001602a40e780790576003c004807905764a8c38187e72406112a007c3e500aa0e52004c025001e00fc054800905a2002c025801705662f6c1df8257086d009609a8025001e00fc0248257094501260548009001e0b4401f880e804b003c01f80a900120b4400583c90f3a0f42007c00b01f900260058079002e002400782ab00e9003e0058009002e040c00580ec8013002403c82bb009600fc2b0812501961aa4037400b8196003c0058009004a0a8c18a8fbb0abe434470880bc804b0124005811500d6009400580790576012c00b87110e2a1f743f786150b3e0b7c901827080d70124005811500f20aec16c814b01024a0c1108248801f012400580a9001203fc05b814b010620743f58711010e003c8f8823d00d5003e012800f01520be403c8017046e047c12a928b0b51021e03c82bb009603d4941827e80d702a4035817d01fe002c05b814b0012012c09291f11316035c74c91568107012400580ff016e052c15482a3028d020603c82bb00960b82037cf750b6a04ca035c02501520be403c801703de15fc27f87ec804b032c01282dd026a002c035830f06260922035c025078202a4035856f02a2464486a857c80d7009409a82a90152028400585b700d601bc08a80b701fe020a037c253001602a403c82bb103a1fac3888c830846341c16a406b80120ae42ba402580f20124012800b0576012c08a81a50442052a024c31b001201e415d90a3066a01aa012c0a901420b0c17c800900f20aec00b86ef046e0c5436180cd093e0c841c4858f0b49003e0b380a8801702a417c8079002e002c04d80b90119002e05480cb062e07143b280a9236601e400b80cb0d1a1b0c18b8189038a0be400783fb042a07cc0f0845a801300942938079019602540058001034637cc03780f90012149c6f99347009101be377864d115d002e04a80cb004a149c03c82bb0096043485b8d8122ea46f418b800b00de025c51180ab013a0aa4485864d0d5210cc2b082cf0102169c0eb8086815701e400b84f7071e165204ec0250a4e46f4037810d012a032c03c80f90012012632c8048812f00946c090b7224e032a04ac0250a4e025c08680cb00f2005c04a86c306362f0409482bb066a02ac7cb85b30139025e03c8017012a0b943614095804a149c03c8bc10252032c04a82f503da071485b8259001102560128527019601e40948bc1012a3cc42a684fb0576005c2d880ef04b2043404b855b05b23de204bc04b002e0f9c04780970fa20b5c7bc409780f20aec04b85b3047d03be00b82ad0002053a04ac0790576403c2d99006804b032c0788079012a02a401280d709b60bd407d80f101b201e415d811903d60b2419b86a90ca6074c077819b05b2047208cc02502d2479a07dc0f1004a036405480cb05ea4ad418a82a70c9a065c863820b03d503c6054802501b21fe406b80790bb102a603c82bb05f6089c05440ef80f2012c03190ad04d2078a04ac2a70552))) (q (q (ReplayFast.packedGroup 6 0xb2a00bc0012056001c1d9807d002e40c401282431ff61ee43df90e303b620047918003005e00e42d5902e80633da436c8f22804b005c81885c7000e00041d98505002a191c2fa40179ff60004815864509ca001c03e87b91fbe076c0d890ab0f4a1d7466c80d71dcd00060038015076240547fd865900a23c8c0008fdf004a012402180030ece13f4105825b0f8a090c818812d1ed2005c819833b051a023415740178b8a19048f14001800e0ec480a80511e4600c47fd807f00fa00546ea91df22760434293824f1e6200043738003039640b40eb801680a3001c00a8ffb0cb20ec480a807d1f5e000c0b084f50092477c89d810d0a4e40bc81980010dce145c15891c5205a090c81885570b8a19042ee40499ff6001c1d88fdf035200960248003000e405401281d5009b03647564049800e0ecc00a865904163ebc12d8f23206229a409686411ed240cc02a91c28087001c0d480031ff6082c7d7825b1e4640c401884f104f500ee0328042807313a401c401789ea005c01d82430c7a0ac200cc27303fa473a006c0190019009e02b8047000e33542838780803302f40978131001e0064097800f0262001c0138f2700a60b1479940278db2015a00cc007200e3cb437e8faf1fd24c940289044801b39d4736806b001a001c007805d083a0a248858262801b001c05e805700d6003472986fd0db21daa006ce6d001a39d200ac0d701dd003e7b980151ece02e4033800f017a3db47ba80d70a023b12007c027002a3d9c1d68f750092009c00a8f67009a003c1d680b9003205447458f790b5e04aa026c027002a3d9c1d68e3f0172168402480450e6e00640dd8f7b1d16191412f87a90f060284128808307aa1f1c7bc4027804e02e400a80671ecd009e0f38f74802b009c00380d91d1601341d780151ee9013601380d7028d009e71f8027044a0d2407180490e9e3ebc7a386cb09ea06d474580d51d8a07d402640678142020c66684fb0156011402440198a62038c71f8f73037600647a980b90a2a38fc0f480d50e6e3b147bd864509ca42ac3d2875d0ed900666a18d47014201cc29680cb00323ddc07b403d93b2041c01e40638152032a01ec62517da00f44ec40139ce6106c734400b8212037a002c103000a01b406640058112002c05c8103014201d40388373000a0dc40338063078201944c58043066a022c07284150096108404880b307c201bc0098107027102462be80c88117132c050800b020601d40388357003a019c05d80da8113002c08180a100ea01c41b9800506ae0f0403c8065008602242e485cb0482007405d80cc811309f42de4075a37203f4672407180c6040c005806718b601c403a820f1f96391a03acfe1035e1f8a038c1e703761f8a033c06723e901be0d58c5b0b6a1642032c137041100160a183550009018e081806f1c21016e319800680af0ed4089403780960afa01acf111e263c542808eb8802346bc02b809d013603e407d80f501da020c22b811d006a04a444991290f9600dc25f812509aa035c2cb82af039e0ea4008805b00c60192008cf491eb638dc0a0801080cb10fc5cd4063820a0afa02dc7270d5e280202bc09d0b7d00ee13c878704f5005e27a801702f500e60bc90bf052500de02d81291af900d604e8f928017002c06a80cc80670f1c070402b8152020a00ac5b524a50036290805f03410026781903c800f0034004803b000e036408c401394e22f7c10f8b30801b002400680db019a3a6a006c0d5002601b4015804b00aa002405080c707de047c00a8079016e04642b1800d000a11b44b5837b020202fc2088577003e15f41078111014600dc18285ad0326312200ac04b00aa00241928e950a1a31b42d280e702de00fc01c4013801202f427d810306b500462d691b48013004c00a80090022035c01a8ede801300540088009030a083c01981131c4e15cc2a98e65009605bc01f80550b5a00e605282be8067061400a801101ae00d476e40158022038c00a818503ce035c772401581c6004406b827680230044009c00901c6154c08b865901850046019801300ae018c00881f9002a00e4001401180123c7c0968ff31ec6012c008855280c700cc02b8169002a000a01cc03902d2455c030cf23025a3da200ac0330026015c00a8061035200cc02b80d900c5004632c80110b25018e00a80a7006a40140318ea280c3002429185530c9a192486b865104d23cb40e8812d0dfe01d42158f5680af004c01981570116019c0968f910006018411c80570df63dba030c015203a336406c8725005a099a02bc03302ae019c7c88003002a062c03081fd00ae08e481f851f01b20654133872521224132019c0330027004c085403383ce061400a818b00ca055c01980670df6409406c80610a3e12f4754406583f6061400480150316029c0328525042640640fe85ad164d019600490d70aa607ec0c281d1002a01947cf80750352194432c8a63028a3b4a032c00921ae00540539049006a3c3c7c7812d03523d5406c842b1d423fdc031c51f097900d600485530cb203ba00ac009002a00d4032818503ce07ec7ee8fd900ce154c02a85371e1204b47e680631e95019600480351fb608e40fc8fe11fbe019c2a9805500ca14dc7854065825a3f3c7a680638096004c05681b2806b00d47ed809f1c9d00d60c2820f1c99) (ReplayFast.packedGroup 6 0x5e00b8bdc800700140048055002a006c5ed80372366000c5e98b051792069c3984003800e0dc41fb80d70006188a00ac01501da002402a8bdb035a001402a8bc8802f05245e44015802a002401b8055002e00749838aab044e292200ec00900aa006621f8be4802f01540098ab3000e015410e85791619005602a8bd90013005c00a8009006e0c14171800500aa00643338229099e12c42eb8ac30eaa1d5c0b28c1d16c2013c1ac90271841006600c8009045203b456991b304462caa00cc015001200dc00f80190039007e01b8015000e002400f8633000a308200fc01b006e16641148ad4802f0054004816f007e08ac00b401d806e001402d8c32803316646284017806e001400b8a810b32298200bc037060a00142588a5a802b005c004803705c637ac00a801b003a166400c401d800a305a00cc22915bd005e00480ed002b00dc0068037060a0b8c0028deb0962305a004c009006e015400b875520ba4acc00a80190302317a00cc03f189500560028037060a306c2648b6b002a33d400b8757159e006c02a801906b2312200cc009038e409c6254017a20200da00ac10f006d002600380090c6600da004c1c70012004e02d8036801300dc1718deb000a306c01b830505c6132482f8b6b174a06f462e816d06550016009801502de001400a80ed0012161402582bf000e071c3198c4a801b0d3c61d4005800a0b8c025800c800b001400ac015002d001600e80370032025c0038633000a29b200cc01500f200ac00c801d8036046a00cc079005630ea00bc00514d5005602582bf060a081c004c00900270154051400985c6001c0a7835700f2012c00980150cda026c07682bf2496005c1e083710f0a002200bc757022a30ea00ac04b057e005418280790892187c83a4015800e012c009801505c6159413a8172802b0b8c0258439065627c403d875480270b8c006cdeb057d000e0818002801303040a5801c8007012c0038009027e000c040800c8007004c00a8003084e02a403480bd00ae13ec00385290286012c1f6846d0f02451c31380328007000c00340158026001c02b80db00821e02009c0ff017a015c27d80070a52050c0e180690075002636787808007048c3c04001a3ce005c000844d1c4900068f38009002e395c00080031f5e007c8f3800900aa004c01c8659055d00068f3808f01b605c400081f7002e479c00380991c9e07fc7384001a3ce036c00b8001000e006404c8e4f18fa005200cd1e70f6d0056290805f0535002600380bd01b2035c1d980550002002400a8fff0002006402a8007076602f406b80d90012005428980071dbe016404282730ee245240588203200100660008055000e0ecc05e80d701b200247518015800e00547578e891cfe144c093805904e63a7c3bb81b122221db200ac007002a3dbc774812700b202147f08521003100562898021036e009c00183a100290086003802121c6000c34784e90049009e0148513000e06c40138059010a09cc3b78771229202bc05880eb0442087c10186d1227e23bc00888fa804f3b040938ed88043144c00380211d823bb409387bb1db21e9402f912c8043144c0038059010a12f413987710eea45243d580b10f7607dc0c88fe4802b3bdc75d8127010a091c7854009817a036406b800707660154000805d083a04b413187710eea45243d580090006005487183a11e563ca475d8e830f7619142728513010a0a5411080b0802b000402a80bd01ae03640048003000e017420e82630eea1eac3b89149025a00d47ff8edf1d46098428980852256400c05887bb09ca088414a4009800e017420e82630ede42440048fff0d1e3a8a004c12d000e017420e82630ede42440108015107a0022010cf290d1e3a0a004c171000e017420e8263001220048ef8021004e06dc7574027800e017420e82630ee61e2c3b89149005a3ba481f80850a3a009a016c00700ba1074131802d0edd009e3de84d280131dd43d5876f2122009c3478008804f3abc3dd8eb2804b144c38c909121fa1e9c132843f2155008e6f58aca8027000400b81271c9e017c2908057000e09bc1468043002608ea010c1b72079005e013802f025e01dc00080bd0cb2005c0228133055d005e013802f00ee02f432c80570002005c093807704de0a1c1468043004a4c9401080231f5e4cbc68c80311e75010e09384fb18fa011c0028362804f00bc0978077000202f402b814509f6012c021826f008a049c143828d05023b4c36780ab0106009c9928c7d0049009e2318187004d00960128d151fcd01161378077003e3ebc0019325036a34540128f7105163d32021c077017a015c27d802f025e000401c814d003e3ebc0228003264a02ac0da8d1501063dc404d86510c6900e60258007024a451c0318780804b014c01280068063077c6c2402f80ee015c0978f570db204c478940259f563e8200bc055055d00060008e6900ae04bc098803080033fec000902b000e0ecc00b81b1036e00ba00bc0012056009481884e5002e40cc3218511000e0ecc85587a70f4a42443ae80d701b23b9c7568cd9053e00be7ef8003024e0e840304025800240ac00b90330c86144400383b3004a3cec00181b709d242ac3d390910d1e0132012cffb0486000481580172066190c288800721c609740018f23036e13a401790ab217e)) (q (ReplayFast.packedGroup 3 0x44043ab87dd0e0a0b8c6f58305000e000c07d801100aa30f4610813d197a08c4264815f18a22b540478fc916e203a40c983591c1e00041eb856302fa0de40bb81f08013001c001801100aa0024005801900aa00dc005930700122f4a005c009000e000c07d8011006e001402a804b179e23cc5f68be108f20c4c0839337122e00f489f8b570e221c5400d82f90fba1fbc5ed90810fa6386c65b8b0b09d617140cc400980aa000c003801100262f72001c00900aa2f5c0048003002a0154025803f01e2021c0058125001d005600480550142000c09a8bdb006e001402a80168007002401b800500aa005400d8bdb0006) (q (ReplayFast.packedGroup 1 0x241718037060a000c0028deb0002006c09e8023197a305a000c03700124404000830505c6001c00180110eae054c02780130019000601b8009000a) (ReplayFast.packedGroup 0 0x6e0024003800301f6004417180011bd6313c0098c388003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29730 : (runProg 6 (evenMask 217) (s29730,get4 s29730 0) p29730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h42 h44 h64 h72 h76 h80 h84 h88 h103 h104 h106 h119
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4202,(R (R (R Z7708 u28 28) u104 104) u119 119),(R u1 Z3 1)⟩,⟨(R u24 Z1156 24),Z5300,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2042,Z5774,Z2042,Z2042⟩,⟨Z3006,Z6656,Z3006,Z3006⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4378,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1389,(R Z5417 u84 84),Z1389,Z1389⟩,⟨(R u109 Z2363 109),Z5958,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3207,Z6907,Z3207,Z3207⟩⟩,⟨⟨(R u12 Z513 12),Z4554,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1554 29),Z5529,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),Z6170,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3434,(R Z7207 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z928,Z4726,Z928,Z928⟩,⟨Z1818,Z5648,Z1818,Z1818⟩,⟨Z2772,Z6430,Z2772,Z2772⟩,⟨Z3690,Z7492,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4242,(R Z7746 u104 104),(R u1 Z36 1)⟩,⟨(R u24 Z1208 24),(R (R (R Z5320 u42 42) u84 84) u106 106),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2203,(R (R Z5801 u42 42) u106 106),Z2203,Z2203⟩,⟨Z3035,(R Z6710 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u72 Z289 72),Z4420,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1412,Z5449,Z1412,Z1412⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6012,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3293,(R Z6982 u28 28),Z3293,Z3293⟩⟩,⟨⟨(R Z559 u76 76),Z4599,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1592 93),Z5557,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2591 49),(R Z6218 u119 119),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3496,Z7251,Z3496,Z3496⟩⟩,⟨⟨(R Z984 u84 84),Z5216,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1834,(R (R Z5692 u42 42) u106 106),Z1834,Z1834⟩,⟨Z2840,(R Z6514 u28 28),Z2840,Z2840⟩,⟨Z3771,(R Z7523 u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4278 u84 84),(R (R Z7808 u104 104) u119 119),(R u65 Z68 65)⟩,⟨(R u93 Z1299 93),(R Z5358 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z5844 u42 42) u106 106),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u44 Z3055 44),(R Z6795 u28 28),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4467,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1486 93),Z5472,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R Z6058 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3310,(R Z7060 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4659 u42 42) u106 106),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5582,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2659,Z6282,Z2659,Z2659⟩,⟨Z3572,Z7314,Z3572,Z3572⟩⟩,⟨⟨(R u29 Z1044 29),Z5241,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5711,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u119 119),Z6550,(R (R (R Z2891 u88 88) u104 104) u119 119),(R (R (R Z2891 u88 88) u104 104) u119 119)⟩,⟨Z3830,Z7555,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4334,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,(R Z5388 u84 84),Z1353,Z1353⟩,⟨(R u109 Z2320 109),Z5860,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3102 u108 108),(R Z6840 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4510,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1502 29),Z5499,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z6094,Z2522,Z2522⟩,⟨Z3341,(R (R Z7127 u28 28) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4687,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u106 106),(R (R Z5618 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2731 u119 119),Z6390,(R Z2731 u119 119),(R Z2731 u119 119)⟩,⟨Z3632,Z7353,Z3632,Z3632⟩⟩,⟨⟨Z1128,Z5273,Z1128,Z1128⟩,⟨Z1969,Z5740,Z1969,Z1969⟩,⟨Z2973,(R Z6586 u119 119),Z2973,Z2973⟩,⟨Z3876,(R Z7606 u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4215,(R (R Z7719 u28 28) u119 119),(R u1 Z18 1)⟩,⟨Z1164,Z5304,Z1164,Z1164⟩,⟨(R (R Z2053 u8 8) u39 39),Z5782,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z3016,(R Z6674 u119 119),Z3016,Z3016⟩⟩,⟨⟨(R u1 Z201 1),Z4388,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1394,Z5426,Z1394,Z1394⟩,⟨(R u45 Z2385 45),Z5978,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3233 u64 64),(R Z6924 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4563 u42 42) u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),Z5537,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),Z6184,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3455,Z7217,Z3455,Z3455⟩⟩,⟨⟨(R Z933 u84 84),(R Z5194 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1822,(R (R Z5665 u42 42) u106 106),Z1822,Z1822⟩,⟨Z2776,Z6438,Z2776,Z2776⟩,⟨Z3733,(R Z7497 u119 119),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R Z7762 u64 64),(R u1 Z40 1)⟩,⟨(R u24 Z1216 24),(R Z5330 u84 84),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2233,Z5808,Z2233,Z2233⟩,⟨Z3042,Z6751,Z3042,Z3042⟩⟩,⟨⟨Z314,Z4434,Z314,Z314⟩,⟨Z1452,(R (R Z5457 u42 42) u106 106),Z1452,Z1452⟩,⟨(R u80 Z2471 80),Z6020,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3297,Z6995,Z3297,Z3297⟩⟩,⟨⟨(R Z563 u76 76),Z4611,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1606,(R (R Z5569 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2615 113),Z6242,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3505,(R Z7266 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u24 Z990 24),Z5220,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u44 Z1838 44),Z5696,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2846,(R Z6522 u28 28),Z2846,Z2846⟩,⟨Z3795,(R Z7531 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z87,(R Z4295 u84 84),Z7835,Z87⟩,⟨(R Z1329 u28 28),(R Z5367 u84 84),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2297 45),(R (R Z5848 u42 42) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3080,(R Z6805 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u103 Z341 103),Z4478,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1490 93),Z5478,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),Z6066,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3316,(R Z7084 u28 28),Z3316,Z3316⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4664 u42 42) u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨Z2671,Z6350,Z2671,Z2671⟩,⟨Z3589,(R Z7321 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1077 93),Z5246,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5718 u42 42) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2927 113),Z6558,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3849,Z7564,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4343 u42 42) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1357,(R (R (R Z5400 u42 42) u84 84) u106 106),Z1357,Z1357⟩,⟨(R u109 Z2325 109),Z5864,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6848 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z459,(R (R Z4527 u42 42) u106 106),Z459,Z459⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5504,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2526 49),Z6114,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,(R Z7146 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4698,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u39 39),(R (R Z5633 u42 42) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2748,(R Z6398 u64 64),Z2748,Z2748⟩,⟨Z3639,(R Z7362 u104 104),Z3639,Z3639⟩⟩,⟨⟨Z1140,(R (R Z5278 u42 42) u106 106),Z1140,Z1140⟩,⟨(R Z1974 u104 104),Z5746,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2985,(R Z6600 u64 64),Z2985,Z2985⟩,⟨Z3881,(R (R Z7611 u64 64) u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4226 u42 42) u106 106),(R (R (R Z7729 u28 28) u64 64) u119 119),(R u65 Z23 65)⟩,⟨(R (R Z1196 u88 88) u119 119),Z5308,(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨(R u109 Z2121 109),Z5786,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3026,Z6684,Z3026,Z3026⟩⟩,⟨⟨(R u14 Z256 14),Z4402,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1404,Z5431,Z1404,Z1404⟩,⟨(R u45 Z2398 45),Z5990,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3244,Z6949,Z3244,Z3244⟩⟩,⟨⟨Z538,Z4582,Z538,Z538⟩,⟨(R u29 Z1568 29),(R (R Z5544 u42 42) u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),Z6194,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3462,(R Z7239 u28 28),Z3462,Z3462⟩⟩,⟨⟨Z957,(R (R (R Z5201 u42 42) u84 84) u106 106),Z957,Z957⟩,⟨(R u44 Z1826 44),Z5670,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2780,(R Z6448 u64 64),Z2780,Z2780⟩,⟨Z3756,(R Z7513 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4254 u84 84),(R Z7773 u104 104),(R u1 Z44 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5335 u84 84),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2238 u108 108),Z5815,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3046,(R Z6760 u119 119),Z3046,Z3046⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4446,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5461,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u49 Z2491 49),(R Z6028 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3301,(R Z7011 u104 104),Z3301,Z3301⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4620,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u80 Z1644 80),Z5573,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2628,Z6254,Z2628,Z2628⟩,⟨Z3522,Z7285,Z3522,Z3522⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z5228 u42 42) u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1860,Z5700,Z1860,Z1860⟩,⟨(R u24 Z2853 24),(R (R Z6530 u28 28) u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩,⟨Z3813,(R Z7538 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4310 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,(R Z5376 u84 84),Z1341,Z1341⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5852 u42 42) u106 106),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3087,Z6812,Z3087,Z3087⟩⟩,⟨⟨(R u103 Z346 103),Z4492,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1494 93),(R (R Z5491 u42 42) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),Z6078,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,Z7089,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4670 u42 42) u106 106),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1736 u42 42),(R (R Z5601 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2678 u84 84),Z6362,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3596,Z7330,Z3596,Z3596⟩⟩,⟨⟨(R u24 Z1096 24),Z5255,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1936,Z5724,Z1936,Z1936⟩,⟨Z2946,(R Z6566 u64 64),Z2946,Z2946⟩,⟨Z3856,(R Z7582 u28 28),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4354,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1376,(R Z5404 u84 84),Z1376,Z1376⟩,⟨(R u45 Z2331 45),Z5868,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6859 u104 104) u119 119),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u14 Z476 14),Z4538,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5508,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2530 49),Z6132,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3375,Z7165,Z3375,Z3375⟩⟩,⟨⟨Z883,Z4710,Z883,Z883⟩,⟨(R u103 Z1796 103),(R (R Z5637 u42 42) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2757,Z6410,Z2757,Z2757⟩,⟨Z3645,(R Z7375 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z5292 u42 42) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2021 103),Z5758,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2994,(R Z6612 u104 104),Z2994,Z2994⟩,⟨Z3886,(R Z7688 u28 28),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4232,(R Z7737 u119 119),(R u65 Z28 65)⟩,⟨(R u24 Z1202 24),Z5312,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2189,(R (R Z5797 u42 42) u106 106),Z2189,Z2189⟩,⟨Z3031,(R Z6694 u119 119),Z3031,Z3031⟩⟩,⟨⟨(R u72 Z276 72),Z4414,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1408,Z5442,Z1408,Z1408⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6000 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3261 u119 119),(R Z6955 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z555,(R (R Z4594 u42 42) u106 106),Z555,Z555⟩,⟨(R u93 Z1582 93),Z5550,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2587 49),(R Z6202 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3488,(R Z7245 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z962,Z5209,Z962,Z962⟩,⟨Z1830,Z5678,Z1830,Z1830⟩,⟨Z2796,(R (R Z6502 u28 28) u104 104),Z2796,Z2796⟩,⟨Z3763,(R (R Z7518 u28 28) u119 119),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4266 u84 84),(R Z7803 u104 104),(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5345 u42 42) u84 84) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2248 44),(R (R Z5840 u42 42) u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3050,Z6769,Z3050,Z3050⟩⟩,⟨⟨(R u72 Z329 72),Z4454,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1477 29),Z5467,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2497 49),Z6046,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3305,(R Z7042 u28 28),Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4654 u42 42) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5578,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2651,Z6270,Z2651,Z2651⟩,⟨Z3547,(R Z7309 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z1005,Z5232,Z1005,Z1005⟩,⟨(R Z1868 u108 108),Z5706,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2887 u104 104) u119 119),(R Z6538 u104 104),(R (R Z2887 u104 104) u119 119),(R (R Z2887 u104 104) u119 119)⟩,⟨Z3821,(R Z7543 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4322,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1347,(R Z5381 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2316 109),Z5856,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3096,(R Z6833 u28 28),Z3096,Z3096⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4498,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1498 93),Z5495,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),(R Z6086 u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3327,(R Z7099 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z813 80),Z4678,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1757,(R (R Z5610 u42 42) u106 106),Z1757,Z1757⟩,⟨(R u49 Z2687 49),Z6382,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3616,(R Z7348 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u24 Z1111 24),Z5265,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1945,(R (R Z5735 u42 42) u106 106),Z1945,Z1945⟩,⟨(R Z2967 u42 42),Z6578,(R Z2967 u42 42),(R Z2967 u42 42)⟩,⟨Z3868,Z7588,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4366,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1383 u28 28),(R Z5410 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5872,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3183,(R Z6877 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4546,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1531 93),(R (R Z5525 u42 42) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z6146,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3388,(R Z7187 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z907,Z4718,Z907,Z907⟩,⟨Z1800,Z5643,Z1800,Z1800⟩,⟨Z2768,(R Z6418 u104 104),Z2768,Z2768⟩,⟨Z3663,(R Z7391 u64 64),Z3663,Z3663⟩⟩,⟨⟨(R u24 Z1149 24),(R (R Z5296 u42 42) u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u119 119),(R (R Z5770 u42 42) u106 106),(R (R (R u103 Z2027 103) u104 104) u119 119),(R (R (R u103 Z2027 103) u104 104) u119 119)⟩,⟨(R Z2998 u106 106),(R Z6620 u104 104),(R Z2998 u106 106),(R Z2998 u106 106)⟩,⟨Z4194,(R (R Z7696 u28 28) u64 64),Z4194,Z4194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4203,(R (R Z7709 u28 28) u104 104),(R u1 Z4 1)⟩,⟨(R u24 Z1158 24),Z5301,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2044,Z5775,Z2044,Z2044⟩,⟨Z3009,(R Z6658 u119 119),Z3009,Z3009⟩⟩,⟨⟨Z194,Z4383,Z194,Z194⟩,⟨Z1390,Z5421,Z1390,Z1390⟩,⟨(R (R Z2381 u78 78) u106 106),Z5962,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3208,(R Z6909 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u12 Z517 12),Z4555,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1555 29),Z5530,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),Z6171,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3451,Z7209,Z3451,Z3451⟩⟩,⟨⟨(R Z930 u84 84),Z4730,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1819,Z5652,Z1819,Z1819⟩,⟨Z2773,Z6432,Z2773,Z2773⟩,⟨Z3691,(R Z7493 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4243,(R (R Z7747 u64 64) u104 104),(R u1 Z37 1)⟩,⟨(R u24 Z1210 24),(R Z5321 u84 84),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2209,Z5804,Z2209,Z2209⟩,⟨Z3037,(R Z6712 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z292,Z4422,Z292,Z292⟩,⟨Z1440,Z5450,Z1440,Z1440⟩,⟨(R u109 Z2424 109),(R Z6014 u119 119),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3294,(R (R Z6984 u28 28) u104 104),Z3294,Z3294⟩⟩,⟨⟨(R Z560 u76 76),Z4606,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1593 93),(R (R Z5566 u42 42) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2603 113),(R Z6230 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,(R Z7257 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z985 u84 84),Z5217,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1835 44),Z5693,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2841,(R Z6516 u28 28),Z2841,Z2841⟩,⟨Z3773,Z7525,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4286 u42 42) u84 84) u106 106),(R Z7810 u104 104),(R u65 Z69 65)⟩,⟨Z1307,(R Z5360 u84 84),Z1307,Z1307⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z5845 u42 42) u106 106),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u44 Z3060 44),Z6796,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u72 Z334 72),Z4468,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1487 93),(R (R Z5474 u42 42) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),(R Z6060 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3311,(R Z7064 u119 119),Z3311,Z3311⟩⟩,⟨⟨Z724,(R (R Z4660 u42 42) u106 106),Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5583,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,(R Z6290 u64 64),Z2665,Z2665⟩,⟨Z3574,(R Z7316 u119 119),Z3574,Z3574⟩⟩,⟨⟨Z1065,Z5242,Z1065,Z1065⟩,⟨(R u109 Z1905 109),Z5712,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6552,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,⟨Z3843,Z7559,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4335,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,(R (R (R Z5397 u42 42) u84 84) u106 106),Z1354,Z1354⟩,⟨(R u109 Z2321 109),Z5861,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3103 u108 108),Z6842,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4511,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5500,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2523 49),Z6096,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3351,(R Z7129 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4690,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u106 106),Z5620,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2734,Z6392,Z2734,Z2734⟩,⟨Z3633,(R Z7354 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z1131,Z5274,Z1131,Z1131⟩,⟨(R Z1971 u104 104),Z5741,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2976,(R Z6588 u119 119),Z2976,Z2976⟩,⟨Z3878,(R (R Z7608 u104 104) u119 119),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4216,(R (R Z7722 u28 28) u64 64),(R u65 Z19 65)⟩,⟨Z1167,Z5305,Z1167,Z1167⟩,⟨(R (R Z2054 u8 8) u39 39),Z5783,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z3017,(R Z6676 u119 119),Z3017,Z3017⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4394 u42 42) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1395,Z5427,Z1395,Z1395⟩,⟨(R u45 Z2386 45),Z5980,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),(R Z6931 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z524,(R (R Z4564 u42 42) u106 106),Z524,Z524⟩,⟨(R u29 Z1565 29),Z5539,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2574,(R Z6190 u28 28),Z2574,Z2574⟩,⟨Z3456,(R Z7219 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z936,(R Z5197 u84 84),Z936,Z936⟩,⟨(R u44 Z1823 44),Z5666,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2777,Z6440,Z2777,Z2777⟩,⟨Z3735,Z7499,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4250,(R Z7770 u104 104),(R u1 Z41 1)⟩,⟨(R u24 Z1219 24),(R Z5331 u84 84),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2235,Z5809,Z2235,Z2235⟩,⟨Z3043,(R Z6753 u28 28),Z3043,Z3043⟩⟩,⟨⟨Z317,(R (R Z4442 u42 42) u106 106),Z317,Z317⟩,⟨(R Z1462 u76 76),Z5458,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u80 Z2477 80),Z6022,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3298,(R Z7000 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u12 Z567 12),Z4614,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5570 u42 42) u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2616 113),Z6244,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,(R Z7269 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z992,Z5221,Z992,Z992⟩,⟨Z1847,Z5697,Z1847,Z1847⟩,⟨(R u24 Z2847 24),(R Z6524 u28 28),(R u24 Z2847 24),(R u24 Z2847 24)⟩,⟨Z3799,Z7533,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,(R Z4298 u84 84),(R Z7844 u119 119),Z88⟩,⟨(R Z1330 u28 28),(R Z5368 u84 84),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2300 45),(R (R Z5849 u42 42) u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3082,(R Z6807 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4486 u42 42) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1491 93),(R (R Z5488 u42 42) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),Z6068,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,Z7085,Z3317,Z3317⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4666 u42 42) u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1733 u42 42),Z5592,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2675,Z6352,Z2675,Z2675⟩,⟨Z3591,Z7322,Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1082 93),Z5247,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z5720,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2933 113),Z6560,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3850,(R Z7566 u64 64),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4346,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1358,(R (R (R Z5401 u42 42) u84 84) u106 106),Z1358,Z1358⟩,⟨(R u109 Z2326 109),Z5865,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6850,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z4528 u42 42) u106 106),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1507 29),Z5505,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2527 49),Z6118,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3359,(R (R Z7148 u104 104) u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4700,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),(R (R Z5634 u42 42) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2749,(R Z6400 u64 64),Z2749,Z2749⟩,⟨Z3641,Z7364,Z3641,Z3641⟩⟩,⟨⟨(R Z1142 u88 88),Z5279,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,Z5749,Z1975,Z1975⟩,⟨Z2987,(R Z6606 u104 104),Z2987,Z2987⟩,⟨Z3882,Z7625,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4227 u42 42) u106 106),(R (R Z7731 u28 28) u64 64),(R u65 Z25 65)⟩,⟨(R (R Z1197 u88 88) u119 119),Z5309,(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨(R u109 Z2122 109),Z5787,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3028,(R Z6686 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u14 Z265 14),Z4404,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1405,(R (R Z5436 u42 42) u106 106),Z1405,Z1405⟩,⟨(R u109 Z2409 109),Z5992,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3258 u119 119),Z6950,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z550,Z4583,Z550,Z550⟩,⟨(R u29 Z1569 29),Z5545,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2578 49),Z6196,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3463,(R (R Z7240 u28 28) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z958,(R Z5203 u84 84),Z958,Z958⟩,⟨(R u44 Z1827 44),Z5671,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2781,(R Z6494 u28 28),Z2781,Z2781⟩,⟨Z3758,(R (R Z7514 u28 28) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4258 u84 84),(R Z7774 u104 104),(R u1 Z45 1)⟩,⟨Z1254,(R Z5336 u84 84),Z1254,Z1254⟩,⟨(R Z2239 u108 108),Z5816,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3047,(R Z6763 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4448,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1468 29),Z5463,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2492 49),Z6034,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3302,(R Z7013 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4650 u42 42) u106 106),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u80 Z1648 80),Z5574,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2646,Z6256,Z2646,Z2646⟩,⟨Z3531,(R (R Z7289 u64 64) u119 119),Z3531,Z3531⟩⟩,⟨⟨Z999,Z5229,Z999,Z999⟩,⟨(R (R Z1865 u104 104) u108 108),Z5701,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u24 Z2856 24),(R (R Z6532 u28 28) u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩,⟨Z3816,(R Z7540 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4314,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1343,(R Z5377 u84 84),Z1343,Z1343⟩,⟨(R u109 Z2313 109),Z5853,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3089,(R Z6817 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u72 Z380 72),Z4493,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1495 93),(R (R Z5492 u42 42) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),Z6080,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3321,(R Z7091 u119 119),Z3321,Z3321⟩⟩,⟨⟨Z776,(R (R Z4671 u42 42) u106 106),Z776,Z776⟩,⟨(R Z1737 u42 42),Z5602,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2679 u84 84),Z6364,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3613,(R Z7331 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z1101,(R (R Z5261 u42 42) u106 106),Z1101,Z1101⟩,⟨Z1937,(R (R Z5732 u42 42) u106 106),Z1937,Z1937⟩,⟨Z2947,(R Z6568 u64 64),Z2947,Z2947⟩,⟨Z3857,(R Z7583 u28 28),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4358,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1380,(R Z5405 u84 84),Z1380,Z1380⟩,⟨(R u45 Z2332 45),Z5869,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R Z6861 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4541,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1527 93),(R (R Z5514 u42 42) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),Z6136,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3382,(R (R Z7169 u64 64) u119 119),Z3382,Z3382⟩⟩,⟨⟨Z894,Z4712,Z894,Z894⟩,⟨(R u103 Z1797 103),Z5638,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2762,Z6412,Z2762,Z2762⟩,⟨Z3647,(R (R Z7376 u64 64) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z1146,(R (R Z5293 u42 42) u106 106),Z1146,Z1146⟩,⟨(R (R (R u103 Z2024 103) u104 104) u119 119),Z5759,(R (R (R u103 Z2024 103) u104 104) u119 119),(R (R (R u103 Z2024 103) u104 104) u119 119)⟩,⟨(R Z2995 u106 106),(R (R Z6614 u104 104) u119 119),(R Z2995 u106 106),(R Z2995 u106 106)⟩,⟨Z3927,(R (R Z7689 u28 28) u104 104),Z3927,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4234,(R Z7740 u64 64),(R u65 Z31 65)⟩,⟨(R u24 Z1203 24),(R Z5313 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2197 44),(R (R Z5798 u42 42) u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3032,(R (R Z6698 u64 64) u119 119),Z3032,Z3032⟩⟩,⟨⟨(R u72 Z277 72),Z4415,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1409,Z5445,Z1409,Z1409⟩,⟨(R u109 Z2420 109),Z6006,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3263 u119 119),Z6957,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z556,(R (R Z4595 u42 42) u106 106),Z556,Z556⟩,⟨(R u93 Z1583 93),(R (R Z5552 u42 42) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2588 49),(R Z6204 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3489,(R (R Z7247 u28 28) u64 64),Z3489,Z3489⟩⟩,⟨⟨Z979,Z5211,Z979,Z979⟩,⟨Z1831,(R (R Z5687 u42 42) u106 106),Z1831,Z1831⟩,⟨Z2802,(R (R Z6504 u28 28) u104 104),Z2802,Z2802⟩,⟨Z3765,(R Z7520 u28 28),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4270 u84 84),(R (R Z7804 u104 104) u119 119),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),(R Z5347 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z5841 u42 42) u106 106),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3051,(R Z6771 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4458,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5469,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2498 49),Z6048,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3306,(R Z7045 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4655 u42 42) u106 106),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5579,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,Z6272,Z2652,Z2652⟩,⟨Z3563,Z7310,Z3563,Z3563⟩⟩,⟨⟨(R u24 Z1008 24),Z5233,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5707,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2888 u88 88) u119 119),(R Z6540 u104 104),(R (R Z2888 u88 88) u119 119),(R (R Z2888 u88 88) u119 119)⟩,⟨Z3823,(R Z7544 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4326,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1348,(R (R (R Z5383 u42 42) u84 84) u106 106),Z1348,Z1348⟩,⟨(R u109 Z2317 109),Z5857,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3099 u108 108),(R Z6834 u28 28),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4500,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1499 93),Z5496,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),(R Z6088 u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,(R Z7106 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4680,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1759 u106 106),Z5612,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2694 49),Z6384,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3618,(R (R Z7349 u28 28) u119 119),Z3618,Z3618⟩⟩,⟨⟨Z1114,Z5268,Z1114,Z1114⟩,⟨Z1948,(R (R Z5736 u42 42) u106 106),Z1948,Z1948⟩,⟨(R Z2969 u42 42),Z6580,(R Z2969 u42 42),(R Z2969 u42 42)⟩,⟨Z3873,(R Z7589 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4370,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1384 u28 28),(R Z5411 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5935,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3195,(R (R Z6880 u64 64) u119 119),Z3195,Z3195⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4549,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1533 93),Z5526,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2551 113),Z6148,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3390,(R Z7204 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z908,Z4720,Z908,Z908⟩,⟨(R u103 Z1808 103),Z5644,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2769,(R Z6420 u104 104),Z2769,Z2769⟩,⟨Z3675,(R Z7396 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R u24 Z1151 24),(R (R Z5297 u42 42) u106 106),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u119 119),(R (R Z5771 u42 42) u106 106),(R (R (R u103 Z2028 103) u104 104) u119 119),(R (R (R u103 Z2028 103) u104 104) u119 119)⟩,⟨Z2999,(R Z6624 u104 104),Z2999,Z2999⟩,⟨Z4198,(R (R Z7697 u28 28) u104 104),Z4198,Z4198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4206,(R (R Z7710 u28 28) u104 104),(R u1 Z6 1)⟩,⟨Z1160,Z5302,Z1160,Z1160⟩,⟨Z2047,Z5777,Z2047,Z2047⟩,⟨Z3011,(R Z6660 u119 119),Z3011,Z3011⟩⟩,⟨⟨(R u1 Z195 1),Z4386,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1391,Z5422,Z1391,Z1391⟩,⟨Z2382,Z5974,Z2382,Z2382⟩,⟨Z3209,Z6918,Z3209,Z3209⟩⟩,⟨⟨(R u12 Z518 12),Z4556,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1556 29),(R (R Z5535 u42 42) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),Z6180,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3452,(R Z7214 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z931 u84 84),Z4732,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u44 Z1820 44),(R (R Z5656 u42 42) u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2774,(R Z6434 u119 119),Z2774,Z2774⟩,⟨Z3694,Z7495,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4246,Z7757,(R u1 Z38 1)⟩,⟨(R u24 Z1212 24),(R Z5322 u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2230,Z5806,Z2230,Z2230⟩,⟨Z3038,(R Z6723 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z298 u78 78),Z4426,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1443,Z5452,Z1443,Z1443⟩,⟨Z2435,(R Z6016 u119 119),Z2435,Z2435⟩,⟨Z3295,(R (R Z6991 u28 28) u64 64),Z3295,Z3295⟩⟩,⟨⟨(R Z561 u76 76),Z4609,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1594 93),(R (R Z5567 u42 42) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2604 113),(R Z6232 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3500,Z7259,Z3500,Z3500⟩⟩,⟨⟨(R Z986 u84 84),Z5218,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1836 44),Z5694,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2843,(R (R Z6518 u28 28) u119 119),Z2843,Z2843⟩,⟨Z3793,(R Z7527 u119 119),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4293 u84 84),(R (R (R Z7814 u64 64) u104 104) u119 119),(R u65 Z70 65)⟩,⟨Z1327,(R Z5363 u84 84),Z1327,Z1327⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z5846 u42 42) u106 106),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u44 Z3066 44),(R Z6798 u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4470,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1488 93),Z5476,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),Z6062,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3313,(R Z7067 u64 64),Z3313,Z3313⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4662 u42 42) u106 106),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5584,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2666,(R Z6291 u64 64),Z2666,Z2666⟩,⟨Z3575,Z7318,Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1070 93),Z5243,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z5713,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2895 49),(R Z6554 u119 119),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3847,(R Z7560 u64 64),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4336,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,(R (R (R Z5398 u42 42) u84 84) u106 106),Z1355,Z1355⟩,⟨(R u109 Z2322 109),Z5862,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R Z6844 u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z447 65),Z4512,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),Z5501,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),(R Z6098 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z7131,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4692,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,Z5622,Z1765,Z1765⟩,⟨Z2742,Z6394,Z2742,Z2742⟩,⟨Z3635,Z7356,Z3635,Z3635⟩⟩,⟨⟨Z1138,Z5275,Z1138,Z1138⟩,⟨(R Z1972 u104 104),Z5742,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2979,Z6592,Z2979,Z2979⟩,⟨Z3879,(R Z7609 u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4219,(R Z7725 u28 28),(R u65 Z21 65)⟩,⟨Z1186,Z5306,Z1186,Z1186⟩,⟨(R (R Z2055 u8 8) u39 39),Z5784,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z3018,Z6680,Z3018,Z3018⟩⟩,⟨⟨Z244,(R (R Z4395 u42 42) u106 106),Z244,Z244⟩,⟨Z1396,Z5428,Z1396,Z1396⟩,⟨(R u45 Z2394 45),(R Z5986 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3235 u64 64),Z6946,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z528,Z4565,Z528,Z528⟩,⟨(R u29 Z1566 29),Z5541,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,(R Z6191 u28 28),Z2575,Z2575⟩,⟨Z3458,(R Z7226 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z941,(R Z5198 u84 84),Z941,Z941⟩,⟨Z1824,Z5667,Z1824,Z1824⟩,⟨Z2778,Z6444,Z2778,Z2778⟩,⟨Z3739,(R Z7500 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4251,(R Z7771 u104 104),(R u1 Z42 1)⟩,⟨(R u24 Z1223 24),(R (R (R Z5333 u42 42) u84 84) u106 106),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z2236 u108 108),Z5810,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3044,Z6754,Z3044,Z3044⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4443 u42 42) u106 106),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5459,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6024,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3299,(R Z7001 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4618,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u80 Z1638 80),(R (R Z5571 u42 42) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2617 113),(R Z6250 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3508,(R (R Z7271 u64 64) u104 104),Z3508,Z3508⟩⟩,⟨⟨Z993,Z5224,Z993,Z993⟩,⟨Z1848,Z5698,Z1848,Z1848⟩,⟨(R u24 Z2850 24),(R Z6526 u28 28),(R u24 Z2850 24),(R u24 Z2850 24)⟩,⟨Z3800,Z7536,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4302 u84 84),Z7846,(R u1 Z89 1)⟩,⟨(R Z1333 u28 28),(R Z5373 u84 84),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2303 45),(R (R Z5850 u42 42) u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3083,Z6808,Z3083,Z3083⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4487 u42 42) u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1492 93),(R (R Z5489 u42 42) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),(R Z6070 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,Z7086,Z3318,Z3318⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4667 u42 42) u106 106),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1734 u42 42),Z5593,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2676 u84 84),(R Z6358 u28 28),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3593,(R Z7324 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u93 Z1083 93),Z5248,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨(R u113 Z2934 113),Z6562,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3854,(R Z7578 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4349,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1359,(R (R (R Z5402 u42 42) u84 84) u106 106),Z1359,Z1359⟩,⟨(R u109 Z2328 109),Z5866,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6855 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u14 Z465 14),Z4531,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5506,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2528 49),Z6120,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3372,(R Z7149 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4702,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,(R (R Z5635 u42 42) u106 106),Z1789,Z1789⟩,⟨Z2750,(R Z6406 u28 28),Z2750,Z2750⟩,⟨Z3642,(R Z7369 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R Z1143 u88 88),Z5280,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1976 u104 104),Z5751,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2990,(R Z6608 u104 104),Z2990,Z2990⟩,⟨Z3883,(R Z7626 u64 64),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4228 u42 42) u106 106),(R Z7733 u104 104),(R u65 Z26 65)⟩,⟨(R (R Z1198 u88 88) u119 119),Z5310,(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨(R u109 Z2128 109),Z5788,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3029,(R Z6688 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u14 Z267 14),Z4406,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1406,Z5438,Z1406,Z1406⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5996,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3259 u119 119),(R Z6951 u104 104),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z551,Z4587,Z551,Z551⟩,⟨(R u93 Z1580 93),Z5547,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),Z6198,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3465,(R Z7242 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z959,(R Z5205 u84 84),Z959,Z959⟩,⟨Z1828,Z5675,Z1828,Z1828⟩,⟨Z2782,(R Z6496 u28 28),Z2782,Z2782⟩,⟨Z3759,(R Z7516 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4260 u84 84),(R (R Z7775 u64 64) u104 104),(R u65 Z62 65)⟩,⟨(R u29 Z1255 29),(R Z5339 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2240 u108 108),(R (R Z5838 u42 42) u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3048,Z6766,Z3048,Z3048⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4449,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1469 29),Z5464,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2493 49),Z6036,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3303,(R (R Z7015 u64 64) u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4651 u42 42) u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1651 80),Z5575,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2649,Z6260,Z2649,Z2649⟩,⟨Z3545,(R Z7291 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u24 Z1001 24),Z5230,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5702,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u24 Z2859 24),Z6534,(R u24 Z2859 24),(R u24 Z2859 24)⟩,⟨Z3817,(R Z7541 u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4316,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1344,(R Z5378 u84 84),Z1344,Z1344⟩,⟨(R u109 Z2314 109),Z5854,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3091,(R Z6829 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4494,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1496 93),(R (R Z5493 u42 42) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),Z6082,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,Z7093,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4672 u42 42) u106 106),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1750,Z5603,Z1750,Z1750⟩,⟨(R Z2680 u84 84),Z6378,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3614,(R Z7343 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u24 Z1107 24),Z5262,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1940,(R (R Z5733 u42 42) u106 106),Z1940,Z1940⟩,⟨Z2959,(R Z6570 u104 104),Z2959,Z2959⟩,⟨Z3861,(R Z7586 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z139,Z4362,Z139,Z139⟩,⟨(R Z1381 u28 28),(R Z5408 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5870,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3181 u64 64),(R (R Z6862 u64 64) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4542,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1528 93),Z5515,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),(R Z6138 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3384,(R Z7177 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z904,Z4714,Z904,Z904⟩,⟨(R u103 Z1798 103),Z5640,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2763,Z6414,Z2763,Z2763⟩,⟨Z3649,(R Z7387 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5294 u42 42) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5768 u42 42) u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2996 u106 106),(R (R Z6616 u104 104) u119 119),(R Z2996 u106 106),(R Z2996 u106 106)⟩,⟨Z3963,(R Z7691 u28 28),Z3963,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4238,(R Z7742 u104 104),(R u65 Z34 65)⟩,⟨(R u24 Z1205 24),(R Z5317 u84 84),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u44 Z2198 44),(R (R Z5799 u42 42) u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3033,Z6704,Z3033,Z3033⟩⟩,⟨⟨(R u72 Z285 72),Z4416,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1410,(R (R Z5447 u42 42) u106 106),Z1410,Z1410⟩,⟨(R u109 Z2421 109),Z6008,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3291,(R Z6958 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z557,(R (R Z4596 u42 42) u106 106),Z557,Z557⟩,⟨(R u93 Z1590 93),Z5554,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),Z6214,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3491,Z7248,Z3491,Z3491⟩⟩,⟨⟨Z980,Z5212,Z980,Z980⟩,⟨(R u44 Z1832 44),(R (R Z5688 u42 42) u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2805,(R Z6510 u28 28),Z2805,Z2805⟩,⟨Z3767,(R (R Z7521 u28 28) u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4273 u84 84),(R Z7805 u104 104),(R u65 Z66 65)⟩,⟨(R u93 Z1292 93),(R Z5353 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z5842 u42 42) u106 106),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3052,(R Z6775 u119 119),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z331 72),Z4462,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1484 93),Z5470,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2499 49),Z6050,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3307,Z7054,Z3307,Z3307⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4656 u42 42) u106 106),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5580,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2653,Z6274,Z2653,Z2653⟩,⟨Z3564,Z7311,Z3564,Z3564⟩⟩,⟨⟨(R Z1013 u28 28),Z5234,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5708,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u119 119),Z6546,(R (R (R Z2889 u88 88) u104 104) u119 119),(R (R (R Z2889 u88 88) u104 104) u119 119)⟩,⟨Z3824,(R (R Z7545 u64 64) u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4331,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1349,(R Z5385 u84 84),Z1349,Z1349⟩,⟨(R u109 Z2318 109),Z5858,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3100,(R (R Z6838 u28 28) u64 64),Z3100,Z3100⟩⟩,⟨⟨Z406,Z4502,Z406,Z406⟩,⟨Z1500,Z5497,Z1500,Z1500⟩,⟨(R u113 Z2519 113),Z6090,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,(R Z7118 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4682,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1760 u106 106),Z5615,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2713 113),(R Z6386 u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3619,(R Z7351 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z1120,(R (R Z5270 u42 42) u106 106),Z1120,Z1120⟩,⟨Z1956,(R (R Z5737 u42 42) u106 106),Z1956,Z1956⟩,⟨(R Z2970 u42 42),Z6582,(R Z2970 u42 42),(R Z2970 u42 42)⟩,⟨Z3874,Z7591,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4374,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1385 u28 28),(R Z5412 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2357 109),Z5954,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3205,Z6887,Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4550,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1535 93),Z5527,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),Z6150,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3425,Z7205,Z3425,Z3425⟩⟩,⟨⟨Z926,Z4722,Z926,Z926⟩,⟨(R u103 Z1809 103),Z5645,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2770,Z6426,Z2770,Z2770⟩,⟨Z3677,(R Z7490 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u24 Z1154 24),Z5298,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u103 Z2029 103) u119 119),(R (R Z5772 u42 42) u106 106),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨Z3004,(R (R Z6628 u64 64) u104 104),Z3004,Z3004⟩,⟨Z4199,(R (R Z7704 u28 28) u64 64),Z4199,Z4199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4210,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u1 Z7 1)⟩,⟨Z1161,Z5303,Z1161,Z1161⟩,⟨(R Z2051 u39 39),Z5780,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z3012,(R Z6672 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z200 1),Z4387,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1392,Z5425,Z1392,Z1392⟩,⟨(R u45 Z2383 45),Z5976,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,(R Z6921 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4561 u42 42) u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1557 29),Z5536,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),Z6182,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,(R Z7216 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z932 u84 84),(R Z5193 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1821,Z5657,Z1821,Z1821⟩,⟨Z2775,(R Z6436 u119 119),Z2775,Z2775⟩,⟨Z3726,Z7496,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4247,Z7761,(R u1 Z39 1)⟩,⟨(R u24 Z1214 24),(R Z5323 u84 84),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2231,Z5807,Z2231,Z2231⟩,⟨Z3041,Z6738,Z3041,Z3041⟩⟩,⟨⟨Z300,Z4430,Z300,Z300⟩,⟨Z1446,Z5453,Z1446,Z1446⟩,⟨(R (R Z2459 u16 16) u64 64),Z6018,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3296,(R Z6993 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R Z562 u76 76),Z4610,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1595 93),(R (R Z5568 u42 42) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2605 113),Z6238,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3501,(R Z7264 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z988,Z5219,Z988,Z988⟩,⟨Z1837,Z5695,Z1837,Z1837⟩,⟨(R u24 Z2844 24),(R (R Z6520 u28 28) u119 119),(R u24 Z2844 24),(R u24 Z2844 24)⟩,⟨Z3794,Z7529,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4294 u84 84),(R Z7833 u119 119),(R u65 Z71 65)⟩,⟨(R Z1328 u28 28),(R (R (R Z5366 u42 42) u84 84) u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 (R Z2263 u42 42) 44),(R (R Z5847 u42 42) u106 106),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3079,Z6800,Z3079,Z3079⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4476,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1489 93),Z5477,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z6064,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3314,Z7082,Z3314,Z3314⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4663 u42 42) u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5585,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,(R Z6292 u64 64),Z2668,Z2668⟩,⟨Z3578,(R Z7319 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R u93 Z1076 93),Z5245,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5714,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2921 113),(R Z6556 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3848,(R Z7562 u119 119),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4342 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,(R (R (R Z5399 u42 42) u84 84) u106 106),Z1356,Z1356⟩,⟨(R u109 Z2323 109),Z5863,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6847 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z455,(R (R Z4526 u42 42) u106 106),Z455,Z455⟩,⟨(R u29 Z1505 29),Z5502,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R Z6100 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3353,(R Z7137 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4697,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1786 u39 39),(R (R Z5632 u42 42) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2743,Z6396,Z2743,Z2743⟩,⟨Z3637,(R Z7361 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z1139,Z5276,Z1139,Z1139⟩,⟨(R Z1973 u104 104),Z5743,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2983,Z6596,Z2983,Z2983⟩,⟨Z3880,(R Z7610 u104 104),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4220,(R (R Z7726 u28 28) u64 64),(R u65 Z22 65)⟩,⟨(R Z1195 u88 88),Z5307,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2056 u8 8),Z5785,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z3023,Z6682,Z3023,Z3023⟩⟩,⟨⟨Z247,Z4400,Z247,Z247⟩,⟨Z1401,Z5430,Z1401,Z1401⟩,⟨(R u45 Z2395 45),(R Z5988 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3237,(R Z6948 u28 28),Z3237,Z3237⟩⟩,⟨⟨Z531,Z4568,Z531,Z531⟩,⟨(R u29 Z1567 29),Z5542,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R Z6192 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,(R Z7238 u28 28),Z3460,Z3460⟩⟩,⟨⟨Z944,(R Z5199 u84 84),Z944,Z944⟩,⟨Z1825,Z5668,Z1825,Z1825⟩,⟨Z2779,(R Z6446 u64 64),Z2779,Z2779⟩,⟨Z3741,(R Z7512 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4252,(R (R Z7772 u104 104) u119 119),(R u1 Z43 1)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5334 u84 84),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2237 u108 108),Z5814,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3045,(R Z6756 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4444 u42 42) u106 106),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5460,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u49 Z2490 49),(R Z6026 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3300,(R Z7010 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4619,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u80 Z1642 80),Z5572,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2626 u119 119),(R Z6252 u28 28),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3521,(R Z7282 u64 64),Z3521,Z3521⟩⟩,⟨⟨(R u24 Z995 24),Z5225,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1854,Z5699,Z1854,Z1854⟩,⟨Z2852,(R Z6528 u28 28),Z2852,Z2852⟩,⟨Z3811,Z7537,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4306 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1335,(R (R (R Z5375 u42 42) u84 84) u106 106),Z1335,Z1335⟩,⟨(R u45 Z2304 45),(R (R Z5851 u42 42) u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3085,(R Z6810 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u103 Z345 103),Z4490,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1493 93),(R (R Z5490 u42 42) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R Z6072 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,(R Z7087 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4669 u42 42) u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1735,Z5595,Z1735,Z1735⟩,⟨(R Z2677 u84 84),(R Z6360 u28 28),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3595,(R Z7328 u119 119),Z3595,Z3595⟩⟩,⟨⟨Z1095,Z5253,Z1095,Z1095⟩,⟨Z1934,Z5722,Z1934,Z1934⟩,⟨Z2942,Z6564,Z2942,Z2942⟩,⟨Z3855,(R (R Z7580 u28 28) u104 104),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4350,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,(R Z5403 u84 84),Z1360,Z1360⟩,⟨Z2329,Z5867,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6857 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4537,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1509 29),Z5507,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2529 49),Z6130,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3373,(R (R Z7151 u64 64) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4706,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),(R (R Z5636 u42 42) u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2754,(R Z6408 u28 28),Z2754,Z2754⟩,⟨Z3644,(R Z7371 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z1144 u88 88),Z5282,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2016 103),(R (R Z5754 u42 42) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2993 u106 106),(R Z6610 u104 104),(R Z2993 u106 106),(R Z2993 u106 106)⟩,⟨Z3885,(R (R Z7629 u64 64) u119 119),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4230,Z7735,(R u65 Z27 65)⟩,⟨(R (R Z1199 u88 88) u119 119),Z5311,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R Z2133 u106 106),(R (R Z5796 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3030,(R Z6690 u119 119),Z3030,Z3030⟩⟩,⟨⟨(R Z270 u8 8),Z4410,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1407,Z5441,Z1407,Z1407⟩,⟨(R u109 Z2411 109),(R Z5998 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3260,Z6953,Z3260,Z3260⟩⟩,⟨⟨Z554,Z4588,Z554,Z554⟩,⟨(R u93 Z1581 93),Z5549,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2586 49),Z6200,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3467,(R Z7243 u28 28),Z3467,Z3467⟩⟩,⟨⟨Z960,Z5208,Z960,Z960⟩,⟨(R u44 Z1829 44),Z5677,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2785,(R Z6500 u28 28),Z2785,Z2785⟩,⟨Z3762,(R Z7517 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4262 u84 84),Z7789,(R u65 Z63 65)⟩,⟨(R u93 Z1281 93),(R Z5342 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2241,(R (R Z5839 u42 42) u106 106),Z2241,Z2241⟩,⟨Z3049,(R Z6768 u28 28),Z3049,Z3049⟩⟩,⟨⟨(R u72 Z328 72),Z4450,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1473 29),(R (R Z5466 u42 42) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2496 49),Z6038,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3304,Z7029,Z3304,Z3304⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4652 u42 42) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1654 u88 88),Z5577,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2650,(R Z6264 u104 104),Z2650,Z2650⟩,⟨Z3546,Z7307,Z3546,Z3546⟩⟩,⟨⟨(R u24 Z1002 24),Z5231,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1867 u104 104),Z5703,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2877,Z6536,Z2877,Z2877⟩,⟨Z3818,(R (R Z7542 u104 104) u119 119),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4318,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1346,(R Z5380 u84 84),Z1346,Z1346⟩,⟨(R u109 Z2315 109),Z5855,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3093,(R (R Z6831 u28 28) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4495,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1497 93),Z5494,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z6084,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3326,(R Z7094 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4676,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1751,Z5605,Z1751,Z1751⟩,⟨(R u49 Z2682 49),Z6380,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3615,(R (R Z7345 u28 28) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u24 Z1108 24),Z5264,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1943,(R (R Z5734 u42 42) u106 106),Z1943,Z1943⟩,⟨Z2964,(R Z6572 u104 104),Z2964,Z2964⟩,⟨Z3866,(R (R Z7587 u28 28) u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,Z4363,Z141,Z141⟩,⟨(R Z1382 u28 28),(R Z5409 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2337 45),Z5871,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3182 u64 64),Z6876,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4543,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1530 93),Z5516,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),(R Z6140 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3385,(R Z7180 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z906,Z4716,Z906,Z906⟩,⟨Z1799,Z5641,Z1799,Z1799⟩,⟨Z2764,Z6416,Z2764,Z2764⟩,⟨Z3651,Z7390,Z3651,Z3651⟩⟩,⟨⟨Z1148,(R (R Z5295 u42 42) u106 106),Z1148,Z1148⟩,⟨(R (R (R u103 Z2026 103) u104 104) u119 119),(R (R Z5769 u42 42) u106 106),(R (R (R u103 Z2026 103) u104 104) u119 119),(R (R (R u103 Z2026 103) u104 104) u119 119)⟩,⟨(R Z2997 u106 106),(R Z6618 u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩,⟨(R Z4190 u84 84),(R Z7695 u28 28),(R Z4190 u84 84),(R Z4190 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4240,(R (R Z7744 u104 104) u119 119),Z35⟩,⟨(R u24 Z1206 24),(R Z5318 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2199 44),(R (R Z5800 u42 42) u106 106),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3034,(R Z6708 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u72 Z286 72),Z4418,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1411,Z5448,Z1411,Z1411⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6010,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3292,(R Z6963 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z558,Z4598,Z558,Z558⟩,⟨(R u93 Z1591 93),Z5555,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),Z6216,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3495,(R Z7249 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5215 u42 42) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u44 Z1833 44),(R (R Z5689 u42 42) u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2810 u39 39),(R Z6512 u28 28),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3769,Z7522,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4274 u84 84),(R Z7806 u104 104),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5356 u42 42) u84 84) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R Z5843 u42 42) u106 106),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3054,(R Z6778 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u72 Z332 72),Z4466,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1485 93),Z5471,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2503 49),Z6052,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3308,Z7055,Z3308,Z3308⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4658 u42 42) u106 106),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5581,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2654,(R Z6278 u119 119),Z2654,Z2654⟩,⟨Z3566,(R Z7312 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z1042,(R (R Z5240 u42 42) u106 106),Z1042,Z1042⟩,⟨(R Z1894 u39 39),(R (R Z5710 u42 42) u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u119 119),Z6548,(R (R (R Z2890 u88 88) u104 104) u119 119),(R (R (R Z2890 u88 88) u104 104) u119 119)⟩,⟨Z3825,(R Z7553 u119 119),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4332,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1352,(R Z5386 u84 84),Z1352,Z1352⟩,⟨(R u109 Z2319 109),Z5859,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3101 u108 108),Z6839,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4506,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),Z5498,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),Z6092,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3339,(R (R Z7120 u28 28) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z830,Z4686,Z830,Z830⟩,⟨Z1761,Z5616,Z1761,Z1761⟩,⟨(R u113 Z2714 113),(R Z6388 u119 119),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3620,(R (R Z7352 u28 28) u64 64),Z3620,Z3620⟩⟩,⟨⟨Z1127,Z5271,Z1127,Z1127⟩,⟨Z1967,Z5739,Z1967,Z1967⟩,⟨(R Z2972 u42 42),Z6584,(R Z2972 u42 42),(R Z2972 u42 42)⟩,⟨Z3875,(R Z7597 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4376,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1388,(R Z5416 u84 84),Z1388,Z1388⟩,⟨(R u109 Z2358 109),Z5956,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3206,(R Z6893 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z512,Z4553,Z512,Z512⟩,⟨Z1553,Z5528,Z1553,Z1553⟩,⟨(R u113 Z2553 113),(R Z6168 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3433,Z7206,Z3433,Z3433⟩⟩,⟨⟨Z927,Z4724,Z927,Z927⟩,⟨Z1815,Z5646,Z1815,Z1815⟩,⟨Z2771,Z6428,Z2771,Z2771⟩,⟨Z3689,Z7491,Z3689,Z3689⟩⟩,⟨⟨(R u24 Z1155 24),Z5299,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2041,(R (R Z5773 u42 42) u106 106),Z2041,Z2041⟩,⟨Z3005,Z6654,Z3005,Z3005⟩,⟨Z4200,(R (R Z7706 u28 28) u104 104),Z4200,Z4200⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29730 ok29730)
