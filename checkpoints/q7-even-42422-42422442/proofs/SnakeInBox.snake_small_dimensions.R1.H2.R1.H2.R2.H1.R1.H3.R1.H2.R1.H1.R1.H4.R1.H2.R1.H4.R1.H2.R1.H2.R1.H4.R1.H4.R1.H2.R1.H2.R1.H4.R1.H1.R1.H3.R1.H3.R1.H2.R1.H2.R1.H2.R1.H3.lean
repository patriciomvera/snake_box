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
private def s29117 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15034024131) (lf 57349) (lf 57349)) (node (lf 7583834153) (lf 123159665180736) (lf 7583834153) (lf 7583834153)) (node (lf 2089183) (lf 138005084799056) (lf 2089183) (lf 2089183)) (node (lf 9445881521099734106334) (lf 134152767570000) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2885804043) (lf 7084369466302363254814) (lf 2885804043) (lf 2885804043)) (node (lf 136902151184567) (lf 138001058430984) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577798375) (lf 140747421614092) (lf 16577798375) (lf 16577798375)) (lf 3178789)) (node (node (lf 118209782145171) (lf 15034023976) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028284) (lf 85222218694678) (lf 175926223028284) (lf 175926223028284)) (node (lf 1957999) (lf 140747555897366) (lf 1957999) (lf 1957999)) (lf 3309943)) (node (node (lf 8486322024707295297670) (lf 9371810776238875213870) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 1130512369261789222) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 7231871364596804927524) (lf 2023543) (lf 2023543)) (lf 123156846370860))) (node (node (node (lf 1597587) (lf 138552827412547) (lf 1597587) (lf 1597587)) (node (lf 1387172460931489842) (lf 1080976074177642572) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1925349) (lf 1130537662861443182) (lf 1925349) (lf 1925349)) (node (lf 141304224751841) (lf 140750776565830) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1171471) (lf 1080973872335814686) (lf 1171471) (lf 1171471)) (node (lf 1564843) (lf 1130538755527983112) (lf 1564843) (lf 1564843)) (node (lf 136905372803303) (lf 1153012773467504652) (lf 136905372803303) (lf 136905372803303)) (lf 3359031)) (node (node (lf 2326540) (lf 138555109113896) (lf 2326540) (lf 2326540)) (node (lf 1728707) (lf 129752775164012) (lf 1728707) (lf 1728707)) (node (lf 140203773452463) (lf 127555698065512) (lf 140203773452463) (lf 140203773452463)) (lf 89620801191966)) (node (node (lf 15772000427) (lf 1144037462332391470) (lf 15772000427) (lf 15772000427)) (node (lf 130856783528078) (lf 108864000450630) (lf 130856783528078) (lf 130856783528078)) (node (lf 140204310192311) (lf 882795692287361060) (lf 140204310192311) (lf 140204310192311)) (lf 123158389964846))) (node (node (node (lf 11074183301) (lf 1144046257687216240) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759972) (lf 1135030265090900044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852597349) (lf 828752500516749320) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 9076870070726705397868) (lf 3195139) (lf 3195139))) (node (node (lf 10671480971) (lf 9298239963929923944478) (lf 10671480971) (lf 10671480971)) (node (lf 8389107765) (lf 891797947766325260) (lf 8389107765) (lf 8389107765)) (node (lf 16040943819) (lf 6051207674188580175886) (lf 16040943819) (lf 16040943819)) (lf 3211591)) (node (node (lf 15033958558) (lf 1116998272247398444) (lf 15033958558) (lf 15033958558)) (node (lf 1468229558381068294) (lf 1071941933532561430) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 141303419363565) (lf 140753327259756) (lf 141303419363565) (lf 141303419363565)) (lf 136350045593630)) (node (node (lf 846771849111306380) (lf 136354475704372) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 999917328870719638) (lf 107762542051396) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641238713) (lf 8707908128071660404772) (lf 136905641238713) (lf 136905641238713)) (lf 864791194952532022))) (node (node (node (lf 11208302727) (lf 1144001175226744862) (lf 11208302727) (lf 11208302727)) (node (lf 101717107859607) (lf 1144046261780856944) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443547845) (lf 1153030365385375752) (lf 16443547845) (lf 16443547845)) (lf 3260687)) (node (node (lf 7748434236364146507923) (lf 1135002771930857512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309023) (lf 747682759824424974) (lf 4228309023) (lf 4228309023)) (node (lf 139104396091621) (lf 101164599869454) (lf 139104396091621) (lf 139104396091621)) (lf 3178857)) (node (node (lf 1026919682631049378) (lf 136354475638828) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1044945627757707400) (lf 1044925283906158628) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224480056519836713138) (lf 101165136740374) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 131954482479144)) (node (node (lf 131404458746023) (lf 136354475720758) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728715) (lf 1130533262130511942) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347516) (lf 1071947978161913894) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 123158188548160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158994116684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691421747) (lf 1144031965982212160) (lf 3691421747) (lf 3691421747)) (node (lf 17248821469) (lf 1130533264412213352) (lf 17248821469) (lf 17248821469)) (node (lf 9408965512754617893054) (lf 140753059119208) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1155085) (lf 1116992773749653534) (lf 1155085) (lf 1155085)) (node (lf 136351858475188) (lf 1130512367248523272) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040911047) (lf 1153003977374351372) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 118209782145159) (lf 139651399532584) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559225) (lf 91269868191782) (lf 12953559225) (lf 12953559225)) (node (lf 16175194347) (lf 90169886244900) (lf 16175194347) (lf 16175194347)) (lf 3219847)) (node (node (lf 2751782921) (lf 1080973873409556526) (lf 2751782921) (lf 2751782921)) (node (lf 990904631520952460) (lf 1130531060959739942) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905775538359) (lf 8707610890496253411364) (lf 136905775538359) (lf 136905775538359)) (lf 1135001675037114412))) (node (node (node (lf 2483101701) (lf 131956428636227) (lf 2483101701) (lf 2483101701)) (node (lf 99517816152213) (lf 131956429357168) (lf 99517816152213) (lf 99517816152213)) (node (lf 1925351) (lf 140753998405750) (lf 1925351) (lf 1925351)) (node (lf 141304224555201) (lf 1071984262045827152) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1215997190170861578) (lf 1008918477320847390) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1466523) (lf 1130481581190922252) (lf 1466523) (lf 1466523)) (node (lf 136904835899593) (lf 140749837533196) (lf 136904835899593) (lf 136904835899593)) (lf 3391803)) (node (node (lf 1302559) (lf 1008901985585709100) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 138005085061236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1974385) (lf 135252279459958) (lf 1974385) (lf 1974385)) (lf 819744752982736926)) (node (node (lf 1417261) (lf 1008911881727377460) (lf 1417261) (lf 1417261)) (node (lf 22549241932) (lf 127555698122856) (lf 22549241932) (lf 22549241932)) (node (lf 9372063017957968232630) (lf 891802891542118436) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1135002774548742190))) (node (node (node (lf 1006706695) (lf 139654620758083) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424645268) (lf 9372026965513663807564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7315693637) (lf 828753600028393480) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 11745222791) (lf 783720896249823272) (lf 11745222791) (lf 11745222791)) (node (lf 12953559221) (lf 1044920335097200652) (lf 12953559221) (lf 12953559221)) (node (lf 68726792478797) (lf 1153003977508569102) (lf 68726792478797) (lf 68726792478797)) (lf 3342663)) (node (node (lf 1351843) (lf 123158725492780) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 140747555692566) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153054011731837160) (lf 828752501456273430) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 94568939094056)) (node (node (lf 8707709974640019669132) (lf 963875885587890230) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798001593970114710) (lf 1062957274601717828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933496) (lf 9076861023945032040484) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 123157517459510))) (node (node (node (lf 13355835527) (lf 1116987276191432734) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418983) (lf 1144050660901109872) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892455) (lf 140746615816200) (lf 1892455) (lf 1892455)) (lf 3424537)) (node (node (lf 98966046916740) (lf 1135006070465789992) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341855) (lf 1130511268139532302) (lf 8523341855) (lf 8523341855)) (node (lf 139104396091565) (lf 891790796914212878) (lf 139104396091565) (lf 139104396091565)) (lf 3342697)) (node (node (lf 1368103) (lf 1144050656337707052) (lf 1368103) (lf 1368103)) (node (lf 1679563) (lf 1071946881670430756) (lf 1679563) (lf 1679563)) (node (lf 136905641320629) (lf 140749837615126) (lf 136905641320629) (lf 136905641320629)) (lf 138551552344104)) (node (node (lf 1071952929991475342) (lf 918844288031883328) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663131) (lf 1130537660177088582) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131228) (lf 1153049059096592422) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 136352328081472)))) (node (node (node (node (lf 1597573) (lf 1144026466477916236) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 1144037463540351040) (lf 12282388627) (lf 12282388627)) (node (lf 942181) (lf 140754334580840) (lf 942181) (lf 942181)) (node (lf 141304359002305) (lf 891820483728162884) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 9887797121270128132100) (lf 7527136360068471586846) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 417835) (lf 1130531058946473992) (lf 417835) (lf 417835)) (node (lf 15503777959) (lf 7305649320498383061004) (lf 15503777959) (lf 15503777959)) (lf 3244331)) (node (node (lf 963870385950048390) (lf 15034138664) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231151800) (lf 16845832340) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507192058031) (lf 101166211039270) (lf 132507192058031) (lf 132507192058031)) (lf 3441021)) (node (node (lf 7046766629) (lf 1008918478394589230) (lf 7046766629) (lf 7046766629)) (node (lf 1062970472097415308) (lf 1130534359494672422) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136905775440087) (lf 882806693040783396) (lf 136905775440087) (lf 136905775440087)) (lf 810743601377476654))) (node (node (node (lf 4630814725) (lf 16644833475) (lf 4630814725) (lf 4630814725)) (node (lf 103916265447573) (lf 1135039060915486832) (lf 103916265447573) (lf 103916265447573)) (node (lf 1990891) (lf 8781289765007005958152) (lf 1990891) (lf 1990891)) (node (lf 141303419248833) (lf 1071986461069115472) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1171595) (lf 136353804435486) (lf 1171595) (lf 1171595)) (node (lf 9224227824150015983770) (lf 738675560435449868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1080992019110461640) (lf 1044912086343876620) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408193)) (node (node (lf 10671546511) (lf 1008905284120641580) (lf 10671546511) (lf 10671546511)) (node (lf 918844288368394372) (lf 1130494776001740822) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129856913489) (lf 108861583917126) (lf 62129856913489) (lf 62129856913489)) (lf 109961766527006)) (node (node (lf 7315234829) (lf 123158725558324) (lf 7315234829) (lf 7315234829)) (node (lf 16309215443) (lf 130854233006190) (lf 16309215443) (lf 16309215443)) (node (lf 141303956300021) (lf 9076689887159191650340) (lf 141303956300021) (lf 141303956300021)) (lf 864790095440904244))) (node (node (node (lf 1543626759) (lf 1144052856904466556) (lf 1543626759) (lf 1543626759)) (node (lf 11437260579116744491030) (lf 138553499238524) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6778560549) (lf 882806691161735176) (lf 6778560549) (lf 6778560549)) (lf 3227913)) (node (node (lf 1171593) (lf 123156845396008) (lf 1171593) (lf 1171593)) (node (lf 16980091061) (lf 1071941932861472780) (lf 16980091061) (lf 16980091061)) (node (lf 68726792429645) (lf 7305649321597894688782) (lf 68726792429645) (lf 68726792429645)) (lf 3359067)) (node (node (lf 1351717) (lf 963882481986666540) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 101166076878884) (lf 15503777927) (lf 15503777927)) (node (lf 140753663525096) (lf 8560027923010472411158) (lf 140753663525096) (lf 140753663525096)) (lf 105564055535656)) (node (node (lf 3154468879) (lf 123158725574710) (lf 3154468879) (lf 3154468879)) (node (lf 1810643) (lf 1130537660042870852) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 101166210482214) (lf 1040507) (lf 1040507)) (lf 136351656992822))) (node (node (node (lf 7305658333200028598407) (lf 900815593589293086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7010591510958326464662) (lf 698136016694919176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047274535) (lf 1153052355618258952) (lf 7047274535) (lf 7047274535)) (lf 3473693)) (node (node (lf 2080563219) (lf 123157516566568) (lf 2080563219) (lf 2080563219)) (node (lf 17114341567) (lf 137998239399950) (lf 17114341567) (lf 17114341567)) (node (lf 130307497500845) (lf 140747018469390) (lf 130307497500845) (lf 130307497500845)) (lf 3162479)) (node (node (lf 88859811120682653817520134) (lf 7527091332868290822190) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663115) (lf 1130538757407031332) (lf 1663115) (lf 1663115)) (node (lf 136905641205941) (lf 1044917583902015510) (lf 136905641205941) (lf 136905641205941)) (lf 878297596391964716)) (node (node (lf 4362461229) (lf 136352865189952) (lf 4362461229) (lf 4362461229)) (node (lf 16980353229) (lf 140754334302278) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 107764488208452) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1135012667535679552)))) (node (node (node (node (lf 1597575) (lf 131955757547587) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 1135043458425126976) (lf 1482805) (lf 1482805)) (node (lf 942187) (lf 1108015261108060268) (lf 942187) (lf 942187)) (node (lf 141304358904033) (lf 1153051260133146692) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 13758472325) (lf 1116998271307874334) (lf 13758472325) (lf 13758472325)) (node (lf 1548459) (lf 1130534357481406472) (lf 1548459) (lf 1548459)) (node (lf 13282160193960349040680) (lf 9002749775282748817420) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3244337)) (node (node (lf 1302683) (lf 16644833320) (lf 1302683) (lf 1302683)) (node (lf 680003) (lf 138001998053446) (lf 680003) (lf 680003)) (node (lf 17114718443) (lf 140748629639206) (lf 17114718443) (lf 17114718443)) (lf 3383707)) (node (node (lf 3154485291) (lf 1144031964774252590) (lf 3154485291) (lf 3154485291)) (node (lf 16040648847) (lf 140748629696550) (lf 16040648847) (lf 16040648847)) (node (lf 140204310421687) (lf 1062950678135930916) (lf 140204310421687) (lf 140204310421687)) (lf 918841538044854318))) (node (node (node (lf 13221568645) (lf 139653010448510) (lf 13221568645) (lf 13221568645)) (node (lf 103915996881045) (lf 1144052857240010876) (lf 103915996881045) (lf 103915996881045)) (node (lf 1990819) (lf 140747421581320) (lf 1990819) (lf 1990819)) (node (lf 9482770504547611443392) (lf 140753863868496) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 11745353871) (lf 136354475524126) (lf 11745353871) (lf 11745353871)) (node (lf 532541) (lf 101165472776204) (lf 532541) (lf 532541)) (node (lf 7449976939) (lf 9076861010750892507148) (lf 7449976939) (lf 7449976939)) (lf 3195205)) (node (node (lf 8191210140077751713934) (lf 7527136367765052981292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 85222218137622) (lf 1630279) (lf 1630279)) (node (lf 7584194665) (lf 17181081680) (lf 7584194665) (lf 7584194665)) (lf 123155906060318)) (node (node (lf 130303739125925) (lf 8855355988668131672116) (lf 130303739125925) (lf 130303739125925)) (node (lf 958533) (lf 17181376635) (lf 958533) (lf 958533)) (node (lf 141303956299961) (lf 1071946878650286116) (lf 141303956299961) (lf 141303956299961)) (lf 1080962877555081268))) (node (node (node (lf 4764917767) (lf 918821190502776862) (lf 4764917767) (lf 4764917767)) (node (lf 101717107957911) (lf 139654621479038) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638241445) (lf 1062950676256882696) (lf 15638241445) (lf 15638241445)) (lf 3244301)) (node (node (lf 10134659219) (lf 109962840096808) (lf 10134659219) (lf 10134659219)) (node (lf 4362592303) (lf 1107970729880502284) (lf 4362592303) (lf 4362592303)) (node (lf 132507057873101) (lf 8781388847497343172622) (lf 132507057873101) (lf 132507057873101)) (lf 3162467)) (node (node (lf 99517413499013) (lf 123159665016876) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147913) (lf 891802896575283236) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443662515) (lf 747680006884605974) (lf 16443662515) (lf 16443662515)) (lf 112163272884264)) (node (node (lf 25841409253391) (lf 136353804632118) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827027) (lf 138001997496390) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 882796791798988838) (lf 2056427) (lf 2056427)) (lf 109964048228416))) (node (node (node (lf 13490004101) (lf 9371729702649489375262) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651826838) (lf 1130493675550572552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986798663) (lf 738671712144752652) (lf 7986798663) (lf 7986798663)) (lf 3408159)) (node (node (lf 30238650327059) (lf 123158187737128) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226783) (lf 1071941932995690510) (lf 12819226783) (lf 12819226783)) (node (lf 8855504637150434525356) (lf 738672812193251350) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3482023)) (node (node (lf 819750800901554310) (lf 900825490267832366) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 138001058676774) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135043461982863540) (lf 9076861016248450646038) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 918828892922937388)) (node (node (lf 7583834159) (lf 1008918479602548800) (lf 7583834159) (lf 7583834159)) (node (lf 17114603743) (lf 138004547862608) (lf 17114603743) (lf 17114603743)) (node (lf 115457101795695841518534718) (lf 140750777417798) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 112163609403468))))) (node (node (node (node (node (lf 90117) (lf 16644636867) (lf 90117) (lf 90117)) (node (lf 1369129474180087848) (lf 1080981571198910528) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1826975) (lf 138005219033168) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106302) (lf 17181376592) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 9597722763) (lf 900819991635869726) (lf 9597722763) (lf 9597722763)) (node (lf 136902151184565) (lf 882790748243132424) (lf 136902151184565) (lf 136902151184565)) (node (lf 15638257863) (lf 6051207673089068548108) (lf 15638257863) (lf 15638257863)) (lf 3195173)) (node (node (lf 100615985488007) (lf 131954818023464) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575609) (lf 82473305202710) (lf 12953575609) (lf 12953575609)) (node (lf 69826572574767) (lf 101166076821540) (lf 69826572574767) (lf 69826572574767)) (lf 3342711)) (node (node (lf 2751782949) (lf 918844286823923758) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629957) (lf 91269867634726) (lf 130306960629957) (lf 130306960629957)) (node (lf 1684411689229664310) (lf 7305658340891777351716) (lf 1684411689229664310) (lf 1684411689229664310)) (lf 123158389948460))) (node (node (node (lf 7158066364012550996100) (lf 139652339359870) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387172460931489828) (lf 15034138824) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 1990885) (lf 1108016360619688046) (lf 1990885) (lf 1990885)) (node (lf 141304224751809) (lf 9076861042636729712710) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 9961448981879698046982) (lf 136352864911390) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564827) (lf 140747891343368) (lf 1564827) (lf 1564827)) (node (lf 132506789404873) (lf 882806691430170636) (lf 132506789404873) (lf 132506789404873)) (lf 3408183)) (node (node (lf 2326588) (lf 1144052852273938472) (lf 2326588) (lf 2326588)) (node (lf 1613893) (lf 129752305197164) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 129754721321068) (lf 16040911023) (lf 16040911023)) (lf 774708756708950046)) (node (node (lf 11745452171) (lf 1008906384169156660) (lf 11745452171) (lf 11745452171)) (node (lf 130856783495310) (lf 138001998348358) (lf 130856783495310) (lf 130856783495310)) (node (lf 135805189939383) (lf 8560172045895129923620) (lf 135805189939383) (lf 135805189939383)) (lf 1080959579020197934))) (node (node (node (lf 13221666949) (lf 138555109433468) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759956) (lf 1144037464345657420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7047258181) (lf 738665111048454152) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 9076897092324469669996) (lf 3219847) (lf 3219847))) (node (node (lf 11745222795) (lf 9372026940224896368670) (lf 11745222795) (lf 11745222795)) (node (lf 499757) (lf 1130512367516958732) (lf 499757) (lf 499757)) (node (lf 16040943787) (lf 6124994650483552600078) (lf 16040943787) (lf 16040943787)) (lf 3227975)) (node (node (lf 303139) (lf 9371810775139363586092) (lf 303139) (lf 303139)) (node (lf 14430052551) (lf 1098963531296833558) (lf 14430052551) (lf 14430052551)) (node (lf 141303419363561) (lf 140753461477486) (lf 141303419363561) (lf 141303419363561)) (lf 1134996726899245086)) (node (node (lf 1062952877763674276) (lf 1135030263480287284) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1108007568553951382) (lf 138001863278660) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956185273) (lf 8781695104366632828964) (lf 141303956185273) (lf 141303956185273)) (lf 918834390481076278))) (node (node (node (lf 13355786375) (lf 7527046288075924013086) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669479) (lf 138555109933180) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443547813) (lf 1044909887320621064) (lf 16443547813) (lf 16443547813)) (lf 3293455)) (node (node (lf 98966046916740) (lf 109963242799144) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341879) (lf 1130494775464869902) (lf 8523341879) (lf 8523341879)) (node (lf 132507057823949) (lf 140749837549582) (lf 132507057823949) (lf 132507057823949)) (lf 3211625)) (node (node (lf 1026915284114751620) (lf 1135030262943416364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044945627757707400) (lf 1130531060825522212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007157) (lf 1044936278686892054) (lf 2007157) (lf 2007157)) (lf 16644333608)) (node (node (lf 131403384938639) (lf 1135030263614505014) (lf 131403384938639) (lf 131403384938639)) (node (lf 2056403) (lf 1071965573368102982) (lf 2056403) (lf 2056403)) (node (lf 141304224719085) (lf 1098969576328790054) (lf 141304224719085) (lf 141304224719085)) (lf 123158187761728)))) (node (node (node (node (lf 1106053) (lf 1080976073842098252) (lf 1106053) (lf 1106053)) (node (lf 12282405043) (lf 1080987068757049408) (lf 12282405043) (lf 12282405043)) (node (lf 140752589668572) (lf 1071984265065775208) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002361) (lf 1108015263054217324) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 5167489035) (lf 9297978755151535980574) (lf 5167489035) (lf 5167489035)) (node (lf 136352328261814) (lf 85221278613512) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911015) (lf 6125057699778824273932) (lf 16040911015) (lf 16040911015)) (lf 3227943)) (node (node (lf 819742003734659206) (lf 123158993141800) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197728441) (lf 137999850569766) (lf 141300197728441) (lf 141300197728441)) (node (lf 132507192090799) (lf 1044925283436396580) (lf 132507192090799) (lf 132507192090799)) (lf 3375485)) (node (node (lf 7046766631) (lf 1135017068938100782) (lf 7046766631) (lf 7046766631)) (node (lf 1062962225558880396) (lf 1062940781927301158) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140204444672231) (lf 8781397866791225835556) (lf 140204444672231) (lf 140204444672231)) (lf 1135014320024813612))) (node (node (node (lf 4630585349) (lf 131956429316208) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573477) (lf 16644833480) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990887) (lf 140754334695542) (lf 1990887) (lf 1990887)) (node (lf 141303956250849) (lf 1099005860212703312) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1215997190170861574) (lf 8855355976573503766558) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 2056371) (lf 85222084411404) (lf 2056371) (lf 2056371)) (node (lf 136905372803273) (lf 882782498147827724) (lf 136905372803273) (lf 136905372803273)) (lf 3506491)) (node (node (lf 1288063580368977934) (lf 9297942734051098345516) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125907571875973) (lf 17181139092) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856946281) (lf 17181376660) (lf 62129856946281) (lf 62129856946281)) (lf 819741998096760862)) (node (node (lf 3020251173) (lf 8855301945472603127860) (lf 3020251173) (lf 3020251173)) (node (lf 184725470322764) (lf 138004280049768) (lf 184725470322764) (lf 184725470322764)) (node (lf 9150697582724241866934) (lf 8560181053094384680996) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1135014320159031342))) (node (node (node (lf 1543577607) (lf 139654621323390) (lf 1543577607) (lf 1543577607)) (node (lf 1499191) (lf 9372081008709192351820) (lf 1499191) (lf 1499191)) (node (lf 7315693605) (lf 747672310303211528) (lf 7315693605) (lf 7315693605)) (lf 3547567)) (node (node (lf 11745353871) (lf 109962705862696) (lf 11745353871) (lf 11745353871)) (node (lf 12953559213) (lf 1130531059214909452) (lf 12953559213) (lf 12953559213)) (node (lf 68727060930637) (lf 6125057700878335901710) (lf 68727060930637) (lf 68727060930637)) (lf 3178833)) (node (node (lf 1368227) (lf 1080973873275338796) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 140754333909014) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507124990184) (lf 7231862349700968775702) (lf 132507124990184) (lf 132507124990184)) (lf 107213926793256)) (node (node (lf 1062952877763625100) (lf 1008911881861595190) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1007711) (lf 1130533261996294212) (lf 1007711) (lf 1007711)) (node (lf 1153058410315186360) (lf 1153051257985663012) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 123157516673078))) (node (node (node (lf 11208417415) (lf 9297933719155262193694) (lf 11208417415) (lf 11208417415)) (node (lf 135802505322663) (lf 9372081028500401651824) (lf 135802505322663) (lf 135802505322663)) (node (lf 7449944167) (lf 1153049057083326472) (lf 7449944167) (lf 7449944167)) (lf 3375389)) (node (node (lf 98966046916740) (lf 864791188308672552) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575607) (lf 891797947900542990) (lf 12953575607) (lf 12953575607)) (node (lf 132507057627309) (lf 1044913185855504398) (lf 132507057627309) (lf 132507057627309)) (lf 3195245)) (node (node (lf 30239724216359) (lf 9372080991117006307372) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772262603) (lf 1130534359360454692) (lf 15772262603) (lf 15772262603)) (node (lf 139104664576181) (lf 1153029266813255702) (lf 139104664576181) (lf 139104664576181)) (lf 139648916504616)) (node (node (lf 1071961176664260750) (lf 117661167517760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956932425629850) (lf 1107994370387132486) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131196) (lf 9076861025044543668262) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 136352327295040)))) (node (node (node (node (lf 1138823) (lf 15034138691) (lf 1138823) (lf 1138823)) (node (lf 16308953267) (lf 1117024661869035584) (lf 16308953267) (lf 16308953267)) (node (lf 827459) (lf 1071986464089030764) (lf 827459) (lf 827459)) (node (lf 141304358969585) (lf 140750642348100) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11610988683) (lf 963875883977277470) (lf 11610988683) (lf 11610988683)) (node (lf 11585104751533025017898) (lf 1062934733338279944) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1908841) (lf 738667310071709708) (lf 1908841) (lf 1908841)) (lf 3457325)) (node (node (lf 963870386419851398) (lf 131955757547560) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 565315) (lf 107762542608452) (lf 565315) (lf 565315)) (node (lf 17114734831) (lf 91269397872678) (lf 17114734831) (lf 17114734831)) (lf 3506557)) (node (node (lf 57727112224777) (lf 8855355985369596788782) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040681671) (lf 1098969578946330662) (lf 16040681671) (lf 16040681671)) (node (lf 136905775440055) (lf 891813892295540772) (lf 136905775440055) (lf 136905775440055)) (lf 819750800632234030))) (node (node (node (lf 9463472261) (lf 138553498820732) (lf 9463472261) (lf 9463472261)) (node (lf 101716973625493) (lf 1144046260170244208) (lf 101716973625493) (lf 101716973625493)) (node (lf 1925315) (lf 747678911131074568) (lf 1925315) (lf 1925315)) (node (lf 9482770506747171700960) (lf 1108015258624950352) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 10671480967) (lf 1135024764445753374) (lf 10671480967) (lf 10671480967)) (node (lf 1548349) (lf 1130493675819008012) (lf 1548349) (lf 1548349)) (node (lf 1117020816129425608) (lf 1098955282677628940) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3522881)) (node (node (lf 12819095703) (lf 9297969755648862617644) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 138001058545686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584211049) (lf 140750777122886) (lf 7584211049) (lf 7584211049)) (lf 109964250300446)) (node (node (lf 59926403915789) (lf 136352865091636) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 138004682702958) (lf 14430134419) (lf 14430134419)) (node (lf 136905775554793) (lf 1153030367264423972) (lf 136905775554793) (lf 136905775554793)) (lf 117659825102900))) (node (node (node (lf 2617368583) (lf 774706000279437342) (lf 2617368583) (lf 2617368583)) (node (lf 11437512784544503578662) (lf 139653010866302) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15906709733) (lf 891813890416492552) (lf 15906709733) (lf 15906709733)) (lf 3293449)) (node (node (lf 1155209) (lf 1080958476085461032) (lf 1155209) (lf 1155209)) (node (lf 16980091053) (lf 1130534357749841932) (lf 16980091053) (lf 16980091053)) (node (lf 68726792233005) (lf 738668409583337486) (lf 68726792233005) (lf 68726792233005)) (lf 3539291)) (node (node (lf 29140078370853) (lf 1008918478260371500) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 138001058660388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986913395) (lf 8781388851895389683734) (lf 7986913395) (lf 7986913395)) (lf 13423108136)) (node (node (lf 3154436111) (lf 1008918478931460150) (lf 3154436111) (lf 3154436111)) (node (lf 1810635) (lf 1130538759554515012) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 1044936279760633894) (lf 2072827) (lf 2072827)) (lf 1135007172595253302))) (node (node (node (lf 1122313) (lf 963865988372480030) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 1130481580922486792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986864231) (lf 6051171644292049518604) (lf 7986864231) (lf 7986864231)) (lf 3490077)) (node (node (lf 3691175955) (lf 1080963973643681832) (lf 3691175955) (lf 3691175955)) (node (lf 12819292335) (lf 1044920335231418382) (lf 12819292335) (lf 12819292335)) (node (lf 139104127393965) (lf 1153049057485979662) (lf 139104127393965) (lf 139104127393965)) (lf 3244399)) (node (node (lf 88859811120685952352403462) (lf 963870387492798510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772246155) (lf 140748495478820) (lf 15772246155) (lf 15772246155)) (node (lf 139104664461493) (lf 1107967979624726550) (lf 139104664461493) (lf 139104664461493)) (lf 810742501865848876)) (node (node (lf 7583686701) (lf 1135017070146060352) (lf 7583686701) (lf 7583686701)) (node (lf 8523603999) (lf 127553751547984) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902529086) (lf 1062957276547874884) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1144019869408149568)))) (node (node (node (node (lf 1204363) (lf 16644751523) (lf 1204363) (lf 1204363)) (node (lf 64324987412517) (lf 1144050657679884352) (lf 64324987412517) (lf 64324987412517)) (node (lf 942115) (lf 1130538762238869612) (lf 942115) (lf 942115)) (node (lf 141304358904001) (lf 1044943972181082182) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 13758734477) (lf 9298023791147809767454) (lf 13758734477) (lf 13758734477)) (node (lf 1548443) (lf 1098963530357309448) (lf 1548443) (lf 1548443)) (node (lf 1621353597059760168) (lf 9076536751577721241612) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3375413)) (node (node (lf 1269907) (lf 138553498501160) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 10403086416) (lf 1614019) (lf 1614019)) (node (lf 140203773485231) (lf 107764488765508) (lf 140203773485231) (lf 140203773485231)) (lf 3408255)) (node (node (lf 90068884478223274941366282) (lf 1080987067549089838) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130856783528134) (lf 140754334040102) (lf 130856783528134) (lf 130856783528134)) (node (lf 135805995245751) (lf 1071957877390688292) (lf 135805995245751) (lf 135805995245751)) (lf 117659421663278))) (node (node (node (lf 10000375941) (lf 139653010145347) (lf 10000375941) (lf 10000375941)) (node (lf 134702859460757) (lf 1080981572004216908) (lf 134702859460757) (lf 134702859460757)) (node (lf 8929278100447367282850) (lf 828744803935240200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9482761497348356702400) (lf 8781713156148537688168) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1302671) (lf 1135030262003892254) (lf 1302671) (lf 1302671)) (node (lf 8389140541) (lf 138001058463756) (lf 8389140541) (lf 8389140541)) (node (lf 7449960491) (lf 738671712278970382) (lf 7449960491) (lf 7449960491)) (lf 3227973)) (node (node (lf 1581215) (lf 963875884916801580) (lf 1581215) (lf 1581215)) (node (lf 179227241013314) (lf 137998776270870) (lf 179227241013314) (lf 179227241013314)) (node (lf 7584194641) (lf 1099005862360285288) (lf 7584194641) (lf 7584194641)) (lf 123158389833758)) (node (node (lf 130303739125901) (lf 123159665082420) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804116164759) (lf 17181925560) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456441) (lf 1098968476817162276) (lf 136905775456441) (lf 136905775456441)) (lf 136351522775092))) (node (node (node (lf 4765048839) (lf 123155905839134) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669491) (lf 1144052858179534972) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443613413) (lf 1071957875511640072) (lf 16443613413) (lf 16443613413)) (lf 3162383)) (node (node (lf 12013707411) (lf 918829986595848232) (lf 12013707411) (lf 12013707411)) (node (lf 4362592287) (lf 140754333827084) (lf 4362592287) (lf 4362592287)) (node (lf 132507057873069) (lf 1153011674090078222) (lf 132507057873069) (lf 132507057873069)) (lf 3195235)) (node (node (lf 125906229502117) (lf 136353804550188) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595131529) (lf 1130512369127571492) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880275) (lf 8781397859094644441110) (lf 16577880275) (lf 16577880275)) (lf 15033720872)) (node (node (lf 61026049810447) (lf 1135024766056366134) (lf 61026049810447) (lf 61026049810447)) (node (lf 1827019) (lf 1044943975603830854) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 1153029267886997542) (lf 2072701) (lf 2072701)) (lf 109964250579008))) (node (node (node (lf 109960357789828) (lf 900818892124225566) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653868811560468630) (lf 747682759421771784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986798631) (lf 101165003014156) (lf 7986798631) (lf 7986798631)) (lf 3440927)) (node (node (lf 10256632915856606773254) (lf 136352327270440) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114325167) (lf 1130534357884059662) (lf 17114325167) (lf 17114325167)) (node (lf 9298240007368015970476) (lf 747680011448008726) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3162487)) (node (node (lf 1035927981531652258) (lf 1008911881324724270) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928820162573) (lf 882796796832153638) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117027414004498612) (lf 1153051257046138902) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 918841537910636588)) (node (node (lf 4362444841) (lf 8855355995265201438784) (lf 4362444841) (lf 4362444841)) (node (lf 1827031) (lf 130852286480464) (lf 1827031) (lf 1827031)) (node (lf 141304358953199) (lf 127555697705040) (lf 141304358953199) (lf 141304358953199)) (lf 14362935331))))) (node (node (node (node (node (lf 90119) (lf 138551888470140) (lf 90119) (lf 90119)) (node (lf 1369155862459154472) (lf 136353804714048) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 17114587295) (lf 17181925456) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099733975230) (lf 1062977067757174888) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11476787339) (lf 1008906382692761630) (lf 11476787339) (lf 11476787339)) (node (lf 105565532897460) (lf 1130511267736879112) (lf 105565532897460) (lf 105565532897460)) (node (lf 15638257831) (lf 828744804203675660) (lf 15638257831) (lf 15638257831)) (lf 3227941)) (node (node (lf 118208171532423) (lf 16644636712) (lf 118208171532423) (lf 118208171532423)) (node (lf 141300197744825) (lf 90170356564004) (lf 141300197744825) (lf 141300197744825)) (node (lf 13503521126143666995246) (lf 882795696850763812) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3449251)) (node (node (lf 22542605918217) (lf 117661167370286) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 137999850012710) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204444672243) (lf 747687703466000420) (lf 140204444672243) (lf 140204444672243)) (lf 1080958479508570156))) (node (node (node (lf 1089541) (lf 139652339056707) (lf 1089541) (lf 1089541)) (node (lf 101716973740197) (lf 131955758268528) (lf 101716973740197) (lf 101716973740197)) (node (lf 1876163) (lf 140753461534830) (lf 1876163) (lf 1876163)) (node (lf 141304224686305) (lf 1153051260267364422) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1215988393071165446) (lf 1135017067864358942) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 2056383) (lf 140754333794312) (lf 2056383) (lf 2056383)) (node (lf 136904835915977) (lf 101164465651724) (lf 136904835915977) (lf 136904835915977)) (lf 3424567)) (node (node (lf 19059408908) (lf 900815594528817196) (lf 19059408908) (lf 19059408908)) (node (lf 11953940561512599404548) (lf 138004548190316) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17114718383) (lf 130854232948846) (lf 17114718383) (lf 17114718383)) (lf 783715955963707422)) (node (node (lf 15772016811) (lf 900825490670485556) (lf 15772016811) (lf 15772016811)) (node (lf 1071978770662473870) (lf 12349300816) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9372063017957968363734) (lf 8781532974780047196196) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 136351120121902))) (node (node (node (lf 13221798021) (lf 138555109113923) (lf 13221798021) (lf 13221798021)) (node (lf 9002839869819446395028) (lf 1117024662674341964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7047258149) (lf 8560027915313891016712) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 1153055660864077932) (lf 3293443) (lf 3293443))) (node (node (lf 96217938911367) (lf 1144050655398182942) (lf 96217938911367) (lf 96217938911367)) (node (lf 8389107757) (lf 85221547048972) (lf 8389107757) (lf 8389107757)) (node (lf 9224444023324234301610) (lf 675618014800035854) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260743)) (node (node (lf 319523) (lf 918844286689706028) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 1130537656955863062) (lf 15503794375) (lf 15503794375)) (node (lf 141303419347177) (lf 140753864130676) (lf 141303419347177) (lf 141303419347177)) (lf 1144003926154002462)) (node (node (lf 1062944631225090188) (lf 1144037462735044660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108003719927611542) (lf 1044942876092203076) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315284712) (lf 9076843009546522525732) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 117659959320630))) (node (node (node (lf 10134610055) (lf 1008900885134540830) (lf 10134610055) (lf 10134610055)) (node (lf 135802102669463) (lf 139654621560958) (lf 135802102669463) (lf 135802102669463)) (node (lf 15369543845) (lf 1071931485487497224) (lf 15369543845) (lf 15369543845)) (lf 3227927)) (node (node (lf 10000416900) (lf 123157382332456) (lf 10000416900) (lf 10000416900)) (node (lf 4228243487) (lf 101165472792590) (lf 4228243487) (lf 4228243487)) (node (lf 132507057823917) (lf 882783597659455502) (lf 132507057823917) (lf 132507057823917)) (lf 3228009)) (node (node (lf 1026919682161262724) (lf 1144037462198173740) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127556839325832) (lf 1062939682415673380) (lf 127556839325832) (lf 127556839325832)) (node (lf 8389566517) (lf 1062950677196406806) (lf 8389566517) (lf 8389566517)) (lf 16644595752)) (node (node (lf 855780147877691534) (lf 1144037462869262390) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728667) (lf 1130534361642156102) (lf 1728667) (lf 1728667)) (node (lf 141304224653501) (lf 1107976775717748774) (lf 141304224653501) (lf 141304224653501)) (lf 123158390112320)))) (node (node (node (node (lf 1204357) (lf 136353133387852) (lf 1204357) (lf 1204357)) (node (lf 12148170899) (lf 136354475802688) (lf 12148170899) (lf 12148170899)) (node (lf 843877) (lf 1130534363923857512) (lf 843877) (lf 843877)) (node (lf 141304359002353) (lf 140753327554668) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 5167489029) (lf 9371765731446508404766) (lf 5167489029) (lf 5167489029)) (node (lf 136352328261812) (lf 137997836746760) (lf 136352328261812) (lf 136352328261812)) (node (lf 16577781959) (lf 828752500785184780) (lf 16577781959) (lf 16577781959)) (lf 3309863)) (node (node (lf 963857191810515078) (lf 1080976068271767592) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17248559293) (lf 12349300884) (lf 17248559293) (lf 17248559293)) (node (lf 140203907735783) (lf 1098968478964940836) (lf 140203907735783) (lf 140203907735783)) (lf 3391869)) (node (node (lf 57727112241161) (lf 1144024268192858158) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464460) (lf 1130533259983028262) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140204444672215) (lf 9002758795676143108132) (lf 140204444672215) (lf 140204444672215)) (lf 1144008874291871788))) (node (node (node (lf 2483134469) (lf 16644833443) (lf 2483134469) (lf 2483134469)) (node (lf 134702322573461) (lf 138553499123836) (lf 134702322573461) (lf 134702322573461)) (node (lf 1892547) (lf 630578719991365640) (lf 1892547) (lf 1892547)) (node (lf 141303956250817) (lf 1108013059601662032) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10671480971) (lf 9298077834343338311710) (lf 10671480971) (lf 10671480971)) (node (lf 1400987) (lf 137998642544652) (lf 1400987) (lf 1400987)) (node (lf 9150666052579048063176) (lf 1153029266142167052) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3350935)) (node (node (lf 1288081174635470870) (lf 7084360466799689891884) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 125907840311429) (lf 17181925524) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856946257) (lf 1062957274131955780) (lf 62129856946257) (lf 62129856946257)) (lf 864780749256523806)) (node (node (lf 3020201997) (lf 9298023803242437673012) (lf 3020201997) (lf 3020201997)) (node (lf 22549495889) (lf 129754721378412) (lf 22549495889) (lf 22549495889)) (node (lf 9372063017957162926262) (lf 8707755005684329529380) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1144009973803499566))) (node (node (node (lf 2617319431) (lf 1144052854756982908) (lf 2617319431) (lf 2617319431)) (node (lf 30239992635415) (lf 131956429471856) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549)) (lf 3178761)) (node (node (lf 9597722761) (lf 918828887084204072) (lf 9597722761) (lf 9597722761)) (node (lf 16980123837) (lf 1062934733606715404) (lf 16980123837) (lf 16980123837)) (node (lf 68727060930605) (lf 828752500919402510) (lf 68727060930605) (lf 68727060930605)) (lf 3211601)) (node (node (lf 1400995) (lf 136352865026092) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 747687708499165220) (lf 15503909063) (lf 15503909063)) (node (lf 140753663541484) (lf 7305649325995941199894) (lf 140753663541484) (lf 140753663541484)) (lf 95668450738216)) (node (node (lf 1433647) (lf 9298023804341949300790) (lf 1433647) (lf 1433647)) (node (lf 1558312547588390986) (lf 1071964473856475204) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 1153058410180968632) (lf 9076870031144286797860) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 123158390030390))) (node (node (node (lf 13355901063) (lf 9371720695450234617886) (lf 13355901063) (lf 13355901063)) (node (lf 135802505322647) (lf 698134917183275016) (lf 135802505322647) (lf 135802505322647)) (node (lf 7986815079) (lf 9076861008551869251592) (lf 7986815079) (lf 7986815079)) (lf 3391773)) (node (node (lf 12080816260) (lf 109963377033256) (lf 12080816260) (lf 12080816260)) (node (lf 12953575599) (lf 1130512367651176462) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590605) (lf 1071934784022380558) (lf 139104127590605) (lf 139104127590605)) (lf 3244397)) (node (node (lf 88858040197222780681601030) (lf 900818893197967406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 1130537657895387172) (lf 13758980235) (lf 13758980235)) (node (lf 139104933028069) (lf 891795194960723990) (lf 139104933028069) (lf 139104933028069)) (lf 139651063988264)) (node (node (lf 1071961176664227982) (lf 123158725656640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101305037) (lf 1130538759688732742) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345000124) (lf 1153051258119880742) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 136352529645632)))) (node (node (node (node (lf 1204359) (lf 15034138819) (lf 1204359) (lf 1204359)) (node (lf 16308920467) (lf 9298239982621621616704) (lf 16308920467) (lf 16308920467)) (node (lf 876647) (lf 1130534364192292972) (lf 876647) (lf 876647)) (node (lf 141304358969569) (lf 1153049061109858372) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 13758472331) (lf 1008911880250982430) (lf 13758472331) (lf 13758472331)) (node (lf 1564861) (lf 1130533257969762312) (lf 1564861) (lf 1564861)) (node (lf 1621357445551800420) (lf 8560027917512914272268) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3178801)) (node (node (lf 188425) (lf 139652339056680) (lf 188425) (lf 188425)) (node (lf 581699) (lf 138001863835716) (lf 581699) (lf 581699)) (node (lf 140203907735727) (lf 1044926382948024358) (lf 140203907735727) (lf 140203907735727)) (lf 3539325)) (node (node (lf 7046766601) (lf 123159665033262) (lf 7046766601) (lf 7046766601)) (node (lf 13624729743) (lf 1130537658029604902) (lf 13624729743) (lf 13624729743)) (node (lf 136905775308983) (lf 101166076264484) (lf 136905775308983) (lf 136905775308983)) (lf 864786796906020910))) (node (node (node (lf 10000343173) (lf 138553498501187) (lf 10000343173) (lf 10000343173)) (node (lf 134702591025317) (lf 138555109736572) (lf 134702591025317) (lf 134702591025317)) (node (lf 1925283) (lf 101165002981384) (lf 1925283) (lf 1925283)) (node (lf 9482770506747171700928) (lf 140753326932048) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 11745222791) (lf 1144031963700510750) (lf 11745222791) (lf 11745222791)) (node (lf 4362575925) (lf 747682759690207244) (lf 4362575925) (lf 4362575925)) (node (lf 1117024664621465800) (lf 140746884251660) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3547567)) (node (node (lf 14966579351) (lf 1008906383632285740) (lf 14966579351) (lf 14966579351)) (node (lf 1026930679425286276) (lf 882790749182656534) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211025) (lf 127553281785936) (lf 7584211025) (lf 7584211025)) (lf 117658684211230)) (node (node (lf 90673421238057828838834188) (lf 1144024268595511348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309182611) (lf 138005085356148) (lf 16309182611) (lf 16309182611)) (node (lf 136905775554745) (lf 1044925280483409956) (lf 136905775554745) (lf 136905775554745)) (lf 123157383241780))) (node (node (node (lf 4764852231) (lf 864777994169024542) (lf 4764852231) (lf 4764852231)) (node (lf 11437512784544503578646) (lf 136355549724784) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16443580645) (lf 101164197216264) (lf 16443580645) (lf 16443580645)) (lf 3326217)) (node (node (lf 9530605704) (lf 1135001672419213352) (lf 9530605704) (lf 9530605704)) (node (lf 1564735) (lf 1098963530625744908) (lf 1564735) (lf 1564735)) (node (lf 110016382146554406048989228) (lf 8560027918612425900046) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 8855355984270085161004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 882795697320525860) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577896691) (lf 1153011674626949142) (lf 16577896691) (lf 16577896691)) (lf 13423370280)) (node (node (lf 7449468967) (lf 8855355989767643299894) (lf 7449468967) (lf 7449468967)) (node (lf 2056413) (lf 140754334285892) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 1062950678270148646) (lf 2089211) (lf 2089211)) (lf 1144014371850010678))) (node (node (node (lf 1188972292462395396) (lf 1008901984646184990) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 9076653869361651925142) (lf 85222084378632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7449927751) (lf 639588118269378572) (lf 7449927751) (lf 7449927751)) (lf 3522845)) (node (node (lf 2080563207) (lf 1135007169977434152) (lf 2080563207) (lf 2080563207)) (node (lf 12819292319) (lf 1130531059349127182) (lf 12819292319) (lf 12819292319)) (node (lf 9298240007368016167116) (lf 9076861011850404134926) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3285391)) (node (node (lf 100617059360903) (lf 1008906383766503470) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 140754334023716) (lf 1679437) (lf 1679437)) (node (lf 1135043461982863588) (lf 140747555340310) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 819749701120606252)) (node (node (lf 4362461225) (lf 1144024269400817728) (lf 4362461225) (lf 4362461225)) (node (lf 15101321431) (lf 138004279394384) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902398014) (lf 140750643200068) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1144019866924638272)))) (node (node (node (node (lf 1597579) (lf 16644751427) (lf 1597579) (lf 1597579)) (node (lf 1387141674136125476) (lf 9372081002112122585152) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 106994141370981130044981282) (lf 140753327317100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358772929) (lf 1098987168514834502) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 112711552835717) (lf 117661167239198) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056381) (lf 1130537656016338952) (lf 2056381) (lf 2056381)) (node (lf 1621357445551800360) (lf 1153011673955860492) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3391797)) (node (node (lf 1269899) (lf 139653010145320) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 16845537360) (lf 1630403) (lf 1630403)) (node (lf 16040943791) (lf 108864000393286) (lf 16040943791) (lf 16040943791)) (lf 3506559)) (node (node (lf 11745468587) (lf 136354475655214) (lf 11745468587) (lf 11745468587)) (node (lf 122059348295822) (lf 107764488822852) (lf 122059348295822) (lf 122059348295822)) (node (lf 140204310323415) (lf 140749837729828) (lf 140204310323415) (lf 140204310323415)) (lf 123156980588590))) (node (node (node (lf 11074117765) (lf 139653010710654) (lf 11074117765) (lf 11074117765)) (node (lf 134702322458773) (lf 1080987069562355788) (lf 134702322458773) (lf 134702322458773)) (node (lf 1876069) (lf 675614716265152520) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 9076861061328427384936) (lf 3162371) (lf 3162371))) (node (node (lf 1433743) (lf 1144037461258649630) (lf 1433743) (lf 1433743)) (node (lf 4094074925) (lf 882790748511567884) (lf 4094074925) (lf 4094074925)) (node (lf 16040960235) (lf 101165003030542) (lf 16040960235) (lf 16040960235)) (lf 3293509)) (node (node (lf 1843359) (lf 1008911881190506540) (lf 1843359) (lf 1843359)) (node (lf 179225160597510) (lf 1130531059885998102) (lf 179225160597510) (lf 179225160597510)) (node (lf 7584161873) (lf 140753058824296) (lf 7584161873) (lf 7584161873)) (lf 1080953531370700830)) (node (node (lf 130304812884133) (lf 1144031965176905780) (lf 130304812884133) (lf 130304812884133)) (node (lf 135804116066455) (lf 891820488761327684) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283625) (lf 1107975676206120996) (lf 141303956283625) (lf 141303956283625)) (lf 1135006073083625524))) (node (node (node (lf 9597689991) (lf 1080950779504033822) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091751) (lf 136355549806704) (lf 105015777091751) (lf 105015777091751)) (node (lf 15906676933) (lf 140749837500424) (lf 15906676933) (lf 15906676933)) (lf 3211535)) (node (node (lf 14161191059) (lf 117659421491240) (lf 14161191059) (lf 14161191059)) (node (lf 8523358271) (lf 738675560569667598) (lf 8523358271) (lf 8523358271)) (node (lf 139104127639725) (lf 747675608838094862) (lf 139104127639725) (lf 139104127639725)) (lf 3228003)) (node (node (lf 125905692565637) (lf 1144031964640034860) (lf 125905692565637) (lf 125905692565637)) (node (lf 127556839325892) (lf 90170356006948) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577880243) (lf 1153012774138593302) (lf 16577880243) (lf 16577880243)) (lf 15033983016)) (node (node (lf 96218744414351) (lf 1144031965311123510) (lf 96218744414351) (lf 96218744414351)) (node (lf 2056415) (lf 1130531063107223622) (lf 2056415) (lf 2056415)) (node (lf 1711436586065756220) (lf 891803991053746214) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 918839888039215168))) (node (node (node (lf 1138699) (lf 1008905283181117470) (lf 1138699) (lf 1138699)) (node (lf 106115288719541) (lf 1130494775062216712) (lf 106115288719541) (lf 106115288719541)) (node (lf 6912794663) (lf 882786900220870668) (lf 6912794663) (lf 6912794663)) (lf 3490079)) (node (node (lf 100615985488019) (lf 112163608428584) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325151) (lf 1130537656418992142) (lf 17114325151) (lf 17114325151)) (node (lf 9298226494919463764140) (lf 101165137297430) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3252619)) (node (node (lf 1035923583015338118) (lf 1116998272381616174) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 1130511269750145062) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135041812513980596) (lf 1153055655092715542) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 117659288231980)) (node (node (lf 7583670313) (lf 1117004870659440704) (lf 7583670313) (lf 7583670313)) (node (lf 17114587351) (lf 138004682096720) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887647) (lf 129754720993360) (lf 141304358887647) (lf 141304358887647)) (lf 14362935491))))) (node (node (node (node (node (lf 286727) (lf 123158993854540) (lf 286727) (lf 286727)) (node (lf 1466419) (lf 1135024766727454784) (lf 1466419) (lf 1466419)) (node (lf 17248821471) (lf 1062977065811017832) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099197104318) (lf 1071984267011932264) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7453250302387237781643) (lf 8855256897381701435422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1116998273120780468) (lf 891797947497889800) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577847527) (lf 675616915288408076) (lf 16577847527) (lf 16577847527)) (lf 3309861)) (node (node (lf 118209782210711) (lf 138551887888424) (lf 118209782210711) (lf 118209782210711)) (node (lf 17248559295) (lf 137999716352036) (lf 17248559295) (lf 17248559295)) (node (lf 140203907735787) (lf 891802896105521188) (lf 140203907735787) (lf 140203907735787)) (lf 3187075)) (node (node (lf 57727112241189) (lf 123158725509166) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097464516) (lf 1044926383417786406) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136905775538391) (lf 8560036937906308562980) (lf 136905775538391) (lf 136905775538391)) (lf 136350985904172))) (node (node (node (lf 872488965) (lf 131956429054064) (lf 872488965) (lf 872488965)) (node (lf 101716973740181) (lf 16644751560) (lf 101716973740181) (lf 101716973740181)) (node (lf 1876131) (lf 140754334679156) (lf 1876131) (lf 1876131)) (node (lf 141304224686273) (lf 1062977062656868432) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1215997189164187654) (lf 1144024267119116318) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1466539) (lf 698136016963354636) (lf 1466539) (lf 1466539)) (node (lf 136905372803301) (lf 1062950676525318156) (lf 136905372803301) (lf 136905372803301)) (lf 3359035)) (node (node (lf 19059408908) (lf 7527055302971760164908) (lf 19059408908) (lf 19059408908)) (node (lf 125907840344261) (lf 130852286791790) (lf 125907840344261) (lf 125907840344261)) (node (lf 9372026984762366017710) (lf 134152767832180) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 810737553727979550)) (node (node (lf 8633859947400709554314) (lf 963875885453672500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 184725470322764) (lf 16845832272) (lf 184725470322764) (lf 184725470322764)) (node (lf 9372063017957968363702) (lf 9076680879959936892964) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 136351119335470))) (node (node (node (lf 1105927) (lf 139654621061246) (lf 1105927) (lf 1105927)) (node (lf 9002857884217955877012) (lf 9298239989218691383372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852630117) (lf 1153011673687425032) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 1153056760375722092) (lf 3326211) (lf 3326211))) (node (node (lf 10671480967) (lf 9372080983420424912926) (lf 10671480967) (lf 10671480967)) (node (lf 1024061) (lf 137998105182220) (lf 1024061) (lf 1024061)) (node (lf 1941613) (lf 8781325797102559870990) (lf 1941613) (lf 1941613)) (lf 3293511)) (node (node (lf 352291) (lf 117661167353900) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 140747891458070) (lf 13490512007) (lf 13490512007)) (node (lf 1153054011731837160) (lf 6125057705276382412822) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1144001175226966046)) (node (node (lf 1062952877763674252) (lf 900825490804703286) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1108007568553853078) (lf 1130531062973005892) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445854497302812360888) (lf 1153049058962374692) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 117659958534198))) (node (node (node (lf 11208351879) (lf 8855211861385427648542) (lf 11208351879) (lf 11208351879)) (node (lf 100617327796375) (lf 1144052858850623612) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003074085041038983332) (lf 1098953083654373384) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408153)) (node (node (lf 12080816274) (lf 136351521865768) (lf 12080816274) (lf 12080816274)) (node (lf 8523341871) (lf 882790748645785614) (lf 8523341871) (lf 8523341871)) (node (lf 139104396091597) (lf 1153029266276384782) (lf 139104396091597) (lf 139104396091597)) (lf 3309929)) (node (node (lf 8412526040113556504708) (lf 9372026947921477763116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556839309448) (lf 1130533259848810532) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104933028083) (lf 1071957876451164182) (lf 139104933028083) (lf 139104933028083)) (lf 138549404860456)) (node (node (lf 1071961176664260774) (lf 9372080996614564446262) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2056395) (lf 1098987171132375110) (lf 2056395) (lf 2056395)) (node (lf 139104664527069) (lf 140748629082150) (lf 139104664527069) (lf 139104664527069)) (lf 1080969474624847936)))) (node (node (node (node (lf 1335429) (lf 1135019269370642508) (lf 1335429) (lf 1335429)) (node (lf 16308936883) (lf 1135030264285593664) (lf 16308936883) (lf 16308936883)) (node (lf 876645) (lf 1130537662458789992) (lf 876645) (lf 876645)) (node (lf 141304359002337) (lf 140753864425588) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 5167751181) (lf 900825489194090526) (lf 5167751181) (lf 5167751181)) (node (lf 516147) (lf 1044920334828765192) (lf 516147) (lf 516147)) (node (lf 16577781927) (lf 7231862344203410636812) (lf 16577781927) (lf 16577781927)) (lf 3326247)) (node (node (lf 963870386419851410) (lf 136353132675112) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17248559289) (lf 12349243515) (lf 17248559289) (lf 17248559289)) (node (lf 16175194343) (lf 1107975678219698212) (lf 16175194343) (lf 16175194343)) (lf 3416479)) (node (node (lf 2751766537) (lf 963882482120884270) (lf 2751766537) (lf 2751766537)) (node (lf 8707854107422429315212) (lf 1071947981182058534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140204444672183) (lf 1153012775078117412) (lf 140204444672183) (lf 140204444672183)) (lf 1144021519279570988))) (node (node (node (lf 4630618117) (lf 16644833347) (lf 4630618117) (lf 4630618117)) (node (lf 103916265447589) (lf 139653010751614) (lf 103916265447589) (lf 103916265447589)) (node (lf 1892515) (lf 8707502788712033533960) (lf 1892515) (lf 1892515)) (node (lf 141303956119745) (lf 140753058463824) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11745222795) (lf 123159664902174) (lf 11745222795) (lf 11745222795)) (node (lf 2056363) (lf 698140415009931276) (lf 2056363) (lf 2056363)) (node (lf 1117024664621465828) (lf 891789697402585100) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375425)) (node (node (lf 1288081174635470862) (lf 900818893063749676) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1026932878649893058) (lf 738675561106538518) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584211053) (lf 140750642905156) (lf 7584211053) (lf 7584211053)) (lf 864777994370547742)) (node (node (lf 7315234853) (lf 9371810779537410097204) (lf 7315234853) (lf 7315234853)) (node (lf 184725470322764) (lf 138004548485228) (lf 184725470322764) (lf 184725470322764)) (node (lf 9372058511608756486326) (lf 9002902910864219226148) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 819754099167117364))) (node (node (node (lf 4764803079) (lf 1144052852273938499) (lf 4764803079) (lf 4764803079)) (node (lf 65424633159703) (lf 16644833494) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852564517) (lf 1153012773199069192) (lf 7852564517) (lf 7852564517)) (lf 3211529)) (node (node (lf 1171597) (lf 117659287257128) (lf 1171597) (lf 1171597)) (node (lf 12685058221) (lf 1130533258238197772) (lf 12685058221) (lf 12685058221)) (node (lf 62129722466349) (lf 7231862345302922264590) (lf 62129722466349) (lf 62129722466349)) (lf 3244369)) (node (node (lf 1466531) (lf 1135017068803883052) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 1130494776941264932) (lf 14430036103) (lf 14430036103)) (node (lf 140753663541480) (lf 738672807629848598) (lf 140753663541480) (lf 140753663541480)) (lf 100066497314856)) (node (node (lf 3154468903) (lf 117661167435830) (lf 3154468903) (lf 3154468903)) (node (lf 1827037) (lf 1130534361507938372) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 882806693175001126) (lf 1024123) (lf 1024123)) (lf 1080963977066709046))) (node (node (node (lf 13356032135) (lf 7084333437505344225310) (lf 13356032135) (lf 13356032135)) (node (lf 135801968320663) (lf 1130480481410842632) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047274567) (lf 1153051256106614792) (lf 7047274567) (lf 7047274567)) (lf 3440925)) (node (node (lf 1237015) (lf 918834384642424872) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 85221681266702) (lf 12953575583) (lf 12953575583)) (node (lf 139104127590573) (lf 1098956382189256718) (lf 139104127590573) (lf 139104127590573)) (lf 3309933)) (node (node (lf 88859811084653856798556166) (lf 1008905284254859310) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1925323) (lf 1107975678689460260) (lf 1925323) (lf 1925323)) (node (lf 139104933028021) (lf 1153030366324899862) (lf 139104933028021) (lf 139104933028021)) (lf 783720904101576748)) (node (node (lf 3154485289) (lf 1080973874617516096) (lf 3154485289) (lf 3154485289)) (node (lf 16980386013) (lf 140750777180230) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 1153052357631524902) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 1135012670153392192)))) (node (node (node (node (lf 1335431) (lf 131955757965424) (lf 1335431) (lf 1335431)) (node (lf 8929043885775664726162) (lf 9372026958916594040896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 843843) (lf 1130537662727225452) (lf 843843) (lf 843843)) (node (lf 141304358969537) (lf 9076861041537218084932) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11610988677) (lf 8855301933377975222302) (lf 11610988677) (lf 11610988677)) (node (lf 1548467) (lf 1071941932593037320) (lf 1548467) (lf 1548467)) (node (lf 13282160193960349040680) (lf 8781388846397831544844) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3211569)) (node (node (lf 18790662152) (lf 131956428636200) (lf 18790662152) (lf 18790662152)) (node (lf 614467) (lf 108862054236230) (lf 614467) (lf 614467)) (node (lf 16175194287) (lf 1098969578476568614) (lf 16175194287) (lf 16175194287)) (lf 3359103)) (node (node (lf 1400875) (lf 1080981569990950958) (lf 1400875) (lf 1400875)) (node (lf 14966907023) (lf 1130538757541249062) (lf 14966907023) (lf 14966907023)) (node (lf 140204310421719) (lf 1044936279626416164) (lf 140204310421719) (lf 140204310421719)) (lf 918829992434565166))) (node (node (node (lf 11074084997) (lf 138553499082876) (lf 11074084997) (lf 11074084997)) (node (lf 134702591025301) (lf 139654621364350) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990851) (lf 81372987916296) (lf 1990851) (lf 1990851)) (node (lf 9482770506746634698944) (lf 140753461166160) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1171591) (lf 1080987066475347998) (lf 1171591) (lf 1171591)) (node (lf 4362575917) (lf 1130494775330652172) (lf 4362575917) (lf 4362575917)) (node (lf 1117024664621449416) (lf 1153049057351761932) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3178821)) (node (node (lf 12819095695) (lf 900825490133614636) (lf 12819095695) (lf 12819095695)) (node (lf 1026932878448541828) (lf 891797948437413910) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129722695761) (lf 134150351650896) (lf 62129722695761) (lf 62129722695761)) (lf 123156242350110)) (node (node (lf 95119232770189) (lf 1008918478797242420) (lf 95119232770189) (lf 95119232770189)) (node (lf 1089988771729391762) (lf 138005219573878) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956300009) (lf 1062939679261327396) (lf 141303956300009) (lf 141303956300009)) (lf 123158390014004))) (node (node (node (lf 2617434119) (lf 109961766305822) (lf 2617434119) (lf 2617434119)) (node (lf 101717107957927) (lf 1144046261109768304) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638241477) (lf 1044936277747367944) (lf 15638241477) (lf 15638241477)) (lf 3195149)) (node (node (lf 1204243) (lf 819750793317302312) (lf 1204243) (lf 1204243)) (node (lf 4362592311) (lf 1130537656284774412) (lf 4362592311) (lf 4362592311)) (node (lf 139104396091627) (lf 8707601871202370748430) (lf 139104396091627) (lf 139104396091627)) (lf 3514795)) (node (node (lf 88255274414891845003001860) (lf 9371864818334892130348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 110514274869385) (lf 1130511269615927332) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662547) (lf 828753600967917590) (lf 16443662547) (lf 16443662547)) (lf 112161125400616)) (node (node (lf 7449468943) (lf 123159665098806) (lf 7449468943) (lf 7449468943)) (node (lf 1810587) (lf 108862053679174) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 140749837746214) (lf 2056435) (lf 2056435)) (lf 1144014369366499382))) (node (node (node (lf 13490004103) (lf 9297942726354516951070) (lf 13490004103) (lf 13490004103)) (node (lf 9076626847213796245654) (lf 738675560167014408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7449927719) (lf 1152999579327774732) (lf 7449927719) (lf 7449927719)) (lf 3359007)) (node (node (lf 3691241495) (lf 109964048203816) (lf 3691241495) (lf 3691241495)) (node (lf 17114325175) (lf 1062934733740933134) (lf 17114325175) (lf 17114325175)) (node (lf 9298240007368016167084) (lf 1153052356020912142) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3309935)) (node (node (lf 127005875364007) (lf 1116992774823395374) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162629) (lf 101166211096614) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298276040563618513076) (lf 1153049058022850582) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 864785697394393132)) (node (node (lf 7583686697) (lf 963882483328843840) (lf 7583686697) (lf 7583686697)) (node (lf 1843423) (lf 129752774836304) (lf 1843423) (lf 1843423)) (node (lf 14093884496544365527102) (lf 108863999836230) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 112163609141324)))) (node (node (node (node (lf 1335443) (lf 138552827732092) (lf 1335443) (lf 1335443)) (node (lf 11363716799950764785700) (lf 123158994157644) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1892581) (lf 140754334613612) (lf 1892581) (lf 1892581)) (node (lf 141304224751857) (lf 1107994367903793222) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 918828891447050372) (lf 123158725378078) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564851) (lf 1107970729612066824) (lf 1564851) (lf 1564851)) (node (lf 1621357445551783976) (lf 747674509326467084) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3424565)) (node (node (lf 19059408908) (lf 136355548889128) (lf 19059408908) (lf 19059408908)) (node (lf 1663171) (lf 127553751908456) (lf 1663171) (lf 1663171)) (node (lf 17114718439) (lf 12349243472) (lf 17114718439) (lf 17114718439)) (lf 3539327)) (node (node (lf 11611234443) (lf 1135030263077634094) (lf 11611234443) (lf 11611234443)) (node (lf 130855441318030) (lf 138001864130628) (lf 130855441318030) (lf 130855441318030)) (node (lf 140204310323383) (lf 7305793448880598712356) (lf 140204310323383) (lf 140204310323383)) (lf 123156979802158))) (node (node (node (lf 13221601413) (lf 136355549306992) (lf 13221601413) (lf 13221601413)) (node (lf 6936804533563976614036) (lf 136354475901004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7315726437) (lf 1153003977105915912) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 1153051262549065832) (lf 3187075) (lf 3187075))) (node (node (lf 96217938911371) (lf 1117024659587334174) (lf 96217938911371) (lf 96217938911371)) (node (lf 499765) (lf 1130511268005314572) (lf 499765) (lf 499765)) (node (lf 15906726059) (lf 81373390569486) (lf 15906726059) (lf 15906726059)) (lf 3162439)) (node (node (lf 1843393) (lf 8855301941074556616748) (lf 1843393) (lf 1843393)) (node (lf 1468229558381068294) (lf 1062934734277804054) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507192107241) (lf 1108015260638298220) (lf 132507192107241) (lf 132507192107241)) (lf 136350381883422)) (node (node (lf 130303739076749) (lf 1080987067951743028) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553951430) (lf 1130512371275055172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283577) (lf 140748494864420) (lf 141303956283577) (lf 141303956283577)) (lf 1144013272338382900))) (node (node (node (lf 10134560903) (lf 1134993975837786142) (lf 10134560903) (lf 10134560903)) (node (lf 105015777091735) (lf 1135039062526099568) (lf 105015777091735) (lf 105015777091735)) (node (lf 15906676901) (lf 891787498379329544) (lf 15906676901) (lf 15906676901)) (lf 3244303)) (node (node (lf 14161207443) (lf 123156979630120) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 1130493675953225742) (lf 4228309039) (lf 4228309039)) (node (lf 130307900154029) (lf 1153012773601722382) (lf 130307900154029) (lf 130307900154029)) (lf 3309923)) (node (node (lf 810742502000967812) (lf 1080987067414872108) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 110514207752328) (lf 137999715794980) (lf 110514207752328) (lf 110514207752328)) (node (lf 16309182643) (lf 882806692101259286) (lf 16309182643) (lf 16309182643)) (lf 131952334995496)) (node (node (lf 131403384971431) (lf 1080987068085960758) (lf 131403384971431) (lf 131403384971431)) (node (lf 1826971) (lf 1062958374113345606) (lf 1826971) (lf 1826971)) (node (lf 1711436586065690684) (lf 1044926379995037734) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 117660629622848))) (node (node (node (lf 1006739467) (lf 8855247890182446678046) (lf 1006739467) (lf 1006739467)) (node (lf 136901614297269) (lf 101165472743432) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040927463) (lf 81373256351756) (lf 16040927463) (lf 16040927463)) (lf 3522847)) (node (node (lf 118208171532435) (lf 14362935336) (lf 118208171532435) (lf 118208171532435)) (node (lf 1581121) (lf 140754333843470) (lf 1581121) (lf 1581121)) (node (lf 9298240007367613317292) (lf 82473304850454) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3277175)) (node (node (lf 1035927981061849222) (lf 9298023799943902789678) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 891803996086911014) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135043461982748852) (lf 828753601907441700) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 117660831809580)) (node (node (lf 7583834157) (lf 9371864829330008408128) (lf 7583834157) (lf 7583834157)) (node (lf 14967038111) (lf 134150821412944) (lf 14967038111) (lf 14967038111)) (node (lf 140204310388927) (lf 130854232637520) (lf 140204310388927) (lf 140204310388927)) (lf 15034023971))))))
set_option maxRecDepth 524288 in
private def p29117 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc74229803f06aa3b761c283328b5b115c7bf432588ea0cfa135cdb5064a3d0c135444782e63b74347426b9eea09aa209c585087509ae22385ad082509a6134826b05613d662068ee0882736a402784131eb201d2223cdb7089236847bb8da9009e36dc2238dbb08263e1e03a8115004a36546a78d09046e3c42209c413081a3d1432a43259b6a3d0c1924f8586aa12c236dc7090db610727c1c14b02fd3df638386fa9eef120c1aa845709653dd67ba8d949e8736547a181891b093d8e11b857a9e8712147b143259b6a0c947a185ad1b2a16ec6de8f831b0a0514026847b1efa194c36a868d02e205bc08a824b1a9e342474781311eed3e0e2418f628b5b120c2d64f819b720e646694f7f86aa12b27bdc26302fd3d6608a8f589ef304ec14545ad88a616b27b2c47d1dc116b62d684ae8d7315542f185748b5b15146df43259b6a36dc7a18f651b0a01346ca8f7d1eea194c36a868d0c9e1c2435c8f7b064a01340a28483063a0d4c2d68dbd08f605bc7bc81d51b7116b61de8f60864b0d546d0831300560c941dc85ad06fa36ec6848dbd192608dc127803b1e22353a7bec31d00ea00940158da106aa115c19a4f7b809a051432986d50d1a05c40b684771ef236e22d6c3b90b5a36ec11b8d089ef30e647bbc1d319a53d962418f649eeb170c6df4f738cda19e27b8c1a505613bb677686b88b5b0ee46dd84550b593dbe0a2847b049e05c27a1cf431b693db60a2847d02e13dae2428eb09ed311e47704f6783a605ba7a1cf611b523d9c6c2804f1ed23d0a7acc0251eb13da632a86ad0d923bf27b3c4851ecb36547b1ceb11ec304546a74f5f80763b227aec3151e753d6e79e868e9eb3353c7648d089eaf1ab43644f55846e03a27a9c00b002a03927a8c6d50d193d3e78b86b69e9b121c2fd8f091e9710c42934f439e8601d27a4c43f09353d1e76986e09e8b1ab436483409e87342406c802501c93d060ea816e9e7f195476ec6ad0d920cfa19ec31506790f1e18e83571db90f161e283d9078d394e18d8e529e47093c7914f3d8d5a1ba424b4f3b88f20d0279cc6d50ca509e602f807a84ef09dc14f82789e6f11542e084b29e6b014403f80089e4705147914f33806e3cc6031807a9e5f05140e9816f1e5b028c795c68b1e531bf432f4f27801a002c0854f2580160432791c47100ae05c2124c5550b6a16aa122c249052e0912744ce4d025939ee1fd8343077d26b60378e7a926710042898600925b0bec74446f98df226b4162892c8df30aec15a82b71265044e1ea83cf05ee1812087c113002a043a2bfc58f1d5515e60a4803d02bd13fe1b4839c89f715fc2118578884313fc21084fa8d271be43494f2188de126a78fc2f304e13c7606c810c9e37107c21085269e331ab43744f178e0e3c5635f833e9e2711bc2388ddc82ab050c01681b302a93c4606c80e89e1f12f427e45ad8aaa15ea2d4c5a9085616b2786c2ed1d153c2e18d83ed066d1a9638286a49e13121c2fd85a69e0f0c6c23283369e0b169c2d2826f07813c0e13283c09e0305340cf80229dff17ec2934ee1809e3b8277ec47d067f0c5419f4efb84160ac277cc04301c93bde0a5848b08753bd6359864c9de70fdc1ce4ef1891601840be4eef80ea1a0e3418eed8e12193a775c6e50d331bf434c4ee989323b9e0b78ee58d661b8234ac7070d293b8e76986ca9dc30c5419f80750d7e1c1c3264edf833a079276ec03906693b6e21d85d70ab60faa76cc47f095d3b5e15c83009dab0c4c192433b862a0cea769c7070d7d3b461eb83e907113b3e0a181548aaf175c2ab4ecd8626110c19245578aae0faa765c44309353b2606c80e49d8f101417e86069d8b17541fe85a10c093b0e17080f702593b0625585509d7f0b1426985de9d7b0bc430345ef87e217ba75dc36f0bb2100428c86070542131275cc5d30bda17bc2aa845b0875039e073800d01d93ade0a4803708c608d40b246438012190c32046698e0a19a275ac2fb0c110cbe22b832e9d6711642584eb1829609840bf4eaf8a6611ac24e4ead888a0552755c2f70c053aa62c1841109353a9e22a84ae9d4b084c1584ea3841609ca750c04301d118262ea86089d3f0c6c0a4804500452bee22e8383066d1bc638386f095f32bec57c83ea9d3b119402283328d7b1b5435e4e9b8e121a0a74cc0db0561021e08e80869d2f0fb474ac36907113a4e28081ea9d23123c0bf418182960602747c0d902153a3606581ea9d1706740f54e898baa100429286069d0f052c24881809d0b1aec32cc6fd0cb11bb637e86ec9d0715542ba4e8187da0e2273fc5d30bdd39f638486b89cf712440bf4e798d7a1b543434e778596399a73ac69f0e0a19ba301c5d50c0539ce35c87090dc539c625e84f68e231a7c3828710896f06740f344b5896a107c25b4e6f8c921c4a736c089098e399a72dc2c31cb539ae38b870a9cd305340a782b09ccf06740e345dd8b9e1772732ce550601398e358866d8e1e19b2730c2cf03811a76387869c9cbf0c7c19083ea9cbb089472b4e5b899a177a72cc20b1caf067416782b09cab1c34358425584120952729c46106691b6634086b38e0e1a22325c64b0d6518fe31f86d90839394606c80228e1b1c3c3864e4f8d5e19de38c86769c9b1c7433ec6d70cf91c5e38c87169c970a5c1394e49859e070a324c6490ce5) (ReplayFast.packedGroup 6 0x3db26d0c14b1de105562258154926717544994d9580b63bf22f7c5d30bdd36162ea8ebc95f70c6c57d432f86360cba6a7c4851d65038608d80e08ac3175c2b041a7829a069a300c5d50c0118162ea86048c0f1754303417d829605f20bdc14b02f5059e0a4816682cb05240b24161829205820b1c14902c505e60a5817886630c6c198433786360cda262c5d9098917b62e985ec8bd7174c2f545e98ba617a21a9c31d06a5085e0a78216876f0c841db415f8292057a09cc119027117c62e985f09a130b1c2ee433386360cca669c06b1d21324e2008eb496bf12347d44b5d80d63daa4d6c2f71d891bee2ea8ec68d2b01bc743441b86363a720bfc05500b6332a06bc2a7054209ca02bc65300ae36a40bf80550d29015e02b80d71f6e3652135c65b0d6d035e6c2826b1b2a062c7c98cd301ae368420d8d088dd302b401140d780a61ba41358471028a074c06b8ee88dd3194c1358441088636ec32f8da08837015c06c8653006a106a116c22d0561072e10c80e6838b071414c81ca8ccb0f4c1d0465f88c20f1a320c5170a95035e329826b0a7236dc22e83c680af194c6a7805700a21a5202bc65300ae01840bf8d091f420d5c06b40579a9e36147c9805719a5106e1dc86e881f714ac24a405784d6062c329805708e2051479d40d784d63684221831302fe052c3298d95135a092c6a786bf1b7a11b45af8b5d1a1200d40698c9301a200bc669807f01ae03c407d84950a6636e40768ee681f71b8c37087090e0e190437d80090836160a06bcd4f0ca605fc0318d951a12034c649803501a2334c03f814b092205f40e689ad0496028c32f86fd0cca0ee407d8dbb01ae3d5276ec03906ae01ea72cc07f014d36fe28b854e8e07062c7c34701897a13d2374cf551b7505fe684865302fe09ac0c586e91a9e017c6d4846f1d5e36e401a80d91e2a1c1c370849b093a3d247658fbb1b7e10f42948db71b4236ec2f184bd063613dc07487031f7d1ba61358da902fe0d047bf8d091b2a11042218dbd1b763cbc6d046d788ba3b721a0c46f062a3c843708707068119ce1798e58861719cc14986d70d5505fe6c2826b1b5211bc6848d950dd21b1c36a86e70e020c2c32986bf1b7a01840a5826b1b7e16fc6dd84410aa612542c18533049605fc6dc430b8ca62d7c5ae8dbf06163b9c32980d1073d3b9e030814b1de2122c0ef81e11dcd0c2e1858f909f7f0b3c78081c09f7b086407446e984d61ba46d446bf80c23cfa347c6ad0d1d0d0635f834082ff122c0bf4fb986da0e32773c17f04ae0ac2757c18b028a3abc0ea8ee69f4f0da41c64f9381a2194a621c48718853e1e0a281d50a663ba2748c14b04de3a427bdc583082212527b1c1cd021e04a40554f6186d20e6a076c23101d93cfe0a58f7a9e5f16d47b14171828a05c2381c03f0e053aa62378f3e988717ec2d24703863609ac2378f211e9210f47c98db68d73116c35c46e988de0cfa329cc4304d606547d38f871b5236547dc8f611b0a11c408a8d4f00da0ef46de86531a121ba41258e8f025204c46698f2f000601d2374c471028a05c434786ad0dd21c0c7544f619f6e3d827c3c26b032a0c54237804f06821b1c35f86d50e0e1b9c3268fbb1f0e36ea7ddc4411e413e9e1358c43032a3eec6ca8fb9022a353c7db8d8508e23e9c34786ad0dd2342406c8ecb093636842208dbb046e3a827dbc14b1f6d3e9e1358471028a06540b78fb51f4d3e0606180228ca709ac0ca86550ca61ab436a86e90d1a3abc7da8f809f7709ac621849306ca09ac0ca88fe9e8305147a04fb9809a3ee40a58d849f7301340258d851a9e3ede13089ac9f6b11c47b34fb3888611ac7d8c53309313d8e2aa84611ec53dee2478f7a9f5f010c7644fad897a3eae2f184f49e7b3cf432a4f199e32195275ac5251d690e5e1cb83ea9f530c7403683bd06a53e9e0ea8f808833141420c85828dd71c2437543a386d20faa1cfc39f07b60e8a32dc7070cb51bce37e86f29f4b06c4224837d1f153e8e34482049f4300d403d4f9f8262043279dc1d302de1a2c37e865f014e01fc79d46a78e321a9c14945ad890616b279dc0d3192509ae79d826a9ef30b3c1234f67828a06247b34f7587ee102a7abc5550b493cee005801501ca34226dac453097a14fc27c4447881a0cfa135c26b188636d479d84469e8b052c4d64f3b86b23d5a223cdb51eea111a79ac07f1f3d191e2ca83c4888f36a41358c431b6a365479a8d4f1ed63614223835b1b42034c649802f0c8d111e79a8d4f1ed6361403d847d00b605147a280d10496334c0e984469e6b0c5402c8f5706b636840698c93005e0344669807f1e76361423e8f3503a60d040788f790d853cee02c8315029612140bf817d04c607346de8f9b1e753d5e03d80351a11191e23e805b028a0c540688cd300fe074c7ab828b0276042c06b864700113d5e23e8145049609940b98dbd0d1e3d5c7ae4f798dfa197c0514f459ef23c9a79ac47d00b6051418a8f350c8f3d14323433586360cd27cfcf9b1eb93e7619f8f9b814e3ca43614f99890212ba7cbc3e107b60efa7cac4af0876069428581ea8d2b034466946898d2a1a227c9c385066d3b7618d803f1db93e46118828c9f1f08dc14642278462089c1584f8d86d20e827c5c4b909a93e2611b80e69eff0c541278f3b1eda3d467a886c69e87)) (q (ReplayFast.packedGroup 6 0x361c641807f01a6322a641c05508de14f419f86c31da63ca435586e1014e0eac7aa849503ae0dd46c4843d0882362c6c784bd1b1a15047d5470f9a8e01546ca86c90d1e11f40e981730d863ca405580f71a8e01546ca86c90d1e11f40e986c31e52029c03f8c830e1e02aa6a3c17f00ae351c6c1835906ae361c0698d810a7a3d246458fdd87563e1c5124e85889201fc01781b11aa302447428ed49a8f015c0bf8fdf1a8e0d6c6cf8d5103a6014c7ee4fdf86b20d5c06980531fbe11c40c5853d1e0e396c359807f0dc23c146474fdf83a6014c6d18c951fbb01fc0178379014e197432d8e7d0cae1b2c76a8091075610340fe8e5a8e1f04a438781729fb711fc229853f095d3d4622984ae9a8f3d446a38daa9fb30ddc7664fd79f0e0eaa7eac369070d3f4e17b82b09fa30fbc2f44fcf846e16fc1464f918e0a3dd27aac43f0a6e12527a7c45d066d3bc65128c789dcb1b847824eaf9e0e14f47724d479e0e14f4686c6b3093d341e2aa85b118853306370889d9da63652135c3ed070d05fe02b826b02fe0184384889d1982334403d8039006600d46678c731a1a341c66a4d0d80b23d3a44ec17f00c2227403d8039006a341e2428d051a063cdc1dc8d0c913b05fc030870904d6015c44e805100f600d46838ee91a1528960178eae913b0184384807b007200cc7c847fb86220a5c138417f8ff628943838cd1199609ac66080571b2a1b0c35588ff01a631cc6a3817f0756092c100889d027627aa6a3c37506f23f1c66747fb944a09ac02b8ef100aa3d546a388ff01a6322c03f87fb014a3f2679486c306791fee03f8055062a03c43fd833d0d821b0c3218f290d5600bc0538d8103ee3c547e34f559de20154135847d1b2a1b243478fc91eaa03dc7e74fc99b2a1b0c794805503a6029c03f8c8381a6320a7e1c0f101453bc651287071b06074c1358d4d00a2015c6c980d3192201fc7e480a70cb61b2c1d585291b66170c25a4d5181a6324244ec89d01ee273a512ca25199633540c588fe944b09ac02b8ef101a6354402888ff1ea23f0c6c38c8b08de01fc29e833f0d863ca435580a7075607bc1ba8f4906f628944a380391b1213941994fc380a23f0c6ca8f550d9203dc3478fcf83a605ca743c3ab09320dd47434ef180c63bc447f8fa500ae3afc512854f061e27ac0fd81f5128e26140ce81e89f9b100c17a81389f97074c0b74fc986ea0de46cf8fc78072115c1994fc580fe396a7e1c47108fa36aa72dc1d31cb53f06030807a9e6300e47984e87887a0cca6a8cd4700a635346a8818b1d0d3efe2a184ac9eaf12042d98f569f6b052c0114fa98296122c7c18023042203827d2cd97031635fa7c9c40d1da93d3e0178eaf08de3d3a7c8cc831aa235346a5846f00aa00bc7a78eae9f0f1aac35d449f8dc2127624f840d09393dfe22e8fa68e0f018c3834f67880a04e275ecb5916b60faa135c05700be09e40068025007200cc135810d022204a41258f671ed631cc667837902fe2d74666417f82fe332c75e8d9508fa1b0c36486ab0d1e0eac0fb81729ed701547aa8f6b19a612140be81cd015619747948e7d0d860cfc20684791b4e326c7b6c3791da93dae02a8c8b1b023d2403f80a50cba3ca473e86c3088f111c76a4f6784f2017c1358707006a341a762c4530a7e12c2135c05704f200e4019802504d633546398ccf06f23abc759c6bb0d5614f41d5426b80be09e40068111049604340948ec500ae00e40198035004a0e7c20184ff04d60984245817d039a364c02a8d0b015611bc79486c3067d09ae7598f5100aa3d546458d811b0e01fc757826b01493d5602a8d950d863ca40e980aa9ea336ac0c58d829d673acc47e8ebd1e913b1602b8279001a00e4019805f06a61c247788469021a044409482f508060e840f683691d8a33546398ccf19960de40c588fc9d8b3b147a88f491b16075c4c14f518316074c6d18c9506f2260a762c8fd1d8a3d2664583791b013cee7398f049dcb3b947824f2b9b220de46464f1586ea0eaa783c05303a611c40b74f0588861262778c48906a53ba6237853d1d8f0cfc77183ac9d8b014c0e9816f1e5602aa75fc53d0a6a370a75ecd951d6b3d446d44e4b9c960c42759ccd1192201fc6c181d300a6341c05380d91e520444345824b02d93abe1bc8ecc9b7b36f46ca4ead8a7a14ec6e04e9d87b20f841ce4e9188ae0cd2743cd9508fa074c6de4e5b814e3cac0b74dbd8d921a3c0b74dbb891605f2382c3cf0e0936e629e8daa8e330fdc27f470f8496043a384c49106a51c1e24183528e0b0f4c1ce4703891e3c1237fc4710e051bf62388eae8deb011478346df80923ed236ec52f1f491b560268f668da7016c7bf46d182863ab235cc5cf1d7d17862e785e082af050c0ab4173828a05ca0b6c14502d905be0a2816e8be717442f945f98ba217e22fac5d10be91ad62e78e5a8bbf173c2ef45f78ba217da356c5b10d7119fe35a867e8ceb1ad433a46558d5a1952322c6d50c891b1e36a86c68cc71b54331469f8e0a1a7a31ec70f0c791a4638c86908d431c6435046cf8dea1bfa0cdc6fd03351aae37e86ce8caf1c2432b40098e0e002220ec6df08391aa636e841c879b1b4c1e646918da20f32149c6ab052518f6354829283371a440cd40098c7a0022322c645001136de21884f6864b01541924da980b6) (ReplayFast.packedGroup 6 0x36ae44e864c9b4f3bd40b74da588ea3b826c9cd930cc231b40c78dc9008234fa6d1cd531c15367e11980e286670d541994d9b892205f26c9c66118da364c0c78dc89b27382c3308c6d032a38f46c8c4591aa605926c6c6ab0755362e76a8e73093136260298fc4805b00b40d68ece919f118c0b246619c16233c6e48d530cc135361028eeb093919863308d8906ae385c4678dc9006e05942318d4c9b13198403188cf1b9200dc03d4d81859e399a6a8c09b071519860698d81119e372401b8d5102ca0b3c3304d51919e372423284631c2e35361dc8e428cc3360473386611c7a35344678dc9006e3f046f58d510316074c46c46619aa238cc4678dc9006e11646a68e2301a6015465c807f0cc2390423f84b10a52342c19a8e169b03353471188cf1b9200dc06880d319ea38cc65c80551b0238f46c1c45902c53606237853d067e342c3618e170d563c5420d4d4d9c4635344678dc9006e0d7422c81651c16233c6e48d53846634fa6a8c0d119e935364678dc9006e306c60c846506b605940b18e3d059e11bc0688cf500aa0cfc36386e701a6353465c818b00fe382c6f586611dce39026a6c8cf1b923eec7218eb71c15343e74d86e30931233e0688e33119e35e46878cf51a9a354402980551bd636047114d519aa2360c6a98e3c9b0714f477483ad1c461b2c3598f071bd636067db8e0a9aa700e474848cf81a6233a6a8c35706b6388c7748e3c919f35340a88cb9038a06b44678f3101de0f144a348cf997206b40a881c501de35341ab835b078a38f40c888ce9a9b385c018845101a2034c67a8e33197206b41bc807f1aa1343e0c881831c7a33666f58b5d1c15335623f8fbe999f121422c8ccd9f0605f40b2867302c5332e232816499770a840e34c9b88ca058a64cc03702bd325e1fd8f8c992b0fec1df4c9180623ef40ab4c8f88e23aba1c8c471031a05ba1c5c38b07a60e42639c47d00b607546de4adf892202f40be46f788de0cfc3618ed30d561b8474346f383c6122c0c045e581b21ba478e449f83c636ea207cf3b144905fe1da855d01c103b602c833e815302a424f817f081e0e7c56f8add1dce03b465d412982520502207c0a9199905fe054817f00ae0d641ab8cd5199e034c639839386f23acc51240a9893e0e4c0bf835b0bca02a42078061090a05f40e680d30de6198c5588ab318f20ee464c8c8d0b8208dc77383090519198e02a807f0cc51bce02a8fc90ded02a62f28057093e0e4c03080d3090a05f40e6817f06b62d7466980550de6323c78e812901523dac794802f0d863d7464d4c8f991a015403f80a71e521b0c7ae8d0e8de701546478f351b4d17961c9817f06b60d646cf80d31922015c1bc839f1d0a36b47ed83b91b5e16f46d9440f82fe0e4c1ac839e8727127c1c9833900aa179435f80d3081e371464a847900fe0cfc3618f29014e07346d0839e881f0e4c02a846f067e1b0c79485e5093e018466c840e88233b9c076c03501d9103e02b80d30a7a0154237833f1da61b8436286cf0d861bcc79486bf00c2125420784111996325c2458da11f06073412580a700fe160c64d4c9780aa0cfc36286cf0d863ca46e68c971aa601fc2c180a581ee02926a5c37509e9351e17583109a1700bc1bc8d0587561b343658e7d1da6111a66dc40f1995320e22e870f870a0cda2f2c39300aa127c03085e501a6325403f86611b86122c0be81cd0cc73f24053466180aa0c940eb8f9a8bcb0e4c02a849f00c211bc19f86c31e52179424580d302fa0734053807f1919179619c839e8a0b082c11f4419891e05f21c9c0570e1e0e4c6d58db9093e034c648807f073e1afc6d8846d00c2122c6d08f83039a092c1308d4d00a2029c330865b0d9e1b847bd439382fe01e4387849f00c2124435f817d19263d1412b825d04963edc0bf8357063a015c069814b0bca10641c9851703be021c011811b1906198c02b85051a15320e02b83d515662d5c74a83791475198e07682b08a0b341477886bb0d560eac1bc8c788833073402b80d30832368c64a802f0a09106606986bf0cc61bdc2218c830dc61b8473e86f11efa289464d8c9708da10622f2c53d1b46325401785e48a0b32541bc85048bcb14a429e8ead1d7e2d8c5b08c95097a077c6e382b106f21792387cd93093e3d14030849102fa0bcc0e6817f06ae0c740a5805700f2034c3878b6316c2368c64a802f06f23a146e085050726077c28e85250a2e021c01182110562371c2f2c30d0bca18dc74b83a909ea1b3421e8e7d1da914166e18ebf07561b343658e7d0de23b54207840d0a091c3e02b853d1b223cac7ee8c8c8def352c64780511cb106960d2843a8cc7196c33186e10dee1c3a055c3d907c20e82054c0ab000a02a266cc2611ec605e266bced31dc933461ef83e90739332e0eb85049917100c09c470f8e1e110c641c49508d611b46cd86bf1b991c3e6d2846b0a0a103c24a4657944a0de47eb449f8cae332c02b817f19063344645849f19aa0d6c6678d950d861aac1d583790e1d127e645818b1b2a3b4c24f4c8b8a7a14ec29a8cd519ae336c66c8fdb0b863332641c35906ae33546678471031614f478286e31cfa2894387c0d318e5195e02b870f1a8e01540bf833d0d821b0c32b8f290d56320c1ad80d31b02322c7a4807f005e0eac04881f3014d320e6a380570e1e))) (q (q (ReplayFast.packedGroup 6 0x19dc1748ff9025e140405083a4a02f0bec0f6c58d07fa18120f4c1ed054207a280ac0bd0a2e07aa809c6130b1a24ca808c58d1925403e30c900d8a2a401a805c64b079940261fc8615200f0bec3034ff787de3fda802c2ed03cd400e1a784fea0030b3473f4fff80ce05e27fecf45073d3fee2818ff985d20fcc2fb4ff78c5239fa7a5c42b1e9506ae0d5821c9feb09840358e8e9d2702847494ff3880236127f8c06b02f13fbe22f81609fdb163c30246a38c7a1a8c1284feb96be0e7a10fc2910356087a388c5650e213fa628b80bd07413f9e3108fe58ade17b27f1c5010bed3f861b880b1010d3c7e0ba8f1e9fbf139426d843a9fbb0b742fa4fc9897a116c27a45dd858215942ee462585a618927dfc0971f7d3f160ce80bd0a4a0bec0f54fc18a0617da7dfc09300453ef61ed838c9f57117419a4f8585a618841f785ec8e230b0438885dc9ef71a9433d462587de18927b5c48b02f53d8e0ba80b503c918963128f3a9e9307047a0c45f02c9094e0b582529e7b019c0114f3b89d239fa79ac0bd1e193cc611b84fa9e570ba42fa8f159c9a04ba77ac08902a20702388c71104413ac61238ea1854e070a71ec2090d4d086e10d81b4824f023c0934e23890a05ea333c667022d385e23181608ccf19b43334e0b8382068427a4deb8082057a6e6c0ef0b0209d26e4c45902c1364e228802c9af3116401b81628e0f0d643834d5388ae3e121a0c455068134fe777802c99eb10340b746f38466039a199c0670de5036e0148eef1c6501f606d807d07320cca636c471088a198629e849886670ccc711434188fe150c2de84ae866701f406d81cb1bd611f43308c6d066637240148340893f0fe4302433380fa036c19983991c450cce1998d3e8683364c7704333866638f40208dcd1c150cce7058d530cc231b403e80db039637ac0268d931a7e01040b2843d0681072e033849e81b7198463680db1bd634fc0e581851af201046e441cb8cc231b467a80490666385c01580750c9a1acc06d8deb1f96382c3308c6d19ea01241998e17005601d43278e9b1a7e036c6f5840d08e238f46d181cb1b910cce69f8043066635e669f80db1bd619846368185031a37247058dcd1c790cce1998d3f008619846368cf5009201d408a80291af2382c1928dc88667036c6f5866118da33d432686b306661b7c71e43338c9a3b4c69f804301b637ac22b8d950666388a748ce9b0395391e01e81629c87116476c4cb99d221a3206dc0db1c7a382c5ae8cb89b4701046e64cb99af2198408a8c6c8397072c0ab4c9188a2324260dc03d01a915662ac821684cf11940228ccc847305f43398f8281b7036c69f41e180d63ac206dc66118da065467a807d0916012460d8c1901b601ac06c817d1f0607840ef8267056208e46e48029088a32e403a864f1d3632440ab8e1704323a8211cc04104723c4206dc66118da33d402480db01ce390c220866118da065410c8ef50c9e3a6c72381571b45391e3308e4718d93bd63308c6d00ea391e0148da39b46372206dc0db046e382a06dccf5047a372465c80db01d132e63308c6d032a00ec65c8e330d0e3ce4772423d8082118c11e816481b701f42458c1b1832005406d817d1f0607840ef8275056208dc184828d0b7e391a778c03f0661390623083369c6711140164cdb8d620c0266cc69904091bc62378029088a396203ece411b2601f471e8cd91b921bc4222846b19b51bc67198d790cc231b43738f390de13bae222846b0a66343c0164ee5804e3ace024807499b301f471e8e4119b23acc79c86e71c8201f471e846b1b263c1424c8e17087a11040228e431dca382a759ce331af2198463686f18de2011c02680491bd633d40988d3f1c16098474746f18cc231b43788cb9004e364c03a4e338cc231b43788cb9004e364c02580751c163acc6e4807d1c7a193c73e86f1197238cc5128e17008a19846368e411b26012c74384411c8610f4772c23502c93afe232804506693ace3308c6d00961bc465c8e4100fa38f46c984451d0e38ca757c6e71d233ce403a4e87804e11ac2988e599e7a01d2729c3751da9336e24c8cd98a6238ca378ccd91b26198463680cf19ea012403a80cf19ea390403e8e3d08d6364c3268f390de21b9c2998cdb09313366012866118da00a46e48d3f022a35e4705832581b2367a03ece41064a388c6c9807d18e637aa03eccd91c2e39041928e2308ea1984636807d1b26306c60c80671ca637240148ee09ca701146674dc38086394a66cce41064a388c23a866118da364c0158ee0864b198463683250096013466c8d78864b0c9469f4397889e00b2192c66118da0c9401280290056372470b845906670d5419a43259c8238cc29a8d930cc231b403a864f0ca239f43558333064a32e2199c3330082010c6e48db11c2d0cce1d5837506f2385c22b8332872b0e541cb4d9188ee3d02192c0cf00fb364c720866118da33d402481d71c16364472c86b31da6196c6e18deb090a029c03e807f19720c94711806f1e8a05f412e81eb033a34fc01d809f06ea38cc29a807507561aac3284e599c1636443308c6d0092364c32680749b2319846368025005236446e44dcd88b2371611981649b8711dc36a4dc188aa16f42564db986ea36ce2288ed49b6311447b64daf88ea009c770436b86d613126d6c20b04e9) (ReplayFast.packedGroup 6 0xd6c19a4771885213f20b0c3df073905560aa877102c22a4c01a8b2082c305543b88161179200945668e5916ca01045904e59831e364c34386bd1b622fda0b0c043164105563b8829b055a071c0b0815500f20f5c01c83e9071e396401c81b1207a25120aac77102aa05847438e589f2b01fc0484e8783620a6c15681c707d20f5c1c68a8b0a760dec4aa89451f2a0c8c74383669f2b2a0c0218a749d0f150c5514e5994da0cbe01a8aaa82c30cbc0b08ac100e640ac0aa4161865e05543b88025205a234c564847f02c2009402780750c9e39f474d8e871562112c72c4e87804a046c08e8e9f157a112481e8ed482c32b243b8800f00220a6c15681c7054606240c78ab515623a1c55c817d1f0611640b0843104fe3e52816c0252062062481650319dc211f4816c1cb156939668168ecf1561234e0278539087e06542378e58865f01cc0aa88d3065e0dec5eb902b87320352197c8d307d20f5c1c6832f00e605543b8829b055a071c06a81b100e62514815839906c140ae0218399162d234e1f483d7071a0cbc0d880730ee20a6c15681c70672234c1b2894491a7013c1bd903d17e6011429c81950de2015a197c77111a6063c225802d0d0a19640d88025065e02440028d3e865f063c225802506f640f419783551a7e013c5eb432f86ea0cba7daceed00e9234e7da81b100e6055414d82ad038e40ac81d8b730a86234c817c53b00ad40ae0d8877105360ab40e383e902360f5c08e8e9f00820e3c8158189161140ae81e88cc9f6b3ed40aa4e8586fa3a127dac1cb00e60352743c2a907ca2ac45648ab908b2121479f843b09c615820aac2ad05460554609c0bd03d51bbe1308f268d13098408541558ee20a6c15681c70dde40b4743852f1f6a055453b8689182611dc5a64c138dde3ed40aa868905360ab40e387711d0e14bc8168c12960b010c5824c139826234a344ca77207606540be848516c105567da86ef02aa40ec0c7819102fa121454741558d120a6c15681c70ee21bbc74384b9205a14bc22581550d0a1bb426a837b0d3208140ea8b8307d20f7c6cd839a8d133ed414d82ad038e1dc43778e870a5e40b45588a6d031e0a6c15681c70d12234c6098ab49f6b0a6c15681c70ee21bbc743902d1f6a2ac4815819103062b243bd8ab4a057112c01c852f097200948178ece9f6b0f5c1f4877100720e3c14d82ad038e1bbc743852f097240b48158fb508960554817c6850dda40f426a4fb580723ed45aa502b807214bc8158b5506fa249c4aa81d518262d32815c0390322060c815837d178a1dec5bd502b830600d4297895518262c22743d02d07d20f5c5688b6920562a5c01c838f179a0df4466819103063a1a815cad107d20f5c0c78b2700860e3c5e68fb586fa2332377c77105360ab40e383e902360f5c08e8e9f006e0e3c3778bcd15a22a5c1be81b1119a06240ca8e87971e302c3bdc48502f91bbe08e811b1d3e1dc401b802505360ab40e3902b0ef60df422486dd8dba1bbc35e8ed4982705f4242854a8ef706c4541868916f605f42488485177a2f14027843f032a3a1c5e0468983aa0624464447783aa11dc02682050d1205ba3b8c29b055a071c820902f05360ab40e3811b0546047481a902d0ef61dc40f3814b00460c6c81e831b159a40c45e44771a05a1dec08d811d0ee240cc7da8c1303aa2e2c0a58023085a05f27dac7710ef60fa408d83df023a0dec5fd839b03aa0c747da8b82a0671dc408d811d159a2b440ea8ab50296008c18d903ca05b40cc8168acca06706b40d88b6495f32be40eb81d3171d2be61f483df07ae0f9457081d515f140be14d82ad038e4104151829b055a071c817904303ca40cc1f4811b07ae047482381b1208a1dc4011831b071e1dec1be904d96f6074c5735047956a2a9c55881d3035e1dc2822d03303620a6c15681c720661d2481783e907ae411c1c69044a0970f7c824c31d0739410608d811d2081410e819829b055a071c81783e907ae0e348219045208f2ad40c1818b1562360c5645045823604740d8877b207a0dec74f8b830306015a821c3990236047482181b10ef640f41bd8e9f17062f5c02b847d00b6055478b8680a087046c08e9043156206bc3bd903d06361d240115043823604740a48e9f004640f43ac504182c605242128022a07f0b6c180477b823604743bc877b004540f681e837b06ee2af281ecac506fa2f0281dd03b0306063c53d503b969a062453b5039a07206440c58b4ca0732d840c18b86a0670a6c15681c7205e046c08e8acd171640cc011814916ca06b40c18748a06b0fa41eb838ca0670a6c15681c7159a0fa41eb831b071e2f2481a903316c940d62128162a05f0fa408d83d7023a052c011831b084a0e3c8178acd206a058c5b2503788de3b8281ac31b179240ce0d6877b20630de45fb502f87ae0fa418d838f206240ba687c1911a1e1b42818c3d707d20c6c1c781af0ef640c455e8377158940c618d9030a05f109418d902f03621dec818c37d06f62f02817c16315611dc608d811d0ee21dbc011502d835e2ac2815c0411555099e248806f04cd138e11a816089b31364271843a8983176426083eaa05305340a581e4a04f03fc0828022a04b068c0f5502386360c7c1c3502189c2135c21d501f8ad615cc21d501d8856107c2bd501b87c20f6c1e150198e2e)) (q (ReplayFast.packedGroup 6 0x2ad45588e9f15ca309455e85291a09111e027811b023a111c5588e9f184a2af432ac0750c9e39f47ac8ed4888f013c0aa8453055a0a6c0a88029038201d4327864d0ca239f476986ab1b662af45b78ad1097a14fc6da84f71f5a365455a4091964e111c0c7829b055a05440e0811b023a1d24466874b119602447684447964e001446d8d3f02aa0fa4156811b05360f7c1eb83e5023a111c0e08ebd0caa40ec611814b16ba3cfc1e4877f12a2008c5828ed08cab013c01384531b5e01d45b4864d097a14fc6da8ed32069111e00288db1a7e36c4013800511b634fc0aa804f088e1b2432a807503122dda5a8cbcd16a22b9a5bbc3e907be0e6c1ce8fdb03962ddc2e18b98888f0fa41eb811d02363a7c1c48b27000a236c2238d3e96a3072c5bd4447809e047408d8e9f004e111c5a88bb11b2a0cfc7c98b7a9763368c027811d02363a7c57285291a162c4a5a8c6bb0d560ea2572c35f1a9d111e027811d02363a7c0138b9d16a206245bb84470d9a3cac35d86591f2a2b940e58b6f17613cae08e811b1d3e2e7476a840d0665111e73e844696a3047408d81490eb2008c0208b0c964f055400288db1a7e06b4593864d1da63cac5a84b6f8a6a0eaa5a8c3e907be0f5c1f28ebd16a2013c7fa8f3f1eba2dba81ac4f71da23eb47facd9516993eb618d847f02360a6c1eb82a907ca04740a58ef700460ca47d684ac9e5706a41f4811b07be0f5c08e8e9f07122e866da839a964f001446d8d3f164e013c026804b16fe2cdc5ae8ba0964f06b4013800511b634fc03a8b2716b236c65d08da3162d2c9e0fe8189035a001446d8d3f02aa046c08e83ab0d963b4c19f846908ea2c9c18d8e9f169a2da47c48b50964f06b40d4800511b634fc0aa83e907ae0e246da8b691762368c5934d3f95922a3c5f98bdb1e560fa408d83d7023a34fc5b081491d3e0e241b087f91b62008a69fc04f004e34fa795c04f004e046c08e8379178a3a7c5b08d3f831e3d6469f48db800a236c7958ff5023a046c18e814b0046010c58f4ff5800a3cac5f98a8f1592047408d831d11b6052c0118025178a2e4c5b08db180822c7a5c9cdb117253cae46d81551e563e76229831d097a3bdc29f849107d20f5c15483e51e8a354c7ed8589071215842b384f49f13052c7ce4f2b91b60ab41518adf9b362b7c0f54eaf83821082748ce910c9d2a5e1f98f2a924b02f40c048dba0563fd47c48a7b14da3abc156811b05360a8c08e81e7152e075446d8e9f06aa070453b81ad1249236e5458a6d07d20f5c1c48a8306f2236a7facf891d5e40ec53f8da314e93e7622982a907ca12f47ed843b0b8216ec2b04f899d5e3e240c4903b16ee368c5844f899d5e120c0aa8453063a0fa4156829b07ae3e2455a804d1f3a0e246128abd00ea19343598d9115a212f429f84f909ea07040a483b908762b542b38fda9f3b3e2455a804d0236047474f902b17fe30a45684f899d5e120c0aa8453063a0fa4156829b07ae0aa41f28f8907123e7425e853f09f213d40e0814908763f6c7d6c5670ac216dc2f64f9d804e0c7408d811d1f3a052401180411f5a013403a864d0d6636445934fad9f3a047408d831d0292008c0208b089f3b009c7ce8b8316f62d346c98db19cf236c27cec027009a01d4327864d1d361acc6c88b691b262f327c4ceaf02aa0ab408d829b023a3a7c1aa81c120563e240268f9c9f13047408d8e9f1f123e765c18b8f169a14d40d6894b0a8a2e627c4c02700ea1934359811d02363a7c6c88b69035a232a757c00515922a3c5c38eaf2056302a757c04d031238ce0138c2999723642612c02700562af2611c18f16a12ffe014802715612e4e0c78d9296872ef43788b54966b40dc5de4b2f886213f254fceaf1e091bc602786f090070fa41ef839a8d5b016c37f468980fe01547ce40eb832238ca048c3290045001608d811d01d600145368a831d3e29dc0c88e331d361b8c08e811b1d3e29dc0c88803093900160ca8005157a024424e853d1781024601381950dce3ce403a8115009e01345ce8b35177a3edc5bd4005832a0554156811b0536047474f81c1000a2ac4222802901221b8c74d8157043204545578aab01b7010c7884091893a14f4562400588ba001408e811b1d3e06540488f390dce127429e80568123009c08d811900ea04540268b51165e1a245a64005804e06540d68e3301b63bac34286871d36001402786591e721b8c048849d06ea14a429e84f9168612f45f140eb81d60552199c04f067d03ae07581950666193c79c8e7d0dce12743568eca866703ac0ca8443153e39f4371849d1f663b2c8198f210a7a11c45d28b4315822f8c5f58b7f1dca098c1998aea96872b145fd8ee507322bba54fc19500560ee454f8ab9144a2e9254fc075153e01345c98f8916112a7e08c8075022a013c54f8ff501ce08dc5a14a9f962e3edc58040eb94da29fc075819114ee0ee453a823d153503ae075846d08e22a7c79f8a7a81d7110c08d849b0dc629d474d83b91b262a6c53b8237008203aa401c53d15151ab6238846f08da11ac22184930a5214f44018a8b00560ee476a837517fe116c3568c231f5a30a2356c45b0aaa1ab46128b9917cf12f477b4803863a40d44018beb17de0ee42d88be6a06b0c6c18e8362a06711b424d503182b20702816c11b01c93a1e06883a09cb3) (ReplayFast.packedGroup 6 0x2cdc7918beb090e2ce45f74aaf816a0012369caaf156a1b4c56c4ba9800a002c5d48689804e1a2455c4ba9800a2a8c57b806702aa15045f78b6515362e1a5cccb7316723ae25b9c3df05460aa41f285610bc618125b2c46f02e23b8259cc4bd0bf615042934af799a22a8e039800514ef01a406a40f995de2ce45628b8314ee009c03f80f894ef01d4772868882e3055455188db02e21af45478a93032229da551c8db154606540c78b6108be2a4c002800b02ca08cc58f4aa3832a2ea246dcaa311b62a4e01e8a92954705c481d848515ee29fc3a58aa295ef05c481d818f184612145b9874b88a6170c3a54acd95ee2b345474b218b4209ea57bcaf7170e06145b04af7831a064c5a64acd94f6061c53b4a9388be06fc0b148038b763e620b8c1710b5b034c002417187d20f7c02e880282db00d4072415597ee05b40aa80d3159905b65498bad023a05545668b21007e0ab40b8829b0386027c1ba8b65031e05b457b8049005201d432886ab17322f7c2d683ae9763046c08e814b00de008a2d6cb210a5214f46038c1d0b8616b25ccc17116ca00a40c7816d15ee01245c9c0750c9a3b4c19e4b2182e22d945e483d707d20e1c0b68af702aa2b3408e8b99152601245c98b8b0352027c01d8b2097330ab414d811d0066070c04f4b9382e2063c5b24b8b88a200c459fceef1d9d05c60aa8acd023604740a4803d02e22e2c59f8e9f00462f2418e8bdf17260334549802b15352e4e0aa8acd023a00f41f4811b167e05248258022967f3d4c590441781420e720b8c3e907be105c0338170882f0554566803d02920fa408d83df023a008c18e839d02db05540678acc82ab02240b68af7167e105c5498189082e2a4c0b68af701120554013804d00ea193476980691dfa2f7a59fcb8b00ce001223dc0271725105e0b68af701122e620b6c3e9011205b454983df01420e74031815482db02841f4808907be05b4002817180de0e720b6cb8b031201fc0248b8b02da2cfc0138ee501f319340e980f882db2e2c013804902da3b94327864d1cfa3b4c6ca8bdf08f61acc0b8824b082d11ee206847108f6301c60c8b5f06aa3db45e444178c9a3b4c08d81191b2a2f7c036810a82db06245c540f9828a196c359816f02da028c20b80f900112e861f9812e973301740aa4b779f0e3b525acc04120812d4621f818d09312a7e54f8bc0968312547398a2495f32fec6c88b8295cb04545a04abd858e177a558ce4f060129b60378d9a91b70fa41ef800511b6200c06a48db816e0012401c06307391af600286bd016e29c23cbc1d51f46364235ec0a101a91a2608d8bff1b3e2aaa197c03108a21a246c9409180a6396a002c1550d7a200c1978005157a2fca002c005065e0554048845f006e05945d28233163502461978005055a0a6c0e088db00ae064457c80908d1339e476a432f8f2e2b9435e8803091605f40e6832f0a0200140a58ab102d229b45de8b5108de1a22536cae50a7a195c197479795ca14f40aa86bd000a052c5588803157a0cbc156811b0536047418e8023006e070432b80370f2e29b457cc07911952b960aa86bd000a052c4018abd0396046c08e8cd1063a008c01a8b1e957b072c1f483df1f3a0e72197c6bd1006072c002814b07d2046c1ef811d065e41240114aa781d6336434248038d7a0ab41518adf100529b65e2819116a9254618e839a91b72b140d680568f2f2b9455e474b8a8a12ba35ec95105360ab453681c111b600140aa8aa70e962be43cb90390f3206b45ac80eb0d0e1af45bb8a2520992dde01c809096b32bcc0e98b868f332d340e98adc8f2f0fa41ef84531b6a3b441e3839c8e972a9c15182ad03ca1d2c14d8a6d038200143cc84270ede06b40478b590f2e0f1c7684799800a1e64558c11b023a0c6c01c80228f33236c15182ad03ca1d2c14d8a6d038200140aa83e902360f7c1eb811d07121e640118ab1207236d41d04ab180f22362553c2ad0e960a6c53681c111b600140aa83e902360f7c1eb811d15822ad45538ab1063a060c1d08b77004600e41c48abd1b6a323c5644b7785460ab40f28a6d15622ad40c18aa7164f074c3a64b058a2e079a572c1ad16a905861f4833902c129b600283e902360f7c08e8149006e008c18e839d12a303440024799863a00145608bbd06f2034418e8b7f055a0a8c0f28aeb03a61e6246dc005023604743a58bd7063a236c0a480370045236e5c18ac5000a0ab414d82a30382015c0d6818301a2079457788c983a623223a5c339000a111e1f483df01a20e72048c11b023a1d243a58022800b001454588db17ae29b41f483df07360e7454d81cb170500160aa800511b634fc1f482ad02360a6c1ef811d01220dd42238a6d07360e746da81c11d3e072c4a88379177a2dec54dc1891ec925465608ab508fa2542536c11b023a2ffc74f8c2492a33b840c78ab1089b2ae46d18aaa888f02441ba800511b634fc0aa83e9055a046c14d83df023a29b41bc8a831d3e07045d0409182aa001446d8d3f08a60fa408d83df07ae04740488a6d150e111c53b8e9f07122a0c0178803097a14fc27a839d1546178c54d844d1daa1adc7698d95039629ea3bfc0bd01a9111e14d82ad02a207040488155000a236c69f811b14ea200c6da8ef91da1024600288db1a7e046c08e80911582013c2238189031e)))) (q (q (q (ReplayFast.packedGroup 6 0x11443264447888e018c2d6464f813613d2223c44701f22ad435e464d80622b12226c0cf0d79059e01884511d9d03e60b38ab501f1059e07c80cf063a1a1c5d88167009a0124570416785460c743438bb1055a079408e811b089a008c07c816702aa3d0c0b8864d15ce2c9c5bd464d8292059c0aa8f43063a1a1c5d88171005601d4327864d1cfa1acc32886ad06ea36cc76a879919e91ab60b88687063a2ec40a482a3055a079408e809f03522e2c3cc874c8ca304745a686510d5a2e2a226c0f902ce05547a1831d0d0e2ec40b882ad0546011c03481e50e1e2a4c226470f802e120c18e8453097a14fc293843b068e2b24256444d8e1e11345e08af9005632e2387c11d16d22f340148b8b00ea06a4327809f1cfa36e2226c11d0a6a11340d4809f06ea19446c88d8d0d1519465a68b7b00523ed46d9444d8f2e2d345c58b7a81f32a8c0b88687089a001407c8651008e005c00c815502ce114c560802700ea19343598cd100ce2dfc6c88be3097a14fc23f84f50e1e10ea07cc04700322f5c5d8806d00d203e45d2465186ea00140398aab14ee0014023844d02ce05c40aa8ac115a2009c03a86510d562b52555ced106ea0014023844d02ce05c40aa83551582009c03a864d0ca21acc3558ad508fe3344033806516fe2cdc5f78aab1ede2faa56acb6f17c511360b38ad5004e2b642268bfe95b30ce455a470f8e1e12f414d83d716e617ec75c4ad5809e05c45c94ad1802e006422984bd0a7e11fc21d84ad0e1e2b261ef82a305520f942c286051b821582387c3e907be1c3c2934ac59daa39e47674ab587d20f7c557c0cf07392aae1f483df16721c3e064839c8d5b0dd4557409d8906002c00282ad054602741cc81e48d0f002c0b382ad05461ab424286870e1e07ac0be470f80161b4e06780048d0f05540b386ad090a0f7c1f4800b000a02740f1868707391ab63568687001600140aa816702e20ab415186d308fe027436fc0bd03c91b4e5bf80251b4a2e3a356c00b000a00fc343815502ce114c03981710d5a0d7c29f847f09611ab6012804d00ea19343598ed31b2236545f1409d801e0044229829b07ae12f429f843b0a4e2e6427a809d09ed1a2600584830022055415682a31f122b7a343c167001600140aa803b09062c343a58b2a8cab033c1d0416782e2059c32a8b870d0e2f6c344847d0d591a260b38655170e013434481550da62a4c5b0468782ce19545c3804d0d121a1c5e2802b02e2055408e86df001601a43698af300ea2d84327864d037e39f4359809f1f960dd47c946df863a059c344811b023a1b7c5b086ef829200f401146df8d1219540b38b87009a1bba32ac1670d12195418e86df176119563438bc5005605c40aa811d17b6013c3878b61037e00f404f83750ca91c3e02786ef8da61b7e01d8b1e8da71a1c5e28451005605c408e80751716193c0d48e7d1ca6027a343c1550ca7117401f870e82cf1a240398155023a1a1c0b38025005600a4555809f037e194a0b3c68702ce1a2436986df158a0c745d8803f17811b7e34481670da60c7436f8bb1007e00ec58946df82ce1a1c36f8171023604743778e9f00ae2fec5c18445153d1b7e0b8804700de01a436f8b828da71b4c3438167156a2b165c1804d02e20e6436fcaef19721b7a55ac6d306461a1c0b886ee953f013437f46ef97f611ac2998b83009a2a7a369c68902ce0c745d8803b16361a1e3448171156a1a1c01d86d30a7a127408c86e71e7201d40258b010dde2c3255cc6e309391b4e344868700762ad40b886d300ea013458446d38d121a1c01e803b007e05c479c86e70da62c240b88f390dce31b2369cb55169a110c29e847109311a1e55a8167063a1a240b88155023604745d8868706ea0e1455c8ac500ea193c3268e7d0d663b345aa8b7b02921b7c01180690da52b1608d811d008e0134011814916992ae63448ab50d0e059c18e8bb102e22b140aa838506ea05c43278f391cfa1b9c7668c6d16f51a1e0b3831d17622ad43448171023a027c0d48ab90da21a1c79c8ac580ea013402480cf15c12ae60aa811d013e06fc0d4831d176205c45a6853d009a11c43cb807516d2193479c86b30dce1b7c7828ab8956b1a240aa8025005600a46418ab495730e643694ab595262d520b3c68902e2055455a8025005600a4562853d15720e145a18b1308be06fc0b3823317392ae608e8ab8958b055408e8aab1573027c0df8f4f16a92ad655a81711572193c03a804f0092033c5754ab982e205541f483df07ae0f9408e8e7d1d362b1455c8ecd06ea027c0d481bf0da22d9475e4ac59906055255cc17116692ad601d8b65162d2abe0d4809e95570e145e046d3823a2b9c56e8385037e027a356c0251dc11a260b8800515462bdc03386890d5a2ad45bf8daf171d1ab60b8800515ee019c3448aa3155e01945628c25004e2b043698ad115561ab42208ab91e5e2b52562c005008e05c403a864d0d660e440ea800500ca2b92557c005008e2b245c38e3318151a260028af700ce2a8c3448bdb15922e1c54dc02715351a260028047001605c4557868d1e721a2403a4aaf82e22bdc5d48aaf02aa12f4002806500ce011c00b801905360f5c56c846f1dc20cfc61280270d86117456286d30d5614f42438b391d72352c1d54ad982e22a8c57b8aaf02aa0014032806716fe) (ReplayFast.packedGroup 6 0x145c0f44ffd9ffa07a2214c431085216aa829c45b09ed414638f85f6a09f05340a581e69e3f05d478f806503d140de0649036a09b0ff43044f7b9ef6094278acff905d20fcc78a504b847e3fdc0b1504988be13da5a1c20b0ae215a45a14f718bb23dc2291c51d0a4610ea823c453095e411621484f6a087040c07e8022a083032c551903da06a01ac0f2503984820104764503783d240940ba80229753175c5d4503583d60794816c48b1f053ffe1d983ea9b670bd46d94807900e20240114e479fee391c11f4cf587e60ba433b871719e93fb617b8fec9fef08fc23182429feb16041e44fdb85ea09ca5b0c20b16c13f3626585e09f97090422f8bee9f8f19ec33481169f831c742fc4fbd81ba03927dac01b01c93eb630b8dc09f470ffc09c4f9f8b1e09d27cec4ab0b99395672a8d089f330b7c17389e49ecf18447b38ff29f270bc430d83109e0f19d47834f8985ca0b9c45e4f8785e2186c69f4f8187660f02731ce6306013d9e28c8f669eff1bb43724f6f8572048a02ec05d00c20792115c2a70456070a7b6c5d3059e2dfc0e183d7046a17c27b3c51f203d3d96167857309de17aa7aec485095d3d6e0ca81891ba53d662808ff89e9f0d141cf4f438762161c2b48bf297b73f7c5ed843a9d130ba41f98e891ff139361748e4c9e7b0e641e24c6b989e062c6354f2b841609c2345c2c70d153c1e38a85e09dfb031c6454ef98a860e7a777c05f02153bae76c84af09021822772c3431da30fec1cd4ecd854e07025e6c3fb17993b0e072823e9d7b123c033817c9d4312bc76c84810c053a7e24085a68d13100435686890c0d199e163866702453a4e350866a9cf31c4c3248ab49ce7082c2c782729cbb017c0884e5b9fb60d72729c5810bf139360ce81e5096e02842808dcd174138ce03084189be301847c14dcd9c9a3fe26e0c58f0f3136e617c8e569b67165408382749b3f3dac6cf4db187e63b0a6d2ce9d0781367e34a8fff073d366e16b83009b2716843044d5389d2187c3874b658a022d926a7c4eb0389194637d85070ca12f365e683c09a970d0c1af4d3f8a26308a2f7c4e70bdd2d960508f8c8e3f2d9438f4d0b86860e7a545c29f054e2a2a67ac5f51b9a04b266cc14f17ad2f260ce82fb0a2a1a1c5e4848f096d335e28a86fa99373fe47498ba099230df46f84c83879e3ef2636c5d903420ac2612c2cf02b615c41204bfb8b1e2fea611c4010c0d1ba6309857e818f031c3744c1d832e070a5b9c2070d4d29fe5b98a7e819303247c04c198236083472b40c5858e306409140bf818a02fa60cce6f1a11302e035817c980f15d41214229859e0a9c11481c097ff0bdc5fdc4010c0906961538299055a06925fbc2a70532090205fc0bf00452fce107856097df0904121804102c52fae3c087830875209e413882b08752f8e266895297bf032c7454bdb86de13125ebc20d00452dee2cf8b7a979b0f841cd4bc983ce2ec40f54bc5807e0d9a0d2ce69034a0ac25dec03d1b052eb616c8bac9763019c7c14bad85ae25d25d4c20f05612e96211841f0b552e761588e69034210ea4a8c31f12a12dfe1678b7e9733056c0e24b93803604425c7c06102f12e1e0ce82cf013a39740e04085810a069a5c1c15903892dfe0e18225844a0ac2290c52108752dee2cc843a86d706841b54b738b1e324a5b4c2d71cc92d96325830096c30bd41584b558996177a5a8c0891f4d2d3656e8163006e0d9a5a1c43b167205dc1394b398b12164c21d45098a12143c21d4b3787f60e8259ac19d038514461a183c48a17142c288843a94e30fdc5384b2b88e22d4210fc2bd043d2c9e1738fc0951f0da454740fb88d603ea58fc44120652c5e15f81229627064477546f183261bc2584c0651f3d066e0298fca828f051c0cd41278586049a2fac3f30be92c061fb8f8c95f30fdc53b470f85a21c3a57bc2c702491ab620086ac95e70fb47d34aef806236ca271c46309c52bae2418d5295cf017c78e4ae583163c1a570c0591eb92a8e2018aa282df11840b74adf863a2ec256ec04519352b661668ff695ab0d6c7e3470980de1c22568c2e90cee1c5c1f985f5025a160407783c295930c0473181268beb0ba42fa4ac5858e2b063368122956b0b1c0914aab87f20bdc3024aa385f2032c09c4a8f9efe0e22545c20d01052a1e20082fd017618247f583829507404453fc63b125929ee0838fcc94ef0fb42054a75852a070a538c3a107a6102a279c36907e213cc1c64799880a0bf4302470f8ade17aa377c5130df5020e0f381eb01063cf235ec2cf1d420902356c51f0b161802345c1250cea1c542ef46898a3210ea343c2fb0a2a180a209c58b0825194617e84050df61814286841287070bf47b3437f86fe0e0c1f5444d88b62f9a223c46f08863c843708ed306650e460268390870b3a6c648416f80860cda07dc43f01f5058608d811d0ddd03e67ad816e813b03e42238161150e0e140aa844d0ca202748168a74813b0fa41ef809d0741194607c8447070a0584543831d17621a2453f4161889a05821c2c44701f22a2c2268a710d7a05c40aa8a8f0a7a0e14543836500aa11bc36b833f19ae2a0a1c2c0f9088e2a2c547853d089a29c435e817102aa047418e8651176229ec0e98c8f1e0e2a0c34583850d32027c0d482048ca31af401d8a74889b03e4223844c8c9b)) (q (ReplayFast.packedGroup 6 0x239487889be84a7094449682f10d36094c41682cb06221a84144482d905a0944496910504a520b6128892d05e2094c350c1ed122207dc4ca469b84a210047f689ad04a624b487e891084a70944496899b080204ec45b82e5122e0bc430285810d36277c10486a104a51a6e128855988023fb452e425782d23932128c2510ab224c409d89bf138a239412b89a310fa43341f98db10cfa1c740fb896f017a3f8c786455984a226fc0fe88e484a3095c09d8559123a22f44f290cd0d3620b410480f70d420942416c16902d6268417680bd1dbd1a6e48e896502a643944f24559a2260b2c88790a704ae04ec34d85d3105a420488b82ed017a0674158903503ca00547a285590e0a17b2840d1130276095c853910f0d360b2c3e68885162e19ac33b8ba101424204176819d1e1a0c4486d81e503860a247a284ef17ce1c14865508184ae04ec4429103214d1a6e165910b222e0bb40ce869b1cda420288bc1f7222b3f1c43a510b910a278c8858e6d12e9444e88790a704ae04ec88981fd1f8e2192889c1fd1269443e12b813b11e2216c15f90f99b622b0433c50a784ae04ec85350f782a6439610490c2a14f298448b88b71f8e277a12bc13b05d6095c4df89c511ca21f487285d3059a20b418881f712de429c0fe8930a1cb26fc4e188e521ca39b4878c1f712dd43964e189bf126239e673c86b4a1132b747f785790715095e84490b104ae2992853c0bd21ed20b61eb90a702e1095e09d82eb21e2422485882cd21ca43e418885d3117220c441682e907e62c5c86d866b0cee2e840968a4f014203bc12b819d21fb07dc4ce50f9923a216c17483f3162e19ac33b871717422c9c2fb80a111be140474550e5a11242c48788919216243fa844d0f1221e0b2c87e90f1221e0b2c159829705d604ec14090e5211224740fe8964a11343e48449082a21f43c4857910f027622e4532910b133a39b4531511181120352887d0af21e243f687e90ff83fa258287ec2bf11a243fc48d50f1827643f286dc2cd0ba60544878803d221e430c00581b9040e001415842578382070c06984c702e20ac4108825721b63efa887c2cd057e17ac2b18e75044543f687e8297215e297287ec2eb21fa44361408a5c9f8f082483e8f7b030a3f1a83ec209057e36c483e821c9ef70ba407b8f7aa217140c15f8ff915821c6a884c0e71a05441e163866d0e1a2bdc2ef808921891a863509082a20b26740f98960a2070fcc4ba8b2722031c6c3368b169ef73dec6d841d98cee1a84353812b03b20942840d081110943fe0918e6f0d69439687e90e5138a21f44e1893112de0fcc2668b2721f739ac2ef50e5a1fa43fc87c90e521f62592872c1f3134233d487250ff933e07cc4b150f990ca43e445d50fd94c222dc4df90fb962e33d433550f9a0e21ad287bc19d0562095c0f250f5a0b2275a738c4531ce143ce231857ca1e3233c0b2845f0bd543be0b280150846085a876c39906b943ae277856d8ada17aa874c45b0af9439e0fe885aa1cb1c2c35a509f81ee427a631c18718c5438e1799088a1c3245c0a9895ea1bf385c7f785ea9f8f0b8c1f980f71f8e04b2857c2eb215d42c616682eb216143760838aa2a1b70d3c03850d98576177a868c58721a1435e2c383b1077d43562b185c4a1a7161c2c88fdea1a3164426c50cf839e094276dc48d1db5433617082e913c941860cc82bd0c792f8e73884bd215929065f18a4112c6133c52f4be3a0c2132c5f15061a0c2257a865c2d30ace17b2864c2d30561431e0ec86a6a173070425e907388be13d277ac2bf20e62c5a34dc209057e067445d80f7213e19ac34d90b91dea0872862c4c7038938f616f8e3c9ceb39d458b430b84120c2a861c2bf20ff41fc58b509d9b364274357455f8abe0ecc10b4e6d85da0b2c7364e4f85d2393a860c21304e519961e78664a0a30b7482850bf876a158285ec2f9019640a285dc5d7042a0ac264dc6770e2e326a85cc2bf023d42061049080a16f0d0c1b250b5962e39bc2ee50b39cc62c5a858c623215f0a0418850ad883e149a840c2bf2102048a855c2dd060142a616b82dd13c913b61f884eca14f131c80044ed89da42962b685e89b270bdc6c950a3890610ea850c29704e937063058dc09c970bac30b858f1c952fee17b8bfaa13f0b84350867704a204ac0b480a103c906ae335866f0d4e1a7c0d5509d8d421a9c0cb8aa3019603bc0f2816904a1426e30b892ca133070484bc45f211542560ba81e4a12708441585091833a399c847c1c3007a423622c8164a11700dc0b250898cee1c5c67a82a7193539b60ce8e6d0e3619e464d508788b207125d8c4851761421633686b11b3539b6163866d0e1a39b264dc2e91935420e3358b16a10319bc33a869f0e2a08742ef8151098e070a736caf71cda177a72ac3010ac63952820c2f92081332e0228ccaa0ff19bc34f821ca0fb1a7c33d507b88aa15da83cc1970d4d41de0ed86a6a0eb0bb418850739cea0882838c7130c922c5a783c2c71e0e2bda837c1c7038600f4467506d8322063c62b506b807a00ec11f50698c1a335a290c51b0a41419e1218041048141961f982e902592e861748ba0a0c700e41c54e4f8602393c6d8506189a628f282fc3690a4a0e8282ec34906c9416e1a18da587f6369282ac0cb20a9416607b88aea0af140405081e8a0ab) (ReplayFast.packedGroup 6 0x17540a4890f0006116423f843b0022360c20b80010d97149c05e839c80030abc14e85290a86071c365837700022bfc0e5915f019a2a92365cb7703962e340c480cd1529105e2ec85d30a7e13d2001c76500060ddc1bc841718122a4c5654417921e1d94001837922cd000e3b291510672000c83984171812227429d8a2106c203345a08aca882f45440019073121e1d9419c889d0396459451286b70d763b4c3558d95075614dc5c64003921e45840018a931596105c8b28aa880074584294890f0eca1bcc8b48c091596000457a81cb171206240668a908003112402a83ab1a0a1b3436580030dd639f4769865b0002029c20a81ef09a945a6487916122cf0ce41f383dd073a459637981cb22ca459c0ca80cd14f9459e0c586f2a2cb062c55b441786720f9c1ee8416a2c345843b2852922a22d0604482af053a071c19c8b41181206c41ae8944a2c31d94294890f0a8230445a0c46f08862d02571caf503162b8a892c3e707ba456a839c5d90ba641ca3b2d151067217642e98765178e11648929165179544964878b77098e1d945e384590bb20abc2eb829d029211fc21d801102c6071c0e58b7d0de606240668a8496ef0ce444ec3e722491d962378bc30de6065429e8b9f150a3adc5bb84950dc20cee769833a8eab033c57446f38de645442ec85d30eaa2f2c22f84f5121e15045ea47558de62f0c8a885d90bae174c2638765178e11bc21f853709321b848b08755120e23f448184d31196152c8b38ef7113a2df28b3c5d308c6056c4718bd0a2c31d9419c835ca2b7072c1ce4765829211643b283390bb2175c3aa843b123f11fc882476588b21bcc5e185d90bae052429d84a28ec3150c88244a389461d848ad891e894712ac251876508752ca677b91048eb3305c5498ad68de71d6459486f3174d4536017914c8eb32ca48b08758a2cb13d429f9104a2c731cc60a516186f20ddc3798abb15262eba487c33922091d668a8875911fa0ce42ec85d702920d7422c843b094a243a594d15106722c748b088fd16220d7c1dc8eb7165145861bb8379155b2c945498aac8b4f175c2ea848f04c6169a471c9070aca238a6e2c0411b89457e0c48b9aa2bb075446c515b894a10ea8a8c3e707aa0e2454983868f2f455c0a4846522362e2456e818922a114ae25c852b09a9014e299818b00a61e5a8abc14908b2428a58ac53709321b8c73e8b151fb300ac7ec511b8bb2175c18e911aa1e7175c2ea848f0b492e561dc8b949b1b175c2e98b0b04660ee48798b94966336343724325808a0454598832516153ec629e8a8c8cc3452433091570a7a1272330c66117b212247d88bfc9b232b946c8915997fa2f641cc8af0a2af110460051558bae174c11a90f2a2a708d42be4f1989323c648a35151a292122460681a9009a1e5c29a8bf4a14717642eb831d21453b6e18e8edaa29f009c556514d86fa3b528a5c24f166545262ec85d702920c6c232843a9fcf2de45cf84711fce3c128a2c46f08e22e027f3c53d174d2dde221844117a10ebe1bb844916ee0eba36cc47d0306066c36c816681f3062c02d80f89fbb06bc7674e5980a6062c0e980f89bf318b4141907499c711c424d400186ee112419f80011da9334e23f8543096103e623880f88dab0b441f78fe682633f742dd85b7228604c462e80391cb104c62db85bb228a3f742dd85b7026237e41aa8b5e826316dc2dd8cd31bae16ec2db81310d923652098c47d0d1e04c436a8ce2826301943478131031236a4695824b1d1d451e026818900e9451608a8d689fbb16ec2d985b722691b761be802f0db91c7e38f8fdca1c343844df51438b6e16cc2dd8457226b37d41dc8e0e87b30f642054e45a26a39128a0c2c9221e0c420c2cc591b3206146ea513f98b2063c6cc513d80c205f289dc7090b2a3d1289cc8d1226f026c0e2513587723862899c2cd0bd53dce55a8f7302592a2e1078523151517be16686270bdd44c617d8602a1d70ad418050bf80ce1dea59bcb37073d39ce13f8e7297bf0be45ef4ee980aa3ba2647c18b191d0ab616990ea842b085485f429b855a0274263829b038d44be01480568107413c041501987e640622f2c0650bc92b0656086b09b9f0ae46e7512d8322060c6ef50bb823642ea7dacfb5013d433618e814b219944ae0678fa6a25309046e1823ea24f0a5413a4dcf9cc60492628cdcf03123142892c3dd07391ae673786b8a24701ac78e4ed785b63b5a890c709073d447e1ee83e7074144761fd83c0a237124421d4b37966e0d4a88cc193030a377a5edc43b03422f6a88bc2d10be1444e1b8839ca21f0a7c14a8240a217060c0c78c4aa1e30524878510587ba0f9c1cd4b6182322d82564c2c31591440e5408195175543c60a681c2a1cb117c27e50db898e0272866c49109b1429e0c78c549eb7115422c824098af03bc1e0422b859e08aa5c9c3cf17252cbe7ad8b2f03163122597cf5b18ad23862118b2e813302640114771883e1dc246ac8e103e223525cec2cf173932466488dfca13b27f409389409d630b3c758422f86fa2512112c22f04493f4e2ea820b1fa5420623085749fc701940338f2a97af39a45eb82b0980f10ac20f857497270f4c1cd482d84861554350cff7180d004e0098b9283b30b940ec469b886e10942bd425385f242720d5c1ab162d0946128892d04a6))) (q (q (ReplayFast.packedGroup 6 0x240a21fc339123e2a4207dc0fb087e29f454c818b18e510fe001804f032a10fc6d58075004e12e45499162897331cc569443f80062e345c88a931b5e2ada07dc0030002452424380fb032a10fc5c68b9715260c547b4443f80060d240278ea9228d0d260008465062a2a4c5928dc5175d0c560008465004e453c6e28aba81f700048a48487199629f4550818b150208d454e8cc1163d020e0c48b908007000456e86f507ce0f54263809b071900060a48001062a446c21e80fb22ae020c0018349178e00ac1bb8ed50a763f5a1a4c0fb0106000c1a48fd91cfa1b8c29b819509390d265cf80030106065407d85370292000418a911b087a29b40e68f4504c62f4c2368d4d162a06a436d431581f600048ab808300060c5429b843f06922df472c804d15d21bfc1cc8bce8693000c07d80830002455c18a85371fb239f43718b2b032a36347f34315978e2e24015844906ee138c76a418d831a11c429e8f1881f703ec0a485d70bb2000418e8315182a122421d8463182e0ee45e5431581f6000415782a50a020c545c68c1314d90c5607d8bcb0002455c6048443153e020a07dc0fb0002455c18e8083000645442eb81491526117c83983151fbe446c244834906f22b2c5698ab708862a7a1a4c1490002117c88d915701062f1c2988b7d009a1bf2189c1d5082d03ee04180730002455c1b3915111fa00048ab831d010645442eb8149032a06246048b8920e60c542488fde8003020c039800322a200045df831317ba0d8407d8be115262b0c1bc819511f903ee0008bbf06262f74001808300e60d848a883e707ba0ddc7ec88fd1cfa06343718b8122b603ec5f24313810600045df802b00e6000c8a885d90bae052422c852b17c211241bb8ed50d761bb418981a906922f9423f843b06be1fe21a4c52d1f150c4e0008bbf000614ac5f08377010600ac2248ed50d6e116418985d90bae05246e48d83002210ec25c8be9046a2e8a041c00322a200040a4808308b2455c5df83490a562f841bb91050bb2175c23f843b1016150c5f8452b8002455c8a890730a8a2fc21a4c0010106455c00191510a5214ec8398be0810700040418a89000600045df8bdd0a562f841a48ac30c7e2e0464780cd15d918fe8929104869314dc22186dd1d0a0d245f281cb15d914ae0008bbf0886000c8a88a9320e60c545618529035200bc1bc8a250d7639f432c86e31f2a2bb41a481cb17ca11ac24a43499702451431f408381060d2429585310d9605242eb85d9063a3054244843b08c61bae1dc8c168d970c7400191510bb2175c0a48a9308be41cc88d843b0a5211a42448ad3172218fe0c5840e8a630c742ec85d702922f2c5e7845f091210ea295c00322a20524298852b1796117c18a911b03522df40c581d51a9914ae23580030a62110c24a86e31cfa28941dc8759047a2ab21a4c083063a000c8a885d9055e175c152814918122f1c549845f1596446c21d83791712122460681e703aa260c1a4898e8107020c295863f178e034457a80d31d0a2b2a31fc63f179e000c3658b7d0a6e10fc72c839915d11b2e0a485d70bb20c74244843b08c62f440018537087e018c7a2824b173e3cfc5e9846d0aa61b2a31fc1490c7e446c23183b91842072c57e8e8501a62b5a31fc00306ee14dc263831d22a217642eb81490c7e122421d8463172a062c23883770a6e10fc59884988c7f2e442a5818b121914ae001915115222a1429b83770a562cc47aa452b952211c42368a7d154201bc79f910306ce23f2041c0030a562a141bb8a91087e14b428084c7063a454415782a50ba60aac1f186cd0dba152c4c98a6f121a291c0f3803d22063edc041915501c22a741198565137114ae001852d0a02131c8a8863f087e152c37583770dba1d94066852b08c6243e1dc8ad68ecb243428082af054a07ac536899303ae2b8a375c43f0a5a140415782a50dd603340f58ae914da39645be46eb898e0abc14e81c7157e0dec0d889548a5700dc0b181a9087e000c3758abf06f603ec7bf852a8dd700dc0b181a908d610fc00183770a561bac3718f548c7f000c29684c7178e0ddc5e385010a9618fc23186f38772303a31fd15114421404152814922362d345c484b703aa264a25cc46908fe12042428be517da2e0425c8553028a18fa36dc2331bd51b360e681d514da29f2271ceed228d105e0c4804d1b4e451a001c0010bb20abc2eb82a50ba605248a88bd9063a455c5fa8003082e2fe422f84f51fbe446c2448b8503ce2ff40c581d511b20d2446e4417974e00045ec915717ea105c6008bc30886138c5c28f450496098c601855308da14e4365c4950dc23df42c144e380022f645e1915717ea110c27186e31cfa453456385391cb2033c57844e388e214e424a44178bae174c2319153174d000e00184e318010c562ec85d321c9000e1dc8bc280030004001845f174e001e6e28b1c800700045fc800317ea1b2c5fe84b90de61d9420b8c01088611bc18a819503162a345d38b850d7e300c2a980fb0dc61b8436d8ed3000e0cfa365c00117f21bcc3b2800317ea110c2378195031614e45468ba7170a1afc2458c0303c22cec24a8f4715c1138e2718ba6882f06545468eb7174d000e19c910500020ce400185431809000e2ec847f07ce0f742ea86ca80031d943799151067217641f385d707ba) (ReplayFast.packedGroup 6 0x45ba82af07ce0a741ea8adb03920e3c0d9822e95370044179819d041619cc60c811d053641ac0118fe321292a26178904c948f06440d68aa68133004404a8098944b004422f8be6937300440b0800493270034792498f8aaa43024a8c0b90281247e15c8d9a921b0be474648fd87f21802428c2b92155212e0c78a98902b0bac40a483d84fa3a8a3aec2f10eb920de17684b6906318446c2482b8586048a413c6230e1d205613e8dac901f3e940c881831ba5202e31684ab0b95180e1788602901302f40f448078956153a402c00116ae20061dc8b6c8ffb00040d780568f070abc3c147f9a216015a3f6c18f0306064462647e58002070218dcd7f03123102008c31b00211da616487688fb706bc64e47cd9b8e062c6c747b7888600c40c88d8a8f57028478a47a1a1f63fe23cbc0a122211e3e04d8e968f0700040e1476d85a23f92092c2c3036204923aec2cd0c220c4239dc2bb16a910b6164842c8d37182c5fd466185fe050231fc2fd03d910de0c88dfa88670bdc140858f214242ba216c283062110960008ccc82cb0b4c27485ea80330b4c79d401180221f9415c81230cda1ac4180866100320b6416e82db0f4220f4834873a803b0a5469f4019905600443f282010eb90046008801d00321e82010c61104a1006621b8425085a10cc41381f70eb900463b680210022038c0b2876d0f6e18fc3e68209003118fe14088308617189c27490008033059400e87a10eda1edc15f842d00320044185821d10620a043ae817d0f9a05ac0c7819118663454255807a86171db473a87b682cb059441b82cd0eda1edc15f830b0f06189c27485eb02461a6c33586770c7d1e0e3b68251086e10942168433104e059441b801d0f421db401080110c2220f4293850301c63492185c01d0f4210cc2168425086e1e0c18581f3104d0c2e00e87a10332059441b82cd0eda1edc15f86270bde3e4c1888809107a0b5417581270ba20c2c3e6463f8c5a3e4c8578311107a1f341778db10e7505962ed8660813f2af47358ff8803b19843ae82cd0c7e1db43db84250042004400e816504a217bc404878b0f06027c0a9808f01c631e23c5c4e9166918fe31f88308edb20c414182c900420044072863f0cc21ccc14f83108ed309f46a3476586f23582296c2c90a591cce2b782d104851bf610582f71f3d1b6e289854c8c7f188c330452d841609f412144a38576366a190cded031231ba18fc20b04fa0bac138431d85ee39ca18dc6fd063a0c84255831b027e1fb218dc31d06360fe4296431b85fe0c8418d831d0dfa12ac21284370c7e1b6c16e831f07aa0f5c1f783ed081215d4251880f226a2b24145878b0ce60a3236dc76d0946214431281fb0f1d18fe31f83ef063d18fe251876903ea1eaa18fc31d0dfa0fdc31f854308150c761fb8433085a0c7418f831b0e660e7431f80bd0a4e185420580d106be1b6a3acc3df08151cce37e842d084a12ba37fc3ef07f2183c20546fd863a0c6c1ae8321864204fc3ed4321863a0c7c1fb839d057202841fb831d064204f439982db024619ac33b812b18ae1ff236dc3ef09462012366c2090e211b2e1fa83c08d730bb476f4661894620da32cc44b1fb918fe1fb89508c63131c298c63f156912e635c81268947128c25c452d863a0c7c29844b98cb212e4318852d063a0c6c1908e1306ba16dc73d88148cb312e441886318636384c5e18bc10cc112e62968659063a0c6c1af84b901a23e4225cc31d06360d7425c84ab0cb22b1435882c70c3218c442590ab0fd9196618d831d06ba12e4255883089730c6c18e835d085a1094257831b063a0d741af86cb0cb20fb425c46598042004407285db0866109418d84f50d9a202c32c8d2d01a60dec63e46cd956a19d438a853b15791b2e2ed8433085a10940108019002210dc18d801d104e1b2c27a88070cb2132c70c85c31be51b2e219842d084a10dc18d8ab50cea1c5455e86b5098e35445f54661880e102472f452d8a5a200232cc37906ee1a2a31fce6f157914c6289839a8a5b0b1c09f813d0fb61ccc295c2db09c7398c55a44d58ac6031225cc31f0636408c1c484c701121a2a251c3b9018912660198bc4887f12f425f81ea882b14ec0cd841509a9106e0308fa08693013c0148b3e865f111424c432586f20cba18ac54b038a252a133c4bd215a13d2003ce7f07de0502001c04500022b7c133400180062e9c001800108ca001a076c0ed16650c4e16380fb9cca2af2041c18b16f1000e001808301a22272041c00106ae3cca001c00108ca020c07d8dc50626000c3cb8b188007000423280fb1b8a020c58c81490002119488d831301f60c94000914919960c4c0ca80fb046a020c0018469009a0d2403a8f390dce1982189c00101062b740d4914908ca05245449157223612245488a7d0a7a2a640c586cd1a9903ee54080830002452407d8491174503ee0418003175e2a4c5d18001229211a4244831517660c4c5bc408386721764000831b0bae11945948001229203ec0418fb10a6a2a4423f8a98810703ec001853d0a6a106c60a8b9101062a4c54d84b8883700048a4847f18122e245498a9b159503ee000914901f610fc0018469083611fc6048b891526062418a8ee08837106c5c48b791b462c2a20dc0030002119456e85d90bae05240c48c73182a3034251841b09d6)) (q (ReplayFast.packedGroup 6 0x6b423b404780020abc14e81c10dae1e0a018c333000200c45b18bc708a2014c0d481571522063c5c58349008e0124025804d17ba2bd459e8b8904c212444924157855e0a7400080d30381014e1998031178e00045b18bf502ae036c2ec85d300a630340c984fd06ea2bbc35d86ab16dd064e199845b0de5014e2ec85d30a82414c379403182ae036c00085d90ba6014c02b8bc30322064c5fe846b0a6600c43db837504ce13f2018c00100ae06445e1803103521b4474d86e31f65064e5e1800100ae17642e985d50a82064c5468325035210845f1905306ea07346008aef0d6e39f435986e307222c7c197cc030b721baa192c5410002015c2ec85d30c9a0dd427a826788b60ee4600419384ce000415783e7053a0f542e9832e80a7055c06d8001055e0f9c14e83d50ba6014c0c983250a82099c197c3891d5d099e15783dd054a0f8c13380cd113a079438486bf1f6e0f0a133c5d30baa099c5f1432580020c945b5819101a6106a192c325100a175c2e985bf139d0c96235853d0bb2174c0c883250f6e0cbc1ba86e31d36059c0d484fd08b6243c066911e8327036c0ab8053088614f400082af07ce0a741ea85d303260e240e084210a820e1c0158195031a106c235840f15660e3c55b441b80022dac1928ad2870f112454c41938022036c0ab8053088614f400085d70ba60e1c20d8a790322112454c8541089a28c454e8193157111260008a79032217642e9846b1f661edc37183751d36059c0d484fd08b60ee454e441b82ae065406d853d120615041f383dd0ca90e3e378819507ce0f742e98907071e2f947f48a6c871f065401584430bb2174c2358fb30f6e1b8c37383751d36064c79c816700ea06a4025877109fa078422d8b44870f14f400083e707ba0e1c5a781911206150432a4387888614f400082af054a062c481854103ce23640ea8b6b153200c40c640f980520632029c00116ae014c0d68abf01f2034c54240f980022d5c0c8853d00022d5c014849d0dce3ce4759875480a700045ab81910a7a014c54280290da23a6c55c4053855e0a740008387038214f407c8bcf071e2df4066805315d10e3e008803305560f8c0a5841b00c209e40708fbe81f30044157829d0002070401983e30a82099c07c848b03c2106c03080931f51099e2e985d50136099a07ccb7d00022d5c22282af054a07340f2839901f22efa1c3c00116ae08660c888ca82af0ccc0ab8bc700022d5c0c88bcb035e0abc14e81c31195055e1ea83e7070e0ccc06d800102ae0e3c23384690892000410c880088930004157829d03861122234c01107aa0f9c1c38001055e0a740e185d90bae11a421d85a716c62fd40d783770ef1169e0a58471170a0ddc3fb438f81b60ccc0ab83d507ce0e1c00082af053a070c2df86dd071e11b423886eb06ee25140d78b710b4e2d3a375cc030b4e2e1236ec001055e0a740e1833308932d8c5fa81af06ee25121c7c2190002174c7988b06843314e42248031035e343a0abc0010ba62fe45b38c090a7a00c422881910dd616fc1c78f050dc63a6c0ab821909f50e3e236847100fa169c5c6433381b6170c19984b5071e42fc1f383dd1fd110f60d88ab2871f036c2e184b50a86447a199c0db0bb20abc15285d506660e3c24183990a860794293438f8906170c3a58f37055e0a940f38483096610f4000829d03860f541f38f77070e0ce43b08063166e0284066838f00ae45644258b84871f000436e8b6b172230541c78bcf03060ddc46646dd8dba212c40246dd971a2df436e8ab69097060c8ae4761855e0a940f38001053a070c42588ff100a06bc3b0915d171923fe46587611009212e00082af053a070c5b5884b071e232a3b0c183031e29f2199c0db0b86174c2ea91050a860cca3a9c76109690e3e0008b6b035e3052199c30f0c69036e55680da830f175c2ea84810b49036e06d9105002223fc0c38c1101b62fc45dd800116ea17642eb83dd0ba60f8c23f8753120e3cdc21d8c27087a115c5ea81930d8236545cd8b5d0792450c2d3419380623a6c2b28156830f036c5f8846f177600045ba85d707ba17541f1818717360e3c38186bf0b6a2a94613819306663d1c7dd438f81b60f741f183bf165a0e3c47f418780b600045ba818708de11146718f170dc1273e22d857481b72ab406d422f83aa291a06dcaa918560f7415282ab07c6036c5a583c30e122e6c13d824f139d036e0088aa91856036c1178c11090617642eb8abb17aa11541dc8c26845f00045ba8bd51776175c2e9846d07723b2c6138b2d0dc608dc06c8385007643a411740db95522b242488483154e00045ba8c11088a036c6154aa798562e6c1ee82a505560f8c5a583c304f6093c4ec8aa70b892b265548c2b00022dd41ee83e31592304422290330dc21acc56b8b4b07863c8c3848b9a95af2aa46158ac9182200045ba844501b740cc37086b30dc63a6c56b8aa500022dd46158c11088a40cc3718e9b0052055c10c80db16592b5e5dd800116ea3edc5cd8ae501d62bfc0668ada959300442ec85d708ae2aee3a9843a95532aa46088131120a2ab61c78b2c95532eec5548aa50d7e2e6c0008b75030e111467186e31d36034c0758ada95532d7c08a8b4a954f370c5964aa18bae175474f4a9f883e16921c7c00116ea063c0c18aa508362e6a117cbd5183e) (ReplayFast.packedGroup 6 0x99c30246ed8b3a165c10c46eb827a277a1e1c3f707860f4420546dd86864472368c19d0da11b5e0ce8e8b0da307947338a2503811aee15c8ac110a118061fe86008d330b74344c2b521651a161f78f748cab0fe41f7860504ce181a328c2b90c9b398c091451f8a3e146410c45e584c22e3a0dec1b9037a0ac22dfce9d1cf5169e16990cb055a39fc26e821884cf121c73f84bd04cd148e2c78aaa8a43067453a84b68a1711fc7624509897a122410c44d989561712234c3f308d1125e335870b092d11ae6e7846b0625125e57b8abd08d702242638af288d30ba433b8717174217dc05085011601119e200836f0a320e82008c011151511860088b9c889b00445ed444b80223362224c01117ad111e008904288870044868443d8022434a21dc011206d106e0088b42882f0044291441580221482209c0110a11103e008868887c700447b340c980220322063c011018d02fe00880be834b00440d243c1802219421d5c01116f50e96008841282c300440b0439180222f9a1c7c01108990e260088fde870f0044285438580222ce21a4c011204d0ce600890208667004426c43318022407a197c0111f7d0c9600885e4862b004478042a580223bda133c0111d710866008843a80470044011418187fa163430040db84fe3a8a041d14b16f1014e0678156804b3a6c075401b81b6020c0298493004a006c0c085c922760f9c1ee915b07ce0f741d280bd1d790606008814b0bb20f9c2eb83dd08c2446c77b839a8037036c01280010bae0a742e982ab003611846e1823f0aed006e00880db004a2c4402180830296006c0c0806b1ca106061ee83e303020f74012800105560a7412089b30ba628d42ea8a370106175c1f1870321e629b455188a315a21c2c2ee401b8022036c012800105560a741208b110086174c51a85d5146e020c0a583dd054a0f8c00d8f111dfa228c10c90f315a208be3358ab484330f741f181818786289a076c41904ea05e206dc053004a036c07c8b9f174606442378445088e3c8454086e30dc22c440c08ed301d9060606c80350709036e012800116a6020c029802503220f9c1ee8a6d174e14f47f489028107014c012800101060a742e982ab0302014c012808305560a9406d89050b6209cc4768563043223dc2e9890705762da4684421981b618bc48041879cd617d20c0c241043103e60008b5280a7014c07c85d30bae036c0128187030208142e9821991c62ed2102ca810002063c5a9418780020a7415582411eb616f40c390a30ea5061e21784b2830316f483d40f98022014c01285d9055e175c14e82a50556060407780f90296121421d8c0b1be23d6c06881eb0a02227438481070ba6086474485d30baa28e485a89b481f3036c0128181053a0a942e985d5055603e413985810b6e2d7c0c38107040a335444e8f5b0142086454b8a368433229485a887a840b036c0c0802501f20aac152827316be441207cc3e707ba174c2ea80f9040a18cc2a18e86840b081413c40f980be03e403d8205827a3c9a07cc0f900be0f742e985d507c609e4006800f1e4e04441df90a3094e04ec31b4181804a036c1f383dd054a0aac1f181810b6e03e40c38271078229b47f484b4832712146f8418181a206020c6c18316f106061ee83e307861c1c44e40f98b6e2a82029c0251755012e0c780291ed100c6000819103162d3a012c031004a00e47d58031004a00e41f383d501a60e3419840498322060c5c440478e421c940f78722804b00c4023833301b60004024804b00a603e402b8ead16c62d9c53c8b5b032a013c46980250ded03e610c8c0915222f74225818f0691014e02385d90ba6117427b85412209012e02380010bb2174c025845d0dae13dc294854100a62d8c53c8b5b15662dac0ca8dae80a706b45658a6f0de22b0a025c00100a606040258b6718122f8429e86f0809706040ab803f000206bc29d8b6316b6065402786f6809300c419980db00020124025818101f22d8c0d78c088303000453c81af152903e606d83330062012402580530a7a00040ca80f916ce1114014818d171a240c248870900de0f741f181930a9503e602981950a7a014c2e9849d0dca1aac1d584d3120d014e3fe8bf88097012419c800100a603e402b8bf9151a064422280290a721b443408e9b0d661b8c025849708da0cba07cc053008e012429e80f90732152c4a540f980a60004023820514f206440c08709092201bc07c418194e60abc15281e5119229f207cc22f01f20602117c00114f2064429e81cd1a9903e61ee83e301f108160ca88ca8327145c0c080f984c609841e1405380a601240008b6317ea3024548853b0896063c0148ecf0d021a1435986ed0d3208140e68ef106ea3e2c606839915ea10545368b8880a7012402383e707aa0e340ab805317ea3024565853b06f62554815854a80a70124029853d02ae000407c41578002055c21e8b6682af06bc0d68ace81f340ac18a40538672000402b8bf9151a2b1c0c8853901d6291c34081cd0d66012c5368b84809701346c84049808e00042ec85d70ba6117436b84f709fa14a42a090cd0092012c02b8ac717fa08bc5c2404b80a6062c025405380022d3c5c88b13156d012e00084711196012c53c8b6b156607540138416809711140d680f914dd01260008b6315222b2c6068b890fda))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae4007801f0292039472a82448dbf0a540d9861507f23fb410f82b9001e007c0a7814901ca3954123401d87ce185400e86150366003c00f814f02920f6c07282470b6a24ca029c14b029a1b7c0294779958a1ac23b9c14f029201223b1c77d0d6a205a1f3c81b036610bc0a58017003e10e40a783e70b5e09fc1ed829504e21cd609e810c87cf206c0d983e705721f144118e4f027a1cd23a7c1fb0ed50f9e0a5827f07ce09da147c3f9051d1cde30c86ee8e530fe480747118d5e19dc38b85ac8d3b0aec81f46078c5629da147c61914ed07260e4828f0e2117de16b86508b5b2e8482b8ff88aef02ec53d42ef85ea052c0a781071641087e16d82d70e51063681f81858d6219b47b7408385f6052c0a68b0480a7014c3b7879503fe1e8a029c0530eee07e43c2405383e207cc3f3404780a60bac0238185052a0a0c0998082830b014c17687630f0e07bc3d2408380a60bac3ba874f05d60bb40f78792808f014c177808305da011a041c08300a60bc417687ad0f1a07bc3b540838106014c17681850ede0bac17687930f22174407b818d0cf241920c6c2eb05da1e4c10482bd05aa1a7410f863c830b014c1758185031a1f4416a87bb0ba208248308786831b06140d9866d162e1ed20c2c3f300a60b540a5871b0cf204bc05082d50bee0c1c0abc1d703aa337a041c0830366014c17682eb05e20bbc16a878110721cdc3e4879d0f6a08242e890610cf236c2041c7870ef2014c17882eb05da0b543dd88470fa21e9415e85d104120664353866b024e07cc40685ef107d014e0c280530106055c21384390ba615dc3bc8c2682af007c00780e3061e2c42041c1850106014c0d9875b029605243034083861e014c0d98185053a0c44316808300621d6a041c435084e174c27b814b001e053c2db8273031a055c102874f16222edc7888082840b034c102418d829605243a4818d16a5014e0c2829d029e05242d6805305060c442de824080a716b42178427095e06143b18787029605340f787a503ca079c29f80528c0f2e6c0c18b748b5b061414e830900621d8a024c4d5048100c60a58149006201245b14309801e007c0a7814905063b0a0c2c14d029e061416682b1013a131c56c85ad0296052481d875a830b0c242d681850f120b2485a8772830b0c240c285ad829a005c0a785ad056106161868309030a034c0a481b10fb50c260c287af06121ee430387488f7313140a58149035e0c6a3dbcc470312363a3d7c14b029a053c0a482b1207613123bcc8430ec315943dd4185813a06147344755817207923a2cd17031634ea393c14b02921f3236ccd99035a329a0c2c2c90296003c00b8149098a0c2440781850e4e034403d835b06b2007c00780e302961d140a98d1b197a344436c8d1c8e8b05246814727898a181e18482c90296052418d801f001e038c0a58183031e30ca0c2c7730292052c407814d03de07f43c887b903ca079c068853f0309180683885e08bbb41c455e44c5827e1d6a1f4c14d029e0b2c87890db05610f9e0a58017003e053c0868fdb0221073e1fb81ce849b0b6c16e8744839f18ac20541c9898a17720d9c13f027a04dc0d9861503921ec435d87be83930afc58b90b50cda1fbc3a186b1207d06ce00f800f01c6052c00b801f03661ec43938f6f05b619ac33686770d6207243d7810b01ee36c467d812b0f7e074c49687908393148c42887be836704dc15f8b170cda1ac40d985650fde40fc3a141b3884e10e409b857d1a8904de310868482670f9c0a6814907b6073c1f487b105ae04cc73485d316a61ef41898dcf098e02240d981c90ee504ce30081cf07b60fa43d8801f001e038c17e87bf0ba20be43c882d70572052c09981371ede344467e8cbd0cd60934863460187b6073c00f800f01c6005c085872701ee33f21f4c3db039e007c00780e307ce053400b814f16220ac4177810b0e4e03dc1838d68839f007c00783db01c634ac00f800f07b6038c1f3814d029e2c4415882d507d21a24300814b1a222c3c15f820921060c1c16a86770d4e36c439682f9039e1e52300c2d50d120c1c3f943e985e20fa2262c7150c9643aa1f4c2fd0c2a05021f3c01f001e0f6c0718b0c87b7003c00f814f02923b0a1c8c5b7095d0aa626b82a90c0e0f3c1ed8e7f05321312154c295054239fc1e984c484530eac75541eb8b3a18020b0c06500da1c12033c11b023a008c369902880230bb4164819d0452004415483df07d20a6c11f81610ec22aba008c3e705da06741648e691cae019c00882ed059208a403381bf048a06745d4845b019e030e0f5839103c90046724815b007a0042033c3e70ce60bb472b819d059207040ac80670896030c81a4067859206740e082ed07ce360422f8ba91cd2105c7868067106d08a60ce83e705920bb43aa822905360ac23b0c06900de07923aac2ed07ce00ec60c80e48ea741b46cb819518811c2610c850908fe0d721f3c2ed05920c4409f83e70556000412085d9055e175c2e985751bf216c438487830c9e0702384c2ab000208fc12085d9055e174c829870902ae41ac7af80cf01ca36b400a90348e13158c2e980c512c50f9e155800104820f9c1ee85d30baa15c47f48632871f082c54d85d700021e0c1c782408e070fec1a184fe8def2ac409646f39b4a0e7c07785011d111bc622a8e8284cf) (ReplayFast.packedGroup 6 0x1d342624721898a1c843a6c1fb00391c86262879503de0072388c711098a10bc213801d0e4a07ec0f784af01061e52388c4c5003a07ec0f787f30f2a42f4396828b05e61c8a262c4c5027a1d6a262c711098a1d42388c72102960ae43af876b003a07c4388874c8ebf00740f8876f0e9a020c3af476f83fe00723b3c2db0ca11d8e1fa86068ec303bc7fa473f85f20aca383c3f10be11bf62a784bd0aa11b5e3108fd08d2f0564225406180c200dc2318424886f14ac6bc845902921c1c2418359096212cc7a1843487bb01bc39f438f88ca371211ac235119d0446006800b02210a9608d832f05350a76665838a82cf10dc02b40f9889a17641798e8b033a07942eb82a508a60a7436b80f901a6440a07cc2f320520a742eb86d71d1606740f2844d098e0e3c3ac80f902cd080e2238aa282cf02241ee8b110dfa04e4345885e81f30a7417985d70dae022422685d91d1606740f282a508ba131c2ea9029071e05d43b085010eb203e40b382b516221bf413a858104061a2c491420385b60fcc2fc871b0cda047a0b3c68b11d103e60d481cd173e080c34b8e9b02ce03e23b0c2f3052e0844109832f0dad1d66179819d03ca05d42e982d30eb20cbc08d90928eb30b4c2e982f3033a0a6c75286d6871f0b3c1c7443b85e610ea20dc27f08351d5e315880689b318ac26c41bd800206f23a7c1191b7110ce30b84328e870f5c3ac473f8002333a154c60d05511cf629f8e708e4f0bac41e46fd80763c4232ac27f0df9069615081a48a471854291452b88b2422a226c29d0f050dae26f836a84a70b5c12941ab858606aa21dd04f0875106e179841a886b104c2264225800208921e0c2811c95069615781a48613184c1e0426787fa1bb4302424d87fa0b34178818c843f084c2b0418d8c22099c418414d85e2185c0f641338c1e1952029c2d30a55007e04d8d4e803b1c9c21a842f029605340a78149043e007416590f10382131c04e818d003e13a4159852706060bac1838053019e055c67b81d31bdd014e165879302661e9200fc01f059643c4263814d02920704044868b00a506360a6814f0baa0bc4158405390860b2c184401f80a61ea4165814b001e007c32788430c5a1d9c07190af0fa605ac68c4053829a052416581c1011243c4263868a803b1c9c0a68149003a43c472482d3031a014c85a87ee803b087c393814d0292093400e829505aa1cfa00ec4c7013a05340a782b30e7a0072159c5d32191007632782b3059e063400e82d92165007600e879c8e7b13a400e879d09d207d43b382d9098e0c4a126c4c7043e1c9c12680890e7a1a2c3f7473d8f2a13a43f381f70ea109362638727029a05240e082d3059e1fbc2ee87b0843f087c393814b029a052412682cb0b5b1d2435c424d829242f4396873d0fde09342d686750fba1c5404d90c515791cf60a082ef0fd116b60a58149058e441c126871b0cf219d42d687150fe62d5404187e6849b05340a48af7162e022473087b0843f1c9c0a482b9049a1cf416d903f0d62441c10f814d02920b4c39fc1c10112373a39ed0bd0e41093615c90bd0292080439f873d09c6020c3a1824d220e336a3a4c0cf03811cfe7e2873f04020524420903f09c61ac4883884c8e7f052c3884727808e1ddc3a4820103ea1e143b790bd07b51c46388903e8e47052c0a6872687b7011c3bb8083049a1e3439183db0f0d1c9e0f381e50a021eaa1edc77d07e6052c0a782b91c9e1bdc3ba80ef0b2a0f6a327c435084e05340a481c10c9e43c2392c14b0e4e1b7e0c181911bd116fe0a581490b6b0c6c0c1818f18910fa61f480468a5713a487844e385a61e2a26ac3430b7d0f6e179827a85df1b540d942498a063a2210fc01d106506363d88053803a20cc85a87b4803b00740c6805305de092410f814b029e1aec3b983db052a09cc2d0884687b71aec1ed87750faa12e40ff87c3051e1f3a1edc2b90ef2366a10fc2ef00a6087a124c2ef00a6087c177818d0491014e0c681b307b60b3c029878903f61d9a029c1b3031a0f6c1678295003a014c0f684d50d761e3226ac01d031a06cc1ed8295059e1354029c2ff0c56014a26ac4b907ea07ec53b8756831b138c00e85b5001e007c07284d50366053c0a48247052a0f9c0d9874f0c560632271c2ef043e0bbc27182dd05b614ac213800f003e10e40a7814901ca15d439f82470dbe211c30c879889c70ae427142ef803a194416d82dd05ae1d0c42682ef0fa516d615c81b304fe1f4c16b864c8a57007429581b30b1a16e42da8725031b0fd4007801f14ee03940c686bb102212e43c6474f8d762104100876a8e4b194435d82d7109a16843e946df859e20fc0ff87868a57109c21c852b0aea1c94007801f01ca06340c286de8e4b087c35d884c8dbf21443a789688a57007417f85a105150f9e30a81ec84930b3c3b9401d87ce207c00e813d04921ca415c852b0e4a0b64271452b857214aa124c24905721cfc16d90b30f6509260a681490dbe2bdc0448e6104911b7e33a8715157a131c0a681491c92092636f82db04911b7e15c83010d621c343b142498e7a07fc391421f8ec203120c6c14f02923de200ec81f07ce0fe4217800f003e053c0a481b30c2a3fb409e801d0dbe181410f824901ca091c16782b9102e07fc0c68722843f0f9c30a83f91fda04f440f81b3043e)) (q (ReplayFast.packedGroup 6 0x16c62d885b904851e4e0828149062a021a3c8c4a50952008a05fc2f9017d1e366b4811518b91e261d885608eb70ec473d468789d2399a2c5c211056516163ad8d8e81d3005400580e885531454154900d079e1a1c2c585850f12020c852456d8a2634fc49986ad05520a542c28219010615b23c5c2ad04311e2610c91308f0f182c15683db21960cc42c591308e9b182c3a647858b0a0cc21dbc55b01be0eda3c1c4ef09ba008a3b5c4231b6d1aa616e876a883b191420e4147828e1aa23c0c5d71d490c5e16e82db1169002618b80088d530c5c354441d862e1072322c3170c89190e18b86428efb0b6c16c88728ef30b2c39747778ad215c4197477585c203dc7b9477387da169a3b7c2f70c3234fa3b5c2d91331151e30985468d4b03dc4ec467b902a448c393451f8366147a31ec6790cf618f435290ce82670b4c099432588020c923afc60b055a0c96302858506491d6614180108e9b1ab41ed45479266144c2c286ad03660e9425385468e8f2b1439847418ade188c8a041258cd61c2c0928abc86a70d4c00a83b68e730a6485747318cf21c6c2fa90650b0203bc40a472f8c5a42ba391c5a110291c2622b840e8b0f146413343cd89c244ca1d0c5910b0e008a18bc3a1062e1f8c39186bb10750c5e1d087231076174418b866b105e04ec39c83f305d22ad41e6883501ee42c43e5431787421c8c41d83170e111cb616c86508e570ec45f947258a0e0aa2391c3a1105e0e8439187e31026404c808882903f21e7a391c3a1105e0534409470982761ce2314c34306d23b4218cc4010e110c5e18c83170ba218a2390c3ff029204e2388c54b0bc6153a0f5c50d03d51c2630286090a2618ea379c50d03010636200818c8c3b183c49643a18c3a0e8409f87d8892f11a424b446b85b611aa376c54d0ace053a348c3ef039d19fe33581228c530fcc348461d8ece0e8409e8730874318741d08629027a1aec3a346298c3a0e8409e87410a4617dc395432b868644745e68da507620ecc2a190ed065e0cac063461d827e0e8409e872e8bff0dc41ae8365007205221d0c3a10bfe1d9c1f786ff0fea18a47ba45ff87420fbc7ba83a10c5216fc1f985d106320c5c3ef900b10a10e862ff867f0c3a1bb441283f9156a102c33583d30cee24b440e879b0a460b943e380f7025602841d08513027e20640fc87de8cff1bb42e78319062e0fcc37945ff8c3a1bb42e783f508160f441a1911d01de17fc17483f3079917fe30e85ff07ea102c1a1870501420f4488e80ef1cf61bb433f8ab50b2a19ac3eb867705c204aa2ffc3f508160d0c38283d11cf60f4c77285190bfe03441338d4b08ae0d9233fc61d07ea102c1a1870501420f4488e80ef0dda2ad4335867702560b943d3892d10910f3618c8317079a19fc09646ed8c3a20841fa840b07a20f4c09f87f105b63dbc3358717108a3b9473d864f0a021604427862f87e617e230ec62f104218bc30e884f0b7f0fcc17485bf014204bc54b867d0b021c747ac83431f2e3b9230ec62f0c3a1d9c3f8462f8dda1c241f987110c5e2122388c6ed0e120fcc3b387f48def0b6c37b47098b9e0c6418b86f38d2208ba376c7670c2a18743f5464f8b1a39ea301c4cb157916fe1a186f28b4f0fe430a840a8b070b2477d41b7836e089205fc0bf02711486241839e8a3f067414b82110386399c01e801c8a13299c85a89c484ab2c5c7498254898b0fbc2f844479382159453144438a2613a42a6418d85e20b341f8818c8223044413c443d85f612da21ac09b190510be09e88a6884f185c301441b8c2a23f220bc3f71ec110562a98582801f003c3ac42a5801e0a920c6c00f03190936007824c84cf003c1334203801e080a114c00f0451104e0078508881f003c28f43e9801e1bb21f1c00f0e110f6e00785a68267003c0994099801e02621d5c00f21450e9600784348713003c76d4387801e111a1c2c00f08850d26007843c8673003c20d4333801e105a198c00f08290cbe0078412864b003c2074309801e0f8a064c00f0191031e00780c6817f003c05f4305801e0c22177c00f0755086600783a48367003c1c4414f801e0e1a0a5c00f0709052600783488107003c19c407b801e0cca029c00f0661011e007832e8063003c1924023801e086200ec00f0045005e0de8162801f003c01880170e9a1c8400e82f3010642f43f987230e59003e01880170516003c00e862b0e9a1f8200ec01d0062005c02984c48063003c262814b0292203c0188543008e0074029c74d03fa1f9a023c00f029613140a4880f0062150c02980470c460b2c32740318062052c26281e901a216fa029c14b098a0524407800f085e109c25780310a8a150c827852105da0be41ed81fb0fd100c600e87210352011a00bc00f098a10bc02382cb002e43c43a58030802f003c18283e8801f1d340a7842f001e13142138725095e0bbc0d987e7028242f40fb8794801f1d340a78053008e1fa438884c5001e005c03d84ab0e491c46262814b0e22060c3adc18f189d1c46262814b02921eda21cc189188d053e0a781b3808e06a400e414f829e13140a581491b3a060c6eb414f8e9a1f843a687210e22131421784270872053c0d9875b0baa020c17d87e703fa1d0c23087768eb71c843a68711036642f413f87ef0f821fcc171872d01ee1d461f98f728e9b) (ReplayFast.packedGroup 6 0x10f226ec60b09b9182620786088a370bdc7518dad1052182221ec2fb0f0e0f3c80386050a361e2a198c19d05f60b4c00780cf016a1b4c73387c30f021e0c198817708791d7e1638565162e39bc7e6404982b601221e5c3cb02591d3649e81f312f6149441d89ec8e570fa439546ad840207e446f45e7833e3f822b3c93503e625d226ec2ad05a61ab43af874d053e137475d85670bd513761e884dd0f06179c3c58560909b07cc4ce484b811e24f2406c6131fd91e6625384e50aa11cce3138732810b18340424793845641ba2c5c19d05e6162a2d5c7c9054e1e4a2ccc6150b1a0f0a2bfc615202d004e3cc80130b551326178884c8453183439284c9083e08a22aec59905de020c40642298a1a08a21ebc0b90a2e41544039120807700ec7da41a78afe0c744148654810b1e642748165109615541eb857a80271bec2838cd70f320bf408c85d50aaa15740b282b1034e021400942a98eba0aa4144486f8e4a0c2c274816502260f5c177443b8a2e10ea374c2d921d5145630985150dd22f22009c0130705219e13e8504909f35d41878d60909b185c216484b8c1a059439287990df6121c02947e58596185c857474f859e06743f2874e90933fe410390768f6f02dc03b80d48e730b343974641817a145c1cf864107ba07a21b8c62d05da405439c8812842f032c3db4105899e285207fcfa301fe04140238a7b02320acc10b8370908f219c26988c0908b0c3c871484385e63bea420c0bd1ff920fe16e88c484270004109483d8a4a20ee05e8d0a902702f43dbc5171ff91cce166907505da06740b284e90e6641ba3d5c5011011030e60c8f6d098e13bc04e8b871752011c05a80c28edb02f4007473389d23db22cec00f019e1a1a14cc29920290d3605e85170699165e13e80108b231eac00e43cd89a629aa133c3fd05e218142ce85971b0a099c04183cd07af11542a8424d87fa0bc4302859d0b2e09341eb8d8510261e0c0d0844c87931db41e783d105063d0c2b782cd0f6e10b42c8829f0b8e1ccc24183c8907315ac41bc32f0a99086e16284d30b9e049c047866b0ce23c1c3538693043520d60778f728ec30d0c3b0483389ca2e62418c2cb05123e4a417ca6d0ec1208641081d703aa3372414c48b1815209626584cf10d5208e31382cd0ade1c3c6a9842d05060a7c7e545678ace008a0aec0470f06071c0e281a1062a057401147618e2e19dc1fd901920ca17d41f08760904337840e98cec883b187c20e42178016085a00bc45f002d1ff618787528f9f3d2c3fe42678c36099a3d9c53b0f9d161e2c38ff28f17182c3c5474185061d023afc4010ebd1bce3158f9c8b070bac2c144438c1a110a378c2db0f651a1e16986868adb18342b642a98c160aa22d9c6130de50f3631383cc87c716cc37843dd95be0f72151c4bd07c5019e1518066815702840558ad0903f0b4c27485f0903b0b6416b8970903702ec3e2cd0b0f8a121c26a481985b20b7416d88788f231cb44c446eb85ae1baa1d9c60d0e4a0b44264805307a217ac270808307d22fca01cc3fb0686435c2c6864f0a223e5c26a83b31dca019428c8791007202c400e45ff85d20d0c1fd86770e2e04bc09680a101de342c74e85011ca60f222f6c2e705d221ba268c3ff068612ac1ce85ff20b5132616880530bd910762b78f430e1e17142c88082811b12ac86a408b9a12154c57b8abd011a022c26484d10839205e0938942902717ec7b283e8902333c40e98de681831bbc28980c1150d203616885730bd503061a180bb01823be401c480592ce132c4b54801a21e15c67a1857100451ff678d84128df30afc37c4213833a084a3fbd0ef20691fd62808d0a8fe7375c0c48c5c8fe344b402b47dd8b2a1f723e2c34319a21f123d3c0230f061e9a3e2c34307f6342c3ec8e9d0f891fbe0ca81891bd1099e28382668a9305ec7b584850a911fae29c8e34869b153c2a6839f08a60d0c1a684b284b7166c2d1825a8f7b12f423f853f0a4d1e4e22d8246889b11341658b7f0621099e17882668b0f0bc42c3451fa03a17aa109c175042626e41584217801a085a109c21302ee147a12dc25b0f790dc664580ff0e420dc43c947e988a6421a3f3c2a701c20c523f1c3fd1b251f861b2835f08ae3b623efc3fb1b26168479e47dd8b4218ca3adc3fb1b2616843ad840e80e30d2c03847db838e1f0c27a47d986861c123ebc3fb073e0e747cb836f090e3bfa3eac3c507623c222afd08f038d0f961f2855e8fa706741658f491ced1f463e78e270a6638c23e7c52f0a7238a23e5c11b1d311f2670581c48a1f0fec25583430a9e154486b850f03651f1e1b2835f22860cda3e2c4c10a4d1f0e0e3845f03811f066f3818918d11efe3c084de8abf0ec42af87bd98da008a399c56f20721cca01cc35d00720d923ddcf271d911ee60ad840e8f6f1e0c387448d891a12041b247b586862f321b5c5fb06d51ece16e82d711190dae1b583e88f632c5c4d2473f833a1cfa3d7c60b0c7d0cae0b28567074a0cbc250854881830d0c1fd832b0292030488947ad8cee1c5c5d08b651ff11eae08d8ffe8f530d941af8457066d1e9e0d081c68e130d0c7728d4b0e120d923d2cc55031237423d1c0651d1d1e7e2898b928f3b0424080801c8f37072c2dc479597ee070210bc21708563e0a2dcc20b04f5137e27884df0045))) (q (q (ReplayFast.packedGroup 6 0x22f458b80f70cd619dc1e581d880430084003403d800e00f4313801302ca13a4169851f05d60c442a884550af6155479b8a4f00260c2c1e88e7a807b001c09d89c11172004c003803d035203fc08f8b170cd61c5c33b82eb0ba241947fc82e9174217d407785810102081c417827a810311cc58b866f0d3e192415f90c304420a4c0a1844f0aa6020425d81db028d047e01e8a6481ff2c5c33587170f5e294c4ca8b27149900f600980070c2221bc1284007800e00f4009819d028202e417c8a0101fe079201ec013000e047c0a0868709c600f42ce819d023202e417c87f70e7d047e0038013035610f408f80828357001c08f8287035642a431c81ad0282270410482b51772094a0d6c689134506ae0818006823f004c4a8800e822702f419981e882073f1400940078026040c089897b023e13a4003861f0bd1001e4d489cb002613a410482df05a6001c50885d1010b0afc861812302a219ac83c81c2800f004c27482d30c1a0214003411f8226040c4e5811f035628444d48a01057e048c33586771b62225440d89ec83571374009411f941a044e089811e829b02ec1d2832f0a42152a089c103175a1a22081c013029a13a4081861f1d8227b40a680130206187c2748ec1136205340818013056a187c274816500320f3c2b1814105ea2c5c337869f044605440e28093012e033c1c381388207004c0a684e905a604a408981031129044e0a68129002613a416981130d3221f4081c2f501760ecc08180fd008e07140e380d5006e0c52089c129029a06ac16c81128357004c4d0808510e9044e0a680130886044a0a6c129029a22542bb8a00829b053416e81ad03f206aa0d6c689137d05360a681ad0d3628420d6c69b134207e453041ab8d1225ba0a6ca0d14ba07e44ce411f8e5a25ba089c6891389023604d84f2810742a432840138026023408f81130c3e1c3c4ac8f430106128420e411392c2004e046811f0026208c009811f0c3e023438784e109ae15bc0898f430742020c25085c4822728040fd89108027023408f80130276189c3b48113035a22e2089c08d023e293c0f58a64802728340d5808d029a050408f811314ca0b4437d81eb0a1a004a089c08d023e044c532414d829a06ae15b82dd10f20c020a6c11f0c1a07ec48e41278a2e2022047c0af2049023608f808f035604ec3138127126224d4432820901ee0b840a682551dea25242c0808c829b2584093c11f035604ec047812704ce0534148887d109a2712148c11f011e06ac09d812704ce053410482bd052220ac335866f0cee1a7c6d8883b04390a4687b891c829b039c1668627029a437c82c810f137633e40a9891084cf049c08f81ab011e04ec1338a65105619ac33b8db11171099e073813b0c4e0aa41339059021e0b0c41589bb0c9208244ce819905be2c0c1494127823e06ac2f7808f13a604ec44289e1024e19ac2b689e513ae0fcc2ff89d0835706ac49e808f0e4906ae04781ab135206d62fb89a28357047c14881b5011e272c1048141057a039c83f83050ada284417181aa860b174450881af060a13845914291941a06d604782bd036a421441541b583f623c2047c11f07ae1ce431384ed011e0d344ac408f8c4e1ce4047834d1375023e1f881530c4e0af42f78739105619c433786930d3e087411182910ac644cc26381b5011e28fa276c11f07ae1ce44b0873907e207bc4ce43f18e7224621ebc3d7127a26a447c8153057a047c2f584ed0c3e0fc44fc8127109619c48618693052206d426385e99d8227b2276ca0d07af047c2f5887b07ae25821f8c61f07e2139c27686ed0bd121ee08f85eb10f60f5e30f8141017229ec1eb487b83f624622f5c5eb127a23e40f7897a8bd721ec2f5487990f21ac243dc1fb03e2237a2f5c92903ea23421d9c0bb1915047e08f85eb14c2257c1d98a0b10f6277c09d884d116d21ee43d811f0bd629841d98a0b12be04ec3a688b690f7047c1d98a0b061229722f5c11f0766282c2b3ca5d09f30534526418d84fa082c7ad84af1eba1204393411f8766047c0c6813b1279063608f813b1119047e1d9811f127a0b340c689610c460a0c83a892903ee23420c6c3b3127a0c244b0411fa1ce050408f818d05da13e4311842c89f313e42f581ad909a27820c6c18d09f206b42b3884d9b6221e433c48459b6219f438e8ffb133917ae0c68a64823f13e40a0818d061217ac4e082bd13c236c483e86790cda047a2f5c30914c913e60a084f904fa17ac42290e30cd620aa422c18d03fa24722f5c14109f217ac3a6c8790e6117ae0c681ac89f305040c684f904a217ac41588450cd517ae8588a6489f3050442683098c4609420d6c1f31341047e0d6811e831b0ecc0c6893d0c220bc44ac81ed12c106363a6818d05e218440f6892d109906363a6818d0e9a227443d82f10c2210b4178861105a210047f983090c0a14642f58ba509f11d361d9874d1401227643d888d04fa1d72446c3b303fa23e243dc021028121e6336882a8f9f02ec2018f8d0f9e13fa41dc15310b51ebe1f98a528f1710043c3c0bd20bd198604c8fa687670ecc4af81fb122d0ece1d981ff0b3e19843d789588e4b17dc49a459f8d7625922aec875108621f21d9ca5d03fe2582114c3f320a107ae30681eb0765044e392860d0452044c2cf855c8c1702dc00e443d8c16) (ReplayFast.packedGroup 6 0x102a0bdc5d70bb2008a0b5c4ab0952129430a852305ee05ec7ba832507a20bf4178864f062a0c2c10c82fb021e27240b58d5701ee224a17dc21903ea0c2a10cc30b095212ac30a8f7507a20c5419282f10dfe148c25282f702f61dcc17d821911d60c2447942198c9e12a419282fd021e03dc2548325053e08646ab851903aa359a17dc4a90c2a0c9417882fd0dfe12ac42f885505f62172185c4a9095618547ba83d1062a193c19282fd053e0bdc29188dd0c9e043c252817b061625ca18ac615064a0a7c40185c108361584207430b8c9e086423380d1049e03dc439424f9aae062461d42198952129401182190ac215a40738d291a22093c67e42fb89520bdc291877305f6207432842fb89520bdc29184cb03f2235c16b831285ef185417b82fa861323bc47a8603060b39bc7b742b387de0aca17dc2fb093d0bde3c2900885eb116425742d1852a32ea166c6d9035e06c464642c381362bca007c4fb001d0af629f855e856f162410f42b587ee0faa159c62107b50ab617b8318855313342658938853b0674167874f0d2e0702149c09b1ced084e0ce82f30f02053c0ce82f30f0212dc0bb82130366070a116c2db04590a460ce82cb1cee0a6c3df427b852e449a138c517024e02f48904267974214046e6425b8aae085212bc24d0c150636164818c84ab0a9c3c940338066418a129c4230e55088e16d82228233025c08c40e1816e0382126c0930bcd041626981048477438c385422d85b221da115c4cd1495088e17482e51301086e0ff886c8333066410d422185de36b2106c80512ad07ae1b48fe883cf3e5c2458ed083b308ec11641d1902e27fa048c18b012106fe02b818f18d106b60d180af06da025404341ab81a62cba0d2c099000905e636f87cc82cb082c4218001048105767b88338829b1fbc635414783d2079423f81a482873d6c5f74139806e306a08fcf2d02e504660ce82cf2061041e211841f0b5d040e2ea8401074503fe289854e81db3d0c309858d0b66060428385710046129c2e240e581620e72070c3fb2005030e1fe880c817f03b418f40b3901e3264597407185fa29ec3f185a1020e1e6a029c5010c5100f607b863d0256074c0e886a2803f026c275829d003d00865b98cf4803306940f3401590ca20ec43e401380f201dc00e400f888e383a003c013011a004c16985d3000e003c08c8015033a243405c82f90e7e2ea436881e51832025c023848b00d61e0c05f8793079e445a00ac00f0276005400980071aa6008200ac013001e001c16985d3002a3d9401084e902ca006411583d1079e02cc01e854900a6293c06182a1038e024c0a480e1008e031c069854d0aa201c423f84b28187046415980c3033e0522061c0e1018e04e2029c23d1d92070c0e282a101fd00f60598b61033e00f402940b3812e2e0a029c19f05ea0f3c1e883870fce02cc09c403d85ea08f40e28097070e00f200ac013001e001c01084e9002a15ac2b9814c802b004c0078007004218340a38053051613a416986bd02b20054121829f054e08340e380c701261c8450081f5123100560038013004218340a38053051613a435e81591f32030c16980e51d9200540bc811f0542071c003801309d21af437a80d30205047e003801309d21af437a881f079e003c09c80d1020719444fc88f902d61e9462883771ba9014e0078119000e004c16985d304160bd45b08c6d033e040c029811f02b208d41c38dad091e09c208fc007001e0bd4009811905a6082c636810300a6174c5b0819f09d2071404b8387007a050c08f8504828f25ec35d89a0828712142458710823f001c2b9856b001e0bd4009860d09d2046416985b904b6310c7ab854a807b082c11b80e51b5a00f413841038ba60b4c5b0819f05ea082c274881f07a20f3c0818159070e04e405987e7046603b41384103838a3ac404b8ec901ff033c09c40c3939600465d68650801f001c00982d30ba60504007819d00220bb4061400f802605040078007020603fc6a988270e820f2414186f5037e043c87a8d5f190a1d9408f40ff800e003c0a081030286004c7b280ff09d220e40b241438026093452741038282003c31186270c2203fe0a1810301fd050e4ba89df03ee23c2081ca65108a2972040c4870045003e0098007001e050413e87690c4e1d7404080ff916e021643a81f710b5020600380130ed2003c13e862705a60214398866d0102178c07f823d0dea047c0818120823f28f44c881f71215040e691837d1a3503fe00981c501120482042ca61134207dc48e408184fa082c29690671d92039418f8815007b005420c400f8ba6003c33980b50549008601086ad133607d448b402192f6282c0fb88f8800f004c00380210e6604ec18489c10026001c01e802105da06740408085041222e412b8f7a810b221464d9082810329940818020807b001c01082ed002606740e682d30ba6003c19880b5054a162c3c0815d02ee00f42ae8e4d138900f6009800700420bb40ce800f016a0a94159820705a6162c02381c102a2430a010c013000e008431182ad061213a41954021800e00f401089c1002620c427482d314ca17444ce8f9913c208240424021807a001c0108081134626fc4e2813b108a21f2040c03d000e020409d89e114ba211445c4081807a008400389a113ca3e6409d8209057e)) (q (ReplayFast.packedGroup 6 0x19e4e184cd05f500160478041061a0012030c3ed06d20ad2020c2f31ec5001609f8007011e00d4020800d00c200140a580b300ce00dc28b8a40806f38140c881951b3200dc62c40678166052c03385431b9229046cc81530a62258a059c91b11a212e4485408f83be035a002c041001a026400282f30f02023c09f8007006a035403c830a811f0104006809900c204fc003803503c6023c1c580e706520cb4669814f0afa02cc1d98d22811f131c39e80b30a62246a030c2f3033a0a9402387811cce07043e18a250225010601a80410422038c00e81ad00c2011c3e94061827e001c0af8067029601840ae808e80c3052c69180610a8629020aec0d30599052e2a08420811f42d44b14067938624c425c89b680c31ff4691891b11a2134c485404180ce0bcc01a827304ea077c7888b11056100d62cb82c904fa1da409f800703b2052c39388150082077c0b18563047a0d041c387fd006a3b22020c14b0e4e05dc0ba813b03b219ec40a813f000e1da413e820b05920bcc0478a8900c21e74319906b008200140ae414b827e001c3b4813b0b2e052c13782e312c621943a389650c2e25820b1c175041609045ac81648297076409f800702761da413e820b0592165c1798f2b01b2077411f85fb0346341c78e8ae713262c24120806d03ca130c0b186330b6e052c23282e682c717ec31685a50846058a0d1c5fb05e63cac003820b0b2a166c1de8633029e150c17e80d1006a07940d1879c85fb0d941738465225108fe105827d027607640ee813f000e1da478f80610fba3c720eec4870b463c7c78e41d985921da410581d90b6209f409f800705f90766164827d0416090c282823f027e001c09d87690b2e0bcc393881502ea05dc82589b913263dc42c1833903be2a243198061827e001c105827d1e3e0b242cb862d03b208fc282824305fa26e4393858300c2391c0ee80d483b304fc003820b04fa3c7c09d82c905e6023c78e879d20d6419c0208035008600142b183630e4e0e1c3fe8f5b01aa05ec0ee81d8870f031448d436384de0ef41f182e786c60e1a171c20b04fa0b2417182e70a62031426385630482419c32042fd841620b2173c13f02760b9c73c88b685cf04fc17386170e8e39e453042e7827e001c3198723149a07f448842e3827e001c48d82e303fa297a171c13f000e04ec45d861b0e9a299a14ec011117502ee6a481151881020e041897b05ce2842041c2dd05b22682038ca2f12920b8c0384011810604ec17e80bb14f6004434481b4810704ec17e80bb14f6080c37580c1215101c635382cb18390046003813b07c2020c038829d150600421f0c0c1010702ec53d813b01060bf21b6c5d10b9e299a182c9a9216a283a17ec0bb141a080c50584d113d90a7610180c11415080e14e820302760f8214ec13b000e14a414e82fd08350be616781c50b56070214ec29d060a101431882f8860b080c29480bb08061f3c16a42fd84061ab217cc0bb05a9080e17e836d05f20a74182849f1486080c26585dd1389127e35d836c860b100c15d80b905aa131c18285de85fb0db417e82f90b3d0db609d836d05fa24f40ce904086db04ec86e8a0085fb39e414e42f9853a04ec003852914fe1e2c7e28a4105f227e4425868a85f314a452090d90e2a192c0ff836c853b04ec0038a0f0402246a101caa305f206743aa806b049a046414e8203011242a46e742d5813613fc06a8d5106ae0bf2099c2d502662062233cffb158a1c6a22ac3150969110e1a689fc887b358408a8c54883b015c88c8c631895106e5058a0f069a27e21b9c3d71451067e6f98dfd06f2329a049ca6d217e0d92043c19f0126021c1b987da822f28f408b813f13f5045e08b86bb1491045e20d88ab147a291429189d501ee28ec7b7866f0cd2288408b816b00e642da20dc13d147910660038a5e87e30b7438f43e187c224f40fc892887c307cc0ff897a87b707dc0f988d087af04f409d89ed040224021e6c1590f910f2e003896282bb0bb4164820b02ba09021e4c45b04810ece48b88d1099e1334485870712350e9620f904484570fb47ea420d841a0e94267822a874b0f3452443a3904a218c26688ac8557211c455423f8556000411f439d8a863b9210ec20904390a4e00382931176131c45c87590bba21f21c3cb2f12010db64b1893d094624d21a6c4cb0a61003e31d800e86631ecc3e885350a7a38ea195c8bb116e180c4544325a1fa297218ccd870312311218ac4af1db23d3a185ca2d216a26c2184c2971d990bf604d838b1d7e44da17dc2fb10fe04f44df42fb85f61d9c4d542fb827e26fa109c4c709ca02741094267833a42e4733405393e6283c50383f505f6099c1f6813d0816226c17e805301ee27341a183090c8e18d2029ca0f140e04f444d82fb00a62874184c3ed0b4e0fd420583430f0e1c6420b85110fbe3d3217eca0f140e099c1f6813d113603bc0298a1d0b4e2862029c0531d11099e50c8a070686283c09e889b04ce1b7473d864f01de16042ca8a1d20ca3c9c1f982e90cfa1f1c38e80d10fea17e2133ca070686283c1e883e11d3a169c77280a104ce287217dca0f07ee0bec1e98fe912fe0f4409e889b05ca281c3ec83430dba3b9473d80a10f3e03bc28085810256287433e83f31f810bee5078f75141e18ac50c42f788a61c0210cc3ef0c42) (ReplayFast.packedGroup 6 0xd3424b89e880e3022c000813d13d9000609f80f50002058c33c80710ed204ec0af889f1b62030a038c0f5000226c40d185cf162e14c4335866f0362131c34f8071032e057c14081af035234ac6f58d9c832f00044d881a30b9e2c5c33581b10a62131c337869f00e243dc4804071857e25243bc82cb02be082410e815100e2070c28a81971c7a261a0d1c0071459058e3368163162e26c20b1c0f5000214a43b48ac5024903d6000862d036100060d880f506e6227c000815f000e28b430b8a2f02030fcc3ba40f586e6227c000815f05c203dc0038a2d01ea1d4451740f585e206c40f68a228003001c5168373113e02e4000898708ce28bc07a89ad144503d605c8373113e001c5168001130e119c5178617036103b63ce901a81873e1c517408b81ea040407683d70186058c045873b0e2a192c0fc869d10e1022e04580ed018607e44c1416381da030c0fc898a8117022c0fc80ec811703b41eb80c3011621c4235898a82031bfc04540ed81da06c207ac0c30d7603d2076c0c30d7603b407ac98d03ea2422076c08b020203d4061852302be058c4c586cd12da03b44c241638116148c0af810103e2151c0d186cd125e03b44a3410181861e4207ac6bb011606c40ba86ff1465032e33686b11dad030e3b386bb018610bc04540c381161ca406181631141030e55180cb0a4a3fac649408b944603d40458a2f0fc6001c516801b039226c40d880c30caa0c7405c81010212122c0ff8949008e0a6c11c40f58bee057a045c1d91446227c1f98007145a0b7415d87ff06021bdc1f890510d5e1ac407880f50a0211cc33b866d0e1a2e840508c970116287a0ecc011144506c651581b1027e27c20d8c1b10ece228a0d8c13d1455069e17486508347252c4a68175129d061e1e883d882eb1a4400341678dae001a0b1c20110ad057e0af89c713a204f43b3888282bf04fc4e841358a7a38fa088c1e10222124424781e682233edc5ae811106ca288c130813d021d04465ae826100d639746f885e5021e40b4088811b01be2f7c09e835d0406001c05c890d0a960abc3b8813506fd02fe10582eb017d05761648866825f267c4b181ef123504a615d82c512790496003812511760044528412581720494094800713c604bc4e18f8714ce3f1c48d412f800e278c097815d000e0b841f98db10cfa1c740af858114c60a0c2e5415f8bf214042a7415d9f0e299a0a7c00714c504be0038a63095628b2092c1290172189c3168a6281f30b843538197213d02e607c80b913be297409d88b7024a19e46d884f914c10496562841881f329340948011116d02e607c82fb0172049450540b9825e22dc2b38a6107e600044cd82e501f2106441a80b8825f04bc0a78fad14b9053e097814f1b8229720a7ca0b01f2053c17d412f94c203e409d815d141503e607c812f116d03e652e820b01f236cc526412f825204bc0af861714b9057e0978041034e2972097ca61083204ec3a388b6817310642e780f905f60b0405c88b702be0bac020899b14ba2c5c17284330cd6298452686770e2e0fcc2ca812f109209d20afc41905f6072450540b985f604ec5058b170d3219b453086b107061ba405c899a81f3443450580f914c2297413f815d8d320bea07cc0f9221a282a0a7c1c914bd03e6003841901f209940a7827f03920bea0a7c2ff055903e607c82fb024b072420c40f9800e0bfc32a863b0ab1038e0088a008153038c4904041827e000201ac423153d001653485f5117d00060008371006a270409d88b902be29940028581220217d2000c0a9033a010415282cb02be000400282ed017a058c0f280f904d102a60af8001000a160405488d1122e2474163813b099a177c0c3885a815304ec01a814f0502001409880a91c1206540c88c5d19323672054c035000a053c14081310b2a057c00081250ffa0344054816721c200540fe853b02ba2592092c0071fde37ac0928d22829f057c01a8007029d057e00285a10b1e293a092d0891481019e29a8e06806f16dc2a186328003001c48d8007006a00140338001024a258c70b8dc91bd600dc3a28281088d049600282ed0596067435c84b7019e02bc2438e770f860a441098700800300040ba8263137200dc4b182cb033a09a201bc1a91fde37246f5857902be00dc0d88c7a80cf00d400389c3000a019c131812512c6054c8844125800a098c0ba82cb033a0704152820504d1019e003806712c60b2c0ce85ac80cf001c0d48067024a297a033c035000e270c0a98067101e0c6c06880d3059a14fc0f44067800e0a045314005827e0014140800700ce298a0bbc3ef000d05962c281830871058e01a82810bb6053e319825080cf0014033813f050200d42ed844709f6039c6a240e38aca239a033c30f000b001401a813b027e001c071814f10fa019c79a893080cf270c033815d192627120a7c0e3027e001c09d8005006a3cd40a7415d84762af20a7c2f3029e438445b8b17218619ac103867704ea03bc5269065151229820a7c125162e19ac33a87150d6a21944b090e3084e2592092c91b03fa258a071c0e30c5a186c09f8a65027604fc071862d0c36049445c90e32105049609f8007027600d44e1887d138a39b487181251261038e17982990621001600280350a2e038a0a5c789042a0432071c13f04a1023e4328e8912c9)))) (q (q (q (ReplayFast.packedGroup 6 0x2840418ac501f61cc445c40fb858a2992050c2c50106001c0608041133a3e2401089c1014204bc51f819912c102861628a65010622e452789c107f61eb48414021858a00840a480fb000e04ec7a982a504fa0bac10582cf017e02847af9067106615d4603817d131d04ee13e82eb04160b3c09d4149818e0104506413b8a5a1a844168c07131e302c40a40a19d9209f4175820b059e14b40ae86a11fee301c212898e804303ec0418007008226747c4836d14ca020c45c8041133a270417582bf162e19ac33b871717423fe405081db0a020e7c010830f14da055a07dc0c71419038e15d82dd01f5031e17f80c181060502056c3ff015a031c0a48f80810704ec06080110106194407140c18406030405c42f79e8242342a841f983f20cfa17ac0890efd0b0637a81c508ba1c02138c6fd04e100f6160803c81f303e4335403d841200f2179c1ef11c90b9e09d886485c7237c4ba896f134204ec88a42e1934241f44ba42df80b60902169ca6d1b760e7a168c0d500e2194c15442c59f0e0504060c6ef0c26030452742b586f6045a158c965123a054c4e242af95ca062c686404d8312013461442a98a960cc405c40758052063c03a4185830a24e20cfc89301ee272206ec0bd1601022e0cf80dd0115041602982a9127e13340828116853b0f3c1e8829c855b39ec13286dc853b3c0c1df4049859e012213ac30f04e9081e1018007042e14a410381b50a62131c26584cd1152219404d8d810109081e07b8203000e085c87a8529036a14c42668935098e132c4e9809b05a244dc0628563059e36040ad81c712ea068423389e507fa081c1f48608842f22ec07b89e2836b001c10b844701ce13ec6a281b5061e030a10bc0070172085c4e189a3156a19ac101867710fa36c44dd80390a11085e00390b513c60afc0918a510cd600e433b8a671b620a720dac305036a07244f182d70d1104d629d8134841f14ec10b416388ea14d476340ab87ea19dc0558ba08153039c05440c9819201840b18416810312ac3ab862b0de6172c3cc86fd0101050e107856902850aae77c8f908533061c3654295808200440a041f99dc60ea20c2c2b9030a045c4a986bb12ae1ca449382d90c9906160c28ed703f2218a083c5c7020e2fba148c29103ae074c6ad429199860754663425795ba09ac5498e808487095c12142698c5a0a0c216829f184a09a426d8001095609c62e685cb0102153a136c7af1ee509a6760800084c33d0c41b42579f7a2fca12ac62d0eae1bcc76084bd0102202a129c0d1216d091e42d8ffb123906c60d88ea084833ad419f423f9e16169a040c555010103961fb80e484770b3c0e3421d859e1e5205fc27d017d00de2fd8036842f00ac1d742138a7e0bda108c48505e9081e2188252840b0eec1db41f9827a080a0f6c177222d07ae36a8006807b0b7c01e41e994aa28140ff895a83cf264c7884039807200020f1c0d10e11036e06b80db04e60a5c2af41dd8c42001a0ecc85b1172185c0af41bb917229941f9877513c106c6240839083470fb41c6417f87460aaa0b1c3b5066504de8538056826733f408a8c34811b04fc003401399fe045461b400585a6001400980970232399c0ce90990efd011e09b80068027001c09e83f7027e1894099821902c6284a002c00707ee04fc126862502ee0b4c0468047027a05fc06a80010026102c37f82190362068c2f88783037608542c085a90eda0014099816391f607dc4be413382661942002c1630cd61c5c00241bb9a160d0c72d41b1883e0d1418a835c80cf06c40338dfa836314f42998dfe83470a6c16985d30bc60714168825508c6233c2b5846082ff001c1fb821901a202340bf819786ce00020bfc17f09060344046818186be00020bfc0470fd2001c068825705360234312817705a6174c3d384ad076a0e541af41639ede284a06ec37b1921011e067800702ee0b4c0238e7f0c421314046862501a600040c08ea706cd011e0698197008e131c04e808d049a05dc2e9800103620d1c00e80dd072a058a023c197011a05fc0238001068e06c20bfc0070c1e18842f181bb05a6068c0bf878300020d140d8c0d306bd068e00080d31a9505fe10a90bb02fe09b42d441978d0a001a0c0c3451e9e11fc0384163800e13bc3128621062a0d9a046c08d02c613bc19b416385a6001c0468e4109890036005800d0e6905861728f7282bf14a412882f10a5210b40af8fc50649057e178842d21fd042e3b4825081fb0fdc0f540a989f602a469340c381ce13ec2238d26802304f400880c3154503d61b28000818704f410180b904e2030c09e8203042e02e2061c13d040602e406184ab01ea01e424c877e81eb04f410180b901fa10ea061c13d149d022e0cf8ca306ee3292038c3610003022c00089ed00e227d44f581b107ce0a5414f857f12f2185431f85230302163406189f3058e048c33a87150a262be42cc89ef0b4e27a43dd81610ebe07cc7e6810b134a24dc2b182150f72091a061c08b000227b409b81b080e3022c00089ed00e204f444740718362000404583f300e2057c061877513e5030e000808b026e27b2038c1b10002022c038888f13da030c4f986210daa1ec4335867720ca03bc4f585950785030e000808b00e2223c17483f313da030c4f7862b13d6165441a83c281870004045888f13da) (ReplayFast.packedGroup 6 0x20c02988950c6e284409480211c7d017e01e8019002a001c292878b08420aa201ec03d000e017c4cf80151cf202e202fc03d002a07cc05c403d9252020c432800712c6005405c846712ca256401c8960804314cc3d0401fa16a21f200cc019090a0054060801f004201040be8c0b007a03a41288485181644f401b403d8ed216dc40a4021803e030400c8485002a02e404181931c462ec47a28f8305da002c03580211b06027c02f8283085a16dc30b83c521ea02ec01e852f035e023a04fc015000e114c21f84f680bf00642428f8300d6064c00f80c1002a03a412880378b8604ca010c019090a3e0c0058bb11c46007c060800705961d6478687d32122026c109401f8032121401081930182005400f8f51042202e41878919227e14ec09b4021802a030405c8041133a0f6c00c8485018201046058015000e007c31982f11ea2084416581c3054e008401b827480430054003801f0c661f8c527401f8032121400a8f510422030400f82cb03860674711818d04a1007e00c8485018200541088f51003e078425784570172001c1ed805f031a064c0108a41040e35ea010c083000e0e2c04480210d16085c6bd4021802a02e4010853b037d017e14480411339007e00a80b91c1a14ec70140198182036c00a809f0032007c06886b90596035c06d80d3002a02e409281c503820a8418886170b7a1ef410e805f05c6081c14841258032007c06886b901ae036c0398015017214ac09282a1085a185c09d82070ccd049600f84370032034435c82cb01a6071c0a4831105e204920a4c019003e034c16581c7086e034435c80db0c2e04963de839e81af036c00f80d30032030416590af05d60a042db80d71d4614ac0e040db8032007c06987e901a2005422a40198032005405c90ff1231017e00a808300be3a3c12281b4813f0a0414181b48033030400f8d79002a02e404183db0032027c263852f004207f4494815f0082081c047409f818200640988083000e027c1e08039084e43d4087873d1af5027e00a80b907b6020c04f81fd12ca21944948041040e036a00cc01501720f6c060801f1af2001c2e18617003204946cc809f08a61cf427b81fd097e40144944125802a40bc05c4019802a02e400f8d790032131c29d80210306374200cc01501720f6c003809f03fa060c4948dd505da114c00c409f8106001c48d885b11be24743d5809e82032fdc12287cb02d900661d2873d0ed6006201ecd7b0b86359200fc0c1002a02e40418007003e049401e8041040e04040a48a670072185c0878d5d187e062448d4149803e049401e8041002a02e410381010292426c4f280f9138a1d6473c896481f30b1c2e7820901f22c5a0a4c0150172020c45e861702be216a080c0150106001c06d810110ca0b2c25b86b90526033c13341018106001c45d80150172133417a868a81b71eac744403d803e00f41e08281020216dc13b80ef025e052439381250a62131c06d8dc8825f005405c8083000e04bc45d410ba16a25ba080c015021500f600f81250106001c08080390c2e43d40878b49085a357461f818911ca237c42d88f1007a246a0a4c5b50285040600a80b9040e04ec0418ac50cf2040443a90651341040600a813b0202050e00a80b90106216c0a188de828f00542168250824b0c0c17682f105d60c1c092813a8287119c48e413b802a02e404180071176085c097ca670492267a092c7f311be00543f980b901062b1438d8246803f007c48c4109898e12fc04e8fd2803f007c00a8083000e1fcc2da83070c66116477581b107fa042487a810f049d042600a8083031a09dc4c9908c803f0c3c181891902ca041c00a8459095e10ac76c8007028e12dc067801f15ba0e2c5208320820f267400a810183ee02e207dc30f002a0942010c0071236005405c84cb099a44e4485401f802a001c823401581823e1c00a80210c5a201c0004015804204ec2948083003e005409290f501f60a0c48882e31f12040445789bb1f8e275a080c08304da22f207dc021003e005431680fb04d20b24216829f0202129c29f8143106d0406010812f020d03ee010862d027600547b58529024a040407d82cb06220a8415e815d0aa103ee0a480158042007c316813b01060bac3bc82810ed203ec3fd80ef1326079c17b80150276001c4b182e712521ebc0b040158106001c0848d03002a0ac40a982e90f5e3dcc48d410982760bcc4b740fb85d61cbc14080fb0b2618b43b48dbb227a09bc074813281f70a5c13d882904e5007e09d8021003e0bac39782810b2a0a5c13d8273021236ea00fc0210c5a055c29f80fb070a007c141812f0b8d03ee0ab84bd004218b400380fb04d20a0c21684fd0ee2117c40040fb81f605220aec80f212e2cba07dc02102ae0d2429f862d0b8a14a409282c702ae131c07d4157804218b42a884a70942055c0a482cb0abe0a9c15084c307ca0c441d080230b8215820abc0210c5a15442538260803f007c0a4c529024a04ec080814905ce259449a8fc7126105260a481ef12dd052604181ef02a60b8443a41018106216c4788101123904ee14a8812825f1ddc01040fb8ac6178438587130cee192458b8083138a268c6d8887c8143001c298805280430b140108529024a020c0dd40218106001c01082c50182028407d88bb14ce1d341e540fb8182)) (q (ReplayFast.packedGroup 6 0x11da079c77f0f7903c639e80d68147028c07880f3023d028e0a286450c861a3432e817301ee028a004c65b1f8600220c9c2b9045106360298941097227f20c4c7d5223902ae38b8ff90a0202aa0c3c45b04e105f60218afa82f30df408b40078456001a040c081000d05ae14c800682d3095c003416584aa001a0b0c23f000d02ae05580068193032400340e581ca001a0afc2ab000d03f607e800682bb068c003415b8ec6001a0acc26b000d055e7c88006801b00340034153830e001a0a7cef3000d05361e1800680c3018400341498f1e001a0a3c2c3000d050e0b5800682830864003413f8ede001a09ec2b3000d04ee30e8006826f1bcc00341358e6e001a097c773000d04ae2d380068253105c00341258e32001a08cc607000d042e3ab800682131ca40034107851e001a080c1cf000d03ee26c800681f3148c00340e994e2001a06ec469000d036e37f800681b31d0c00340d79602001a063ca77000d031657c800681872bcc00340c195b2001a05fcf85000d02ee785800681730fd400340b587ee001a059c619000d02be1fc80068143183c003409f8c56001a04ec615000d023e2058006810f10240034085880e001a041c3ed000d01ae09a87eb1c5d019e00383f706660e2412d405f81a6065a02ec0dd000d0126638853518d1010609f8006807b04f4003403386860d72010c8910996225a00fcc39022a340200cc453075500567ba8006801f3a5c003c019018200cc01080150106001c007887d052641c4195400f8182006402082ed001e00cc0108007003e270c53389e31c9a08240b48f7a803f030400c804105da003c01980211cda271407c89e4803300cc00380190216267a00cc0190106001c45d80150172003c5338ffb0e3619b40198b171385006600c80330106007a00cc00f0066005405c90b508ce2712007c00f003200e40038a50801f00f40e48021001e00643f28039140100f600c8039006626ea00cc0330032005405c800701ce13ec2238d3b0a7a34da007c033002a001c01e8049050e003a024c033007a001c061803301f500f600c80150172020c01c90f5021e030430b808e8067030401e80330032012413e82eb1b5a0c7c7198a6d01e9012602e8033027601240358033002a02e404180070cf219f4386871d0c060cac4c88ffb1485012602e80330276005405c82070286017c83281f7134100f602e8033003203bc097814300ce2b1433c8087007a3fc40d58084807b01ac01e8021059e0054003820b0f3a012483583cc810f020c457906514a50216010808702b200540778033025e050c00c8083021e3fc459780d10f8a09e2033c05d006603bc09781430506041a02fc0150172020c042405d80ba03bc04180150172076403580330032001c02f8ff1013a0c3c03385fb013e2cbc46f891b12160b9456284cb0cf21a2c3cb812a813f03440418f2704f21354087409d8106017402f810f07fa3c9c178806b0042006400a80070c0a0ef407a80d31dde09e406c835d0b0e119417c405f80ba0bc4041803300321da413e805f0fc6264c154820b00d600841678015000e131c084809d09ea005c1e4405f8bfa17ec28d405d85e200cc00c805d019e034c02f876904fa36b418f85fb14da0b4202fc0150172081c427853d00bd017600c80150172017413e830f040e023e6bb853d109d0176010829b05e201ac00a80b9000e021c0ad8159011e005c380820b040e01746b3408f8042021c0ad82f1059e071c0d082210032005405c82071ac614e46b2408780d600841678015000e071418483c90f9101ae060806b0992000403580870042026c01987b7011e027c09d812f01de02fa04fc7af0066005405c8ac50e36294c5938994811f00641298702810f0a0c0198019002a02e404180071176076443a88bd158a3e24281871b0be6160406285630b9101ae00a808700d600cc05c813b133a07dc0a1408780d600cc6cf802101360a6c167801908020bc40438919011e203c597815b01a2103c16a81b91751023e03580210802246417880331b3e026c14d8019061e05340bc80d1044a06e416a408785e2006400a80b918460c3c033406b8042026c14d8033059e006400a80b9000e1da413e820b05d618cc63684010a3617ec17784f10661017e00c8d77061e358a02ec019002a02e42998d62807b0934010403380420b3c00a8007006606b40578086806700847e28015000e03043ac86330172010410382ed033a006401980b500ba40f461f8d77032a2462019c0211f8a005400380c10eb218cc17680410232067416782a5089640d422681bd0e91008600c801501720084263800714820cc4280803d052a1e2c0418207011e133405d4021804214c40a74021804200f4041806b02810086010803300be00f405e80d5002a020c003829502820bb40a3843f061a13dc8299049151e0f5408081b480bf017c01e829510821404069809e80670084019803d018e00540508041036900ce01e805f0032005405c83310a02027c0d6809d017a020c0a0803301a60bb41648fa707160f543828063078e197c224846517ed027e04180070efe02240a0868b008222ec10b809e8043005402f8083007a008400380190172108419885010082081c04781fd016502ee45d809f9d12299a035c2ed061e051a010c007002a108406380190172) (ReplayFast.packedGroup 6 0xd2c0bd85908007006c02f806700160d1c19a801b00be019c03480d700c602d4038800b068e01ec0428351001e0d3c0018465159a030a042c45d082501ee211833480cf01ec02f80c5003602d40388001068a003c193834300c6000c1b48019165e01841878085076a044c045816900ce047a045c4df028d021604c805f00360004194801d00c602c406a407b80be031400d80b500e200041a2800f06520c9c1b480830032018403d85570ab6085400e80850a8202c406b4085816a006c02f807100020da40418019068a0c9c03d8557001e01842ad82150cc101ee03d832f0a9501c67bb811915d5018e0318edc80bf020c74a80d3032e001c00d80c5016a120c2a28f51028203c200dc083024a04a402f80071d2a006c28580cd06bd019e20e87ed0a7a0c6202fc12501a2020c02f8129024a031407a854308ae11fc76c84b102f604ac19480c90f7a44aa02fc11b023a05c4263800701063e9c01f801d06d202da02ec125010644aa00dc12501063a5406680708007021403780030033046c0d24003810a000c0378edd14da0da4041805d0efe0264000851d064e019a007c17b064e006a001c0850106000c0ac800e80070214041800300322bac0808f768033000c04280070032236c030800708a6020c74a808514da124403780fd00ba026425883b50545000e0018753010602140378edd001f017c74a4003810a000c0074085824a072c094400f800e2a4c007406d862e1942025ca591162069c502403782ee008c2a180148047008400880051b6a11fc0608ea703da0a32010c005004635e401040238022008c25a8ed908ae352a011c47f002200146da80231d4e07b2011c0051b9200146da8011096a008401e80e71a4604cc4c987a91a3e30d41aa820f1a35008600884b5000a36d4060835b01a60b340454011802207740f580bf01ce170469540118022008400084ab004600f40bf4023802236d40aa802102620004254847f007a00dc2de85c3010e0214036804b06b203446918e9d0982008c10a816c80fb3ef464a404b8b8600f4000804b06be44fc6c18399027101b642f88590972214a025cadd227e14c442f403780fa000470685c11c8a0d6c1aa8add18de38940258dca8043004400080410956050c2808021026200dc0a98011000212ac0a1850105b60ae418086af0d621c5c3868ff9041a39ec2ef8a5a806f00040a184ab002216dc02080370a0202f426a8021057208a452b8201122900de280822300420ae4114820d062606b2010c10500a60b1c55e87a10e2619240e8401180020104255814308fe140409e821301c6027c0088527007a0d0c0d080b3011200dc029802100da19ac57b406d8e2e3fe4504402180a6008434540379032373a008c001008212a400885c30b8216ec0a98037050a087c19940378022170c0a985bb0b8211fc09e80010956038c04f84a904fe2fcc7a2811280430084029401188fe04f40718213002200dc04b8d2b1d921e3201bc19d01660002008c19d08fe04f400084ab01c6027c10980b30b7a16dc0088001095203bc0739091006e0a5c036814b066503be06780970b7a16dc0ce800109520b3c35e83dd03ca0a7c0d8811281c711fc09e8213000212ac0a1807901a611fc0e281670a56053429340b7816e053a059c0d5038a08ec1cc8ccb06bd027e1af87a9012e0b02040cd1d1a3e34847748cbc806b3e1c04080b3015e0424019810701b6023c1e981350a26052409f879f1dca199401a8695021e10a406884fd051606a421e809f1aae359c61d824f01ed027e35288b0810302cc36d4033813e00cc25580fe806700cc04f8ec10956061c09b4033813e00cc0a982ad01de158c019827f013e3b04263808102ea038c07d8053135e0b1c30040fb81c603bc2b1803304fe26f415c809f1d82131c0ba860114b5038e04f8ec101de158c019827f02161404263803d010205d407d80e3032622ca07dc053058e17843898649162e269a077c03304fe042c280809f1d8200f4040815302ea03ec15b85810b2a164c13181b3024e1be4091866b0e2e03bc504895d03e22662077c5f30d5217b2040c09f05023b0409b845b02c900ce04f80ef09563b04040845d00650206085809f1d82056c0ba80811e1d03be05a803d023206fc0ba804101de0204096805314b60ae487c88b2825b027c0408ec1098e01040ba812d01c6224c1f981bc825b02040208a09025a0206040809f09561bf40858ec10082054c1a480fb192a12242b88284825b245440981f5133103be04f810b0a023b04263804102ea070407789dd013e143a077c0e311020ba41f9822f0cee1c5c096862f01de27220e0c0531116279c37882b90cfe0fcc33b8717025a18bc07789da837f05d404f8ec102161dc44708f0f0b5e116c07d41bd80a6224c3ba89c88377089c07341b985b620fa0b3c1c51b0242320a6c1a1047500d601a813f17490526059893281df03bc2c0814c81e3001c0078149019e03c205fc0bf1b6a059a0dac36f004506c68338242835f02e40474185816a0e6a045c08b030906b646a81f503f624aa0d5ccb51022291a03ac97700222222014c057005219643418074834711f402d8ec68187030c030803f066a108c20f835282b3120c06283690b861d2c7bb815883330e5c715417381a6030a08fc913140607d44cb40f78a6a))) (q (q (ReplayFast.packedGroup 6 0x941ad8049005232ac63a8c9f00aa11f419f86c90d1e066c0c183b900563292014c0d1000200941ad8009009200a467283b919de00be1a0839e8053015419e807f0d863ca405388210682074c6ec83b91bc5009600080f501a603441ae8049004a00a46fd8049005e00041ae80f501a2034c012802900ee11bc670805500fe0cfc36186c91e521a3c0538ae5039a075c6e88dbb1bfd00be024800106ba03d406880d3004a3294014c0291962321c63a846f0222015419f8c9f0d92062c347819a805300a46b88ceb0222015403f8ddf08fa00ba014c46f009e064402b838f0051013e000807700c23adc02b804f01d501862378061198a33bc0888fbb19ba1b8402d8f1680c311bc02a807f1b120cfc36186c71e521b9c0538fbb039a0b4c6f1402999fe32fc088807f0122344a012c0f501a60344000835d0082012402c833d0d861b1c79486e7004a015c0148eb7071e34dc69a8cbf18fe3eec220846f00fe12540fb80a68053012402080f501a2034c012805700b20cf436386e70d863ca40408dfb19c2329411e846f00fe38040538fbb088207dc24a402580b20cf43608e9b004a37ec0758ca4804b016419e86c11d3600a40048fcf004900a669a80eb18fd00960a88059067a01843f886bf005200940c88cb0804b016419e86c50d9e1b0c794802519d638b403f847900c5009602c833d004a1b02031c0a50829018636386e70d823a6c03080eb033101866588fbb1965013e237833b0d01000e02480170222312c02d847d0302092c0018240805306447154027801231a200bc01700c20454039804901ea170c0138069109e0a2a013c01700c201cc07a85c303020124026811100e6092c12f82650006013c89780271b4631fc58d80671995000e08884570ff201140018336802f018408a8073009203d40c0815308ae00f4031824b00d2044412f826504b232544c980bb011e005c89787f9009d005e1ef80170051013e0278f691bc901a612580730026368c02b912f031e3da40278d7304c63562031c07301ea060422b8061022a0124028816b0026368c0218057225e02ec0c78f69011e35cc05785bb0b51014601e8001021e3c9c03187a8809f013c0284067836e2ef2030c073030204546b08faf1a3d014665c8da8809b010414540498092317c0c0811500c101266fb804d1c3600041ae80490322019a024c04d1c36012470e844100a2387c236800106ba126c3718e9b01a632bc016806780ae0e3c6984049809a386c0288e1f08da00041ae80671996015c0c8844509361b8c74d80eb0091019e6fb82371a610146026800106ba014470e8df71e5e34c2030cd6d1f5e34c2028cdf7009a386c220800100ee3cfc6ee8f130316126c37086b315ca0344674404d9bee00041ad800106ba384400485c31a620ee470e8f31011a3e3a024c0d3195d00ee00c80608057015c75b8cb2801f054c02081af053a32542dd828a8013000401d802b01a600040078e2f196a012400f80091c0601441ae8e2108de0cfc3608e9b01d6015c1c78d388093003c00080791d9234e2017c33f03a63e6a007c00100f203440078ec91a7a000403c80d1001e3b2401580d3005e3ba41ab8d3280570344024802b19e50126000803b86b201a2015c0d119e2034c000849300560d5c0ab402f9a5e34f41c98c80805733cc63b839319cd005600a802a80530604022800115ba10d43d4401581ea060422b8115003e00547018d391c4200bc5ae8da3009e1f040144015822a007c0c0803b022a007c07a818108ae2d740248d331a32013c0b1847d002a14ec76340499f5e060200acd43002a3502017ce031a7238d45ae8da3002a379c897804d1c6d00ae07a818108ae31a4630802b005e007c02c83ad1dc60cf2017c0f50302115c015802f189e2d7401dcfaf1a5500be63081a318d1005629f8014805731a429480490a7631bc00ac01502ee020c380400f82ae0026000835906ae010406980d1007a00ac0048cb5195a32dc63b853d191e32842488df10d7e29b42888bff1b7e003a004c00106b20d5c069801f0056034406c803b182238bc70a8cf31a7a00bc1bc807f00ce00242088de8801301440a281d30146103476a80090d6d019e06880e8807700041ac835701a600ac06880d9008200ec0748359018a019c1c9806f1c6a01ac0bc406f802a05dc7e483b91c71019e24483571c262f546738d2f0a7a0abc6ed8df11b4209740ef81ba807714a4019854f051a00ec32b8bd519ce34bc1188ee7055e376a01dcc051a7208cc11880571dce06aa015ce091952380c1c98df4803f35d40158d6b018a019c00f80f51ade35dc0688ee91991007e000802b1ad60d5c6bb801f000200ac6b5806f002a0d5c062803b02fa32246bd8537056901be000802b1ad60d5c61f8529003e010c01d81951912127437286ab016a0e9c047837b15f635ea015c02b0002034c644806f06b20e4c6bb406f805601a60688156805730fc0158323032e007c3c68da31aaa11ec228818f1912033c6648e911d65019e05a808f15aa115c05d8043003d00ee2498197187e065401d8d5d018a11c4067816f199235f4220849b0dc21acc0cd403b968e2d2c05a806f0922031c01d823901cd018e05c80c680bf010402f8899000200d40dc865080bf00cc000401b965e390c2da400f80da280a005c0b920ba) (ReplayFast.packedGroup 5 0x419383290106010435a80530036077400e80f50016281200ec00700020e040678355029d006e000801506aa01aa009c01b0002001c194832702c2004c01e865105b20b5c16d81ff004200747e2877c803b001c00080af018e0ca4193816106d6007403a4021807a21a200ec001000e0ca4041809b02ba3ee4076401b802600f400d865105ba0804430401b85b6020c5a88dce803300f403640138106004c095800d002f00f43b386bb1185004e00680118ece003e01e88be801b001c000800d068600f40008033006a0104025400d801a05cc07a400d80020d5402e4003800600340328124801b000c092800d007a043406f8003003203d404180cf020604a40798fa6801b060400080030652003464a8f9701be0384072801c800706040008013007a000400b800d007a03d40008c951f2e054c00185c3073a008a001c00d192a060437a83b11f2e006c001801101ea003c0c04011831e340a007c6f50042003c0088184804300dc0c2400fa1020914054400d801a021c00a400d801e008400683bb0172019407a818108ae0004246817b007a1b4c1f587a91e4e166c0da400d801a0002010c00f00020604009c0d5007e1ea2007c12501ea060422b8001091a05ec10280650075000e01e80f50006003c13285bb0099003e00180f50002004c0108543001d008601080008027000c009802380021f84010c129030a3e5c00bc9930f51004e07a80010b86003e0078993018a1ea2001c0f50006004c0108041002e0e7c05a852509fe055c01180110c69008607a8003090a302a009c0f50026000a00dc04300fa00c2006c00d0f51004e2428012802f12140af8013817a302a001cc5301ea000c0098c4908fa016c0b18ec703f2316c29483750022006a009cc49030203d4001847d00b60b7c01581d51d8e07e412581d30a5214ec1ba8013002e34940218031015a1e8a00bc0f5000200443f04013986230bc0108212800700a40c08017000630b401280cf08ae000405a84ff073e057c0088314800700a4012801718aa009c02b8da30006004a013c0170052022406a8c55004e319c024802502a2113c0018c3d00b20cf43608e9b005a1fe43bf90be800700a40128041000601442e1828a804f00a40c08017005e009c02b402f808a08d462a40278052022406a8151005e073400b8029004a00040498c4b03aa31941a08026805f00a406a801700920004017809318961fe4015402f80521dfa015c47d00b636f2014c049004a0004004807706b60344014877b039a00bc015804f0cc633ba027c66307723392015c02500020024068802f01a60d6c65583b9196500a606980d10002)) (q (ReplayFast.packedGroup 4 0x67c087801e8013003402080b5000a050402982c70016001c0208123069a19ac4ff80ab13ed000e0008343001e00243eb80d1000606243da400980120052008c00b0b7e0002002c00d0016001c0208001000a06344a0909d03e619ac4be813b14361d840f44005800e010400680050886014a007c001107a0d0c4d685a10eb61f5c7cb842303c500367b780cb00170044007803d001a3dbc33686b10016247c35d888701f2230a007c00b001d004601e805e801b002c01e804100be225a005c03d000e01040058891069a014c0238898801700f400682010016217a006c00501b600f47b7866d0d62214410d400b9ede19d438a8201007a001c3018858800f002c020800d00a618c4003400d8002003406d80470016010401e88990b7e286a006c0050016010406d893b105619ac0058041141200f406e88928017002c00680db000e139c00b400d801600040068035025e0042005c007098e002c0098f6f0cda1ac415c803d0ca214c481f822d03fe3f1443540138016003600384c71ede19b435882b9007a14c435d903f118d002e002803d0016028432886bb05b6086a005c083035e036c00c400781063e9c00980410002033c04d800b000e1c0c49d400b801a004c067800100821c0c5014007800e004c04481210cea1c541c0809501a6) (ReplayFast.packedGroup 2 0xb0ece001400080030066010450240058002000c01980350082004450d4003801a001c0208005022e002450b8003127e12e40298177014206bc5014003801a01040028009142e003c7e2800314050026002800d008200445014005801a0014004800f808200f401c80f9013a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29117 : (runProg 6 (evenMask 217) (s29117,get4 s29117 0) p29117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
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
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h42 h44 h64 h72 h76 h80 h84 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u44 (R u42 (R u12 Z2246 12) 42) 44)
  have u48 := (R u44 (R u42 (R u12 Z2255 12) 42) 44)
  have u36 := (R u44 (R u42 (R u12 Z2257 12) 42) 44)
  have u60 := (R u44 (R u42 (R u12 Z2258 12) 42) 44)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29117 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4572 u36 36) u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1219 24),(R (R Z5738 u43 43) u48 48),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6620 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3258,(R (R Z7709 u28 28) u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z206 1),Z5247,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1446,(R Z5988 u28 28),Z1446,Z1446⟩,⟨(R u113 Z2603 113),(R (R Z6916 u10 10) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3488⟩,⟨⟨Z554,(R (R (R Z5377 u36 36) u48 48) u84 84),Z554,Z554⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6170 u10 10),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2787,(R (R Z7187 u10 10) u64 64),Z2787,Z2787⟩,Z3856⟩,⟨⟨Z988,Z5541,Z988,Z988⟩,⟨Z1957,Z6416,Z1957,Z1957⟩,⟨Z2999,Z7491,Z2999,Z2999⟩,(R Z4350 u48 48)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4687 u43 43),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1330 u10 10) u28 28),(R Z5757 u36 36),(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,⟨(R u113 Z2507 113),Z6692,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3302,(R (R Z7775 u64 64) u104 104),Z3302,Z3302⟩⟩,⟨⟨Z300,(R Z5273 u36 36),Z300,Z300⟩,⟨(R u93 Z1490 93),Z6024,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2659,(R Z6970 u64 64),Z2659,Z2659⟩,Z3572⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R Z5415 u60 60) u84 84),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6214 u10 10),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2831,(R (R Z7242 u10 10) u28 28),Z2831,Z2831⟩,(R Z4190 u84 84)⟩,⟨⟨(R u93 Z1077 93),(R Z5580 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6498 u28 28),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z3044,(R Z7523 u104 104),Z3044,Z3044⟩,(R Z4404 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,(R Z5809 u48 48),Z1355,Z1355⟩,⟨(R u49 Z2524 49),(R Z6795 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z7844,Z3319,Z3319⟩⟩,⟨⟨(R u103 Z341 103),Z5308,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1507 29),Z6066,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2719 113),Z7054,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3644⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z5461 u60 60),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6278,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2868,(R (R Z7286 u10 10) u64 64),Z2868,Z2868⟩,(R Z4243 u60 60)⟩,⟨⟨(R Z1142 u88 88),(R (R Z5644 u48 48) u60 60),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2237 u108 108),(R Z6538 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3093,Z7552,Z3093,Z3093⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5207 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1394,(R Z5865 u48 48),Z1394,Z1394⟩,⟨(R u113 Z2556 113),(R Z6855 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3386⟩,⟨⟨Z455,(R Z5338 u84 84),Z455,Z455⟩,⟨(R u29 Z1565 29),Z6118,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2771,(R (R Z7120 u28 28) u104 104),Z2771,Z2771⟩,Z3793⟩,⟨⟨(R Z931 u84 84),(R (R Z5500 u48 48) u60 60),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1867 u104 104),Z6378,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2942,(R (R Z7345 u28 28) u104 104),Z2942,Z2942⟩,(R Z4300 u84 84)⟩,⟨⟨Z1192,(R (R Z5699 u48 48) u60 60),Z1192,Z1192⟩,⟨(R u109 Z2322 109),Z6584,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3183 u46 46),(R Z7608 u104 104),(R Z3183 u46 46),(R Z3183 u46 46)⟩,(R Z4534 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4604 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1255 29),(R Z5742 u43 43),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u80 Z2477 80),Z6656,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3263,(R (R Z7722 u28 28) u64 64),Z3263,Z3263⟩⟩,⟨⟨Z247,(R Z5255 u60 60),Z247,Z247⟩,⟨(R (R Z1463 u76 76) u84 84),Z5996,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u113 Z2613 113),(R Z6931 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3498⟩,⟨⟨Z558,(R (R Z5381 u36 36) u84 84),Z558,Z558⟩,⟨(R u80 Z1644 80),(R Z6182 u10 10),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u103 Z2816 103),(R (R Z7207 u10 10) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3868⟩,⟨⟨(R u24 Z995 24),(R Z5547 u36 36),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1972 u104 104),Z6428,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3029,Z7496,Z3029,Z3029⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4695 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,(R (R Z5779 u36 36) u48 48),Z1341,Z1341⟩,⟨(R u113 Z2511 113),(R Z6710 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3306,(R Z7804 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z5280 u48 48),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1494 93),Z6032,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2668,(R (R Z6991 u28 28) u64 64),Z2668,Z2668⟩,Z3591⟩,⟨⟨Z724,(R Z5426 u48 48),Z724,Z724⟩,⟨Z1751,(R Z6224 u10 10),Z1751,Z1751⟩,⟨Z2840,(R (R Z7246 u10 10) u28 28),Z2840,Z2840⟩,Z4206⟩,⟨⟨Z1095,(R Z5603 u48 48),Z1095,Z1095⟩,⟨(R (R (R (R Z2052 u8 8) u36 36) u39 39) u48 48),(R Z6510 u28 28),(R (R (R (R Z2052 u8 8) u36 36) u39 39) u48 48),(R (R (R (R Z2052 u8 8) u36 36) u39 39) u48 48)⟩,⟨Z3048,(R Z7531 u104 104),Z3048,Z3048⟩,Z4414⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4727 u60 60),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1359,Z5813,Z1359,Z1359⟩,⟨(R u49 Z2528 49),(R Z6807 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3337⟩,⟨⟨(R u103 Z345 103),(R Z5313 u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1527 93),Z6078,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2742,(R Z7067 u64 64),Z2742,Z2742⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5468 u36 36) u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,(R Z6291 u64 64),Z1799,Z1799⟩,⟨(R Z2888 u88 88),(R Z7309 u28 28),(R Z2888 u88 88),(R Z2888 u88 88)⟩,(R Z4254 u84 84)⟩,⟨⟨Z1146,(R Z5657 u43 43),Z1146,Z1146⟩,⟨Z2241,Z6550,Z2241,Z2241⟩,⟨(R Z3102 u108 108),Z7559,(R Z3102 u108 108),(R Z3102 u108 108)⟩,(R Z4494 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5219 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1401,(R Z5870 u60 60),Z1401,Z1401⟩,⟨Z2575,(R (R Z6862 u64 64) u104 104),Z2575,Z2575⟩,Z3434⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5350 u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1569 29),Z6132,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2775,(R Z7137 u104 104),Z2775,Z2775⟩,Z3800⟩,⟨⟨Z936,(R Z5507 u60 60),Z936,Z936⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6386,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2976,(R (R Z7352 u28 28) u64 64),Z2976,Z2976⟩,(R Z4308 u84 84)⟩,⟨⟨(R Z1197 u88 88),(R Z5708 u36 36),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2326 109),Z6592,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3205,(R Z7622 u64 64),Z3205,Z3205⟩,(R Z4542 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1292 93),(R Z5746 u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u49 Z2492 49),(R Z6672 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3294,(R Z7733 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R Z270 u8 8),Z5259,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1477 29),Z6008,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2617 113),Z6950,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3521⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5403 u43 43) u48 48) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1654 u88 88),(R (R Z6192 u10 10) u28 28),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2820,(R (R Z7216 u10 10) u28 28),Z2820,Z2820⟩,Z3876⟩,⟨⟨(R u24 Z1002 24),(R Z5554 u48 48),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1976 u104 104),Z6436,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3033,(R Z7512 u28 28),Z3033,Z3033⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4700 u48 48) u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1345,(R Z5784 u36 36),Z1345,Z1345⟩,⟨(R u113 Z2515 113),Z6744,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3310,(R Z7808 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5300 u43 43) u60 60),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1499 93),Z6046,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2677 u84 84),(R Z7010 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3615⟩,⟨⟨(R u80 Z755 80),(R Z5438 u48 48),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1760 u106 106),Z6244,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2846,(R (R Z7257 u10 10) u104 104),Z2846,Z2846⟩,(R Z4215 u36 36)⟩,⟨⟨(R u24 Z1111 24),(R (R Z5612 u36 36) u48 48),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2121 109),(R Z6518 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3079,Z7537,Z3079,Z3079⟩,Z4426⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4732,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1381 u28 28),(R (R Z5855 u43 43) u48 48),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u49 Z2532 49),(R Z6829 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3353⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5322 u48 48) u84 84),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1533 93),Z6086,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2751,Z7086,Z2751,Z2751⟩,Z3733⟩,⟨⟨Z883,(R Z5475 u43 43),Z883,Z883⟩,⟨(R u103 Z1810 103),(R Z6358 u28 28),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7314,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,(R Z4270 u84 84)⟩,⟨⟨(R u24 Z1151 24),(R (R Z5667 u36 36) u48 48),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2314 109),Z6560,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7580 u28 28) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4502 u60 60)⟩⟩,⟨⟨⟨Z139,(R Z5225 u36 36),Z139,Z139⟩,⟨Z1407,Z5958,Z1407,Z1407⟩,⟨(R u49 Z2579 49),(R Z6880 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3455⟩,⟨⟨(R u12 Z513 12),(R (R Z5358 u48 48) u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1583 93),(R Z6140 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2779,(R (R Z7151 u64 64) u104 104),Z2779,Z2779⟩,Z3818⟩,⟨⟨Z960,Z5523,Z960,Z960⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6396,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2987,(R Z7371 u104 104),Z2987,Z2987⟩,Z4316⟩,⟨⟨(R u24 Z1203 24),(R (R Z5714 u36 36) u60 60),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2363 109),(R Z6600 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3209,(R (R Z7689 u28 28) u104 104),Z3209,Z3209⟩,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4679 u43 43),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1307,(R Z5750 u60 60),Z1307,Z1307⟩,⟨(R u49 Z2499 49),Z6682,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3298,(R Z7762 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u72 Z286 72),(R Z5265 u60 60),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1486 93),Z6016,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2651 u36 36),Z6956,(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3547⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5409 u48 48) u60 60) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6200 u10 10),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u103 Z2827 103),(R (R Z7226 u10 10) u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3881⟩,⟨⟨(R u29 Z1044 29),(R Z5576 u43 43),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2022 103),(R Z6446 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3038,(R Z7517 u28 28),Z3038,Z3038⟩,Z4388⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4706 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1350,(R Z5788 u36 36),Z1350,Z1350⟩,⟨(R u113 Z2519 113),(R (R Z6763 u10 10) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3315,(R (R Z7816 u64 64) u104 104),Z3315,Z3315⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z5304 u48 48) u60 60),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6058 u28 28),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2682 49),Z7029,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3633⟩,⟨⟨Z776,Z5455,Z776,Z776⟩,⟨Z1765,(R Z6262 u104 104),Z1765,Z1765⟩,⟨(R u24 Z2853 24),(R (R (R Z7271 u10 10) u64 64) u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩,(R Z4235 u48 48)⟩,⟨⟨Z1128,Z5621,Z1128,Z1128⟩,⟨(R u44 (R u42 Z2150 42) 44),(R (R Z6531 u28 28) u64 64),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3085,(R Z7542 u104 104),Z3085,Z3085⟩,Z4454⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5199 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1389,(R (R Z5861 u43 43) u60 60),Z1389,Z1389⟩,⟨(R u113 Z2552 113),(R Z6834 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3375⟩,⟨⟨(R u65 Z434 65),(R (R Z5330 u36 36) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1555 29),Z6094,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2763,Z7091,Z2763,Z2763⟩,Z3765⟩,⟨⟨Z926,(R (R Z5494 u43 43) u48 48),Z926,Z926⟩,⟨Z1854,Z6366,Z1854,Z1854⟩,⟨(R u113 Z2928 113),(R Z7324 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4280 u84 84)⟩,⟨⟨Z1160,(R (R Z5695 u43 43) u60 60),Z1160,Z1160⟩,⟨(R u109 Z2318 109),(R Z6572 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7589 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4515 u36 36)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5234,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1411,Z5976,Z1411,Z1411⟩,⟨(R u49 Z2589 49),(R Z6903 u10 10),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3462⟩,⟨⟨Z524,(R (R Z5368 u48 48) u84 84),Z524,Z524⟩,⟨(R u93 Z1593 93),Z6154,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2783,(R Z7174 u10 10),Z2783,Z2783⟩,Z3830⟩,⟨⟨(R Z983 u84 84),(R Z5532 u36 36),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1937,(R Z6408 u28 28),Z1937,Z1937⟩,⟨(R Z2995 u106 106),Z7390,(R Z2995 u106 106),(R Z2995 u106 106)⟩,Z4334⟩,⟨⟨(R u24 Z1210 24),(R Z5720 u48 48),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2411 109),(R Z6612 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3237,(R (R Z7704 u28 28) u64 64),Z3237,Z3237⟩,(R Z4556 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4580 u36 36) u60 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5739 u43 43),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6624 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3259,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z221 65),(R Z5248 u36 36),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1452,Z5990,Z1452,Z1452⟩,⟨(R u113 Z2604 113),Z6918,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3489⟩,⟨⟨Z555,(R (R Z5378 u36 36) u84 84),Z555,Z555⟩,⟨(R u80 Z1638 80),(R Z6171 u10 10),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2796,(R (R Z7204 u10 10) u28 28),Z2796,Z2796⟩,Z3857⟩,⟨⟨(R u24 Z990 24),(R Z5542 u36 36),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1967,(R Z6418 u104 104),Z1967,Z1967⟩,⟨(R (R Z3023 u43 43) u60 60),Z7492,(R (R Z3023 u43 43) u60 60),(R (R Z3023 u43 43) u60 60)⟩,(R Z4352 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4690 u43 43),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1333 u10 10) u28 28),(R (R (R Z5774 u36 36) u43 43) u48 48),(R (R Z1333 u10 10) u28 28),(R (R Z1333 u10 10) u28 28)⟩,⟨(R u113 Z2508 113),Z6694,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3303,Z7789,Z3303,Z3303⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z5274 u36 36) u60 60),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1491 93),(R Z6026 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2660,(R Z6982 u28 28),Z2660,Z2660⟩,Z3574⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R Z5417 u84 84),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨Z1712,(R Z6215 u10 10),Z1712,Z1712⟩,⟨(R u103 Z2832 103),(R (R Z7243 u10 10) u28 28),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4194⟩,⟨⟨(R u93 Z1082 93),(R Z5593 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6500 u28 28),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z3045,Z7525,Z3045,Z3045⟩,Z4406⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4722 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1356,(R Z5810 u48 48),Z1356,Z1356⟩,⟨(R u49 Z2525 49),(R Z6798 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3320,Z7846,Z3320,Z3320⟩⟩,⟨⟨(R u103 Z342 103),Z5309,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6068,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2720 113),Z7055,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5463,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1796 103),Z6282,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2871,(R (R Z7289 u10 10) u64 64),Z2871,Z2871⟩,Z4246⟩,⟨⟨(R Z1143 u88 88),(R Z5645 u48 48),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2238 u108 108),(R Z6540 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3096,Z7553,Z3096,Z3096⟩,Z4478⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5213,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1395,(R (R Z5866 u48 48) u60 60),Z1395,Z1395⟩,⟨(R u113 Z2557 113),(R Z6857 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3388⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5342 u36 36) u84 84),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1566 29),Z6120,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2772,(R (R Z7127 u28 28) u64 64),Z2772,Z2772⟩,Z3794⟩,⟨⟨(R Z932 u84 84),(R Z5501 u48 48),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1868 u108 108),Z6380,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2946,(R Z7347 u28 28),Z2946,Z2946⟩,(R (R Z4302 u60 60) u84 84)⟩,⟨⟨Z1193,(R Z5700 u48 48),Z1193,Z1193⟩,⟨(R u109 Z2323 109),Z6586,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3195,(R Z7609 u104 104),Z3195,Z3195⟩,(R Z4535 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4608,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1281 93),(R Z5743 u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6658,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3291,(R Z7725 u28 28),Z3291,Z3291⟩⟩,⟨⟨(R u14 Z256 14),Z5256,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5998 u104 104),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u113 Z2614 113),Z6946,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3501⟩,⟨⟨(R Z559 u76 76),(R (R Z5385 u48 48) u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1645,(R Z6184 u10 10),Z1645,Z1645⟩,⟨Z2817,(R Z7209 u10 10),Z2817,Z2817⟩,Z3873⟩,⟨⟨(R u24 Z996 24),(R Z5549 u36 36),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1973 u104 104),Z6430,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3030,Z7497,Z3030,Z3030⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4696 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1342,(R (R (R Z5780 u36 36) u48 48) u60 60),Z1342,Z1342⟩,⟨(R u113 Z2512 113),(R Z6712 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3307,(R Z7805 u104 104),Z3307,Z3307⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5281,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1495 93),(R Z6034 u10 10),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2671,(R Z6993 u104 104),Z2671,Z2671⟩,Z3595⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5429,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1754,(R (R Z6230 u10 10) u64 64),Z1754,Z1754⟩,⟨Z2841,(R (R (R Z7247 u10 10) u28 28) u64 64),Z2841,Z2841⟩,Z4207⟩,⟨⟨(R u24 Z1096 24),Z5604,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),(R Z6512 u28 28),(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,⟨Z3049,Z7533,Z3049,Z3049⟩,Z4416⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4728 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1360,Z5816,Z1360,Z1360⟩,⟨(R u49 Z2529 49),(R Z6810 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩,⟨⟨(R u103 Z346 103),(R (R Z5317 u36 36) u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1528 93),Z6080,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2748,Z7082,Z2748,Z2748⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5469 u36 36),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,(R Z6292 u64 64),Z1800,Z1800⟩,⟨(R (R Z2889 u88 88) u104 104),Z7310,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R Z4256 u84 84)⟩,⟨⟨(R Z1147 u88 88),(R Z5658 u48 48),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2304 45),Z6552,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3103 u108 108),(R Z7560 u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩,(R Z4495 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5220,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1404,Z5871,Z1404,Z1404⟩,⟨(R u49 Z2576 49),(R Z6873 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3451⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z5352 u84 84),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1580 93),Z6134,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2776,(R Z7146 u104 104),Z2776,Z2776⟩,Z3811⟩,⟨⟨Z941,Z5508,Z941,Z941⟩,⟨(R u109 Z1905 109),Z6388,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2979,(R Z7361 u64 64),Z2979,Z2979⟩,(R Z4310 u84 84)⟩,⟨⟨(R Z1198 u88 88),(R (R Z5711 u36 36) u43 43),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2328 109),Z6594,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3206,Z7625,Z3206,Z3206⟩,(R Z4543 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4675 u43 43) u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1293 93),(R Z5747 u60 60),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2493 49),Z6674,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3295,(R (R Z7747 u64 64) u104 104),Z3295,Z3295⟩⟩,⟨⟨(R u72 Z276 72),(R Z5262 u43 43),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6010,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2628,(R Z6951 u104 104),Z2628,Z2628⟩,Z3531⟩,⟨⟨(R Z563 u76 76),(R (R Z5404 u43 43) u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6194 u10 10),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u103 Z2821 103),(R (R Z7219 u10 10) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3878⟩,⟨⟨Z1005,Z5555,Z1005,Z1005⟩,⟨(R u103 Z2015 103),Z6438,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3034,(R Z7513 u28 28),Z3034,Z3034⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4702 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1347,(R Z5785 u36 36),Z1347,Z1347⟩,⟨(R u113 Z2516 113),(R Z6751 u10 10),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3311,(R Z7810 u104 104),Z3311,Z3311⟩⟩,⟨⟨(R u72 Z331 72),(R Z5301 u43 43),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1500,Z6048,Z1500,Z1500⟩,⟨(R Z2678 u84 84),(R Z7013 u104 104),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3619⟩,⟨⟨(R u80 Z756 80),Z5441,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1761,(R Z6252 u28 28),Z1761,Z1761⟩,⟨(R u24 Z2847 24),(R (R Z7264 u10 10) u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩,(R Z4216 u36 36)⟩,⟨⟨Z1114,(R (R Z5614 u36 36) u60 60),Z1114,Z1114⟩,⟨(R u109 Z2122 109),(R Z6520 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3080,(R Z7538 u64 64),Z3080,Z3080⟩,(R Z4446 u43 43)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5193 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1382 u28 28),(R (R Z5856 u43 43) u48 48),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u113 Z2549 113),(R Z6830 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3357⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5323 u84 84),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1535 93),Z6088,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2754,(R Z7087 u104 104),Z2754,Z2754⟩,Z3741⟩,⟨⟨Z894,(R Z5476 u48 48),Z894,Z894⟩,⟨Z1815,(R Z6360 u28 28),Z1815,Z1815⟩,⟨(R u49 Z2895 49),Z7316,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4274 u36 36) u84 84)⟩,⟨⟨(R u24 Z1154 24),(R Z5675 u48 48),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2315 109),Z6564,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7582 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4506⟩⟩,⟨⟨⟨Z141,(R Z5229 u43 43),Z141,Z141⟩,⟨Z1408,Z5960,Z1408,Z1408⟩,⟨(R u49 Z2586 49),Z6887,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3456⟩,⟨⟨(R u12 Z515 12),(R Z5359 u84 84),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1590 93),Z6146,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2780,(R Z7162 u64 64),Z2780,Z2780⟩,Z3821⟩,⟨⟨Z962,(R Z5526 u43 43),Z962,Z962⟩,⟨(R u109 Z1917 109),(R Z6398 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2990,(R Z7375 u104 104),Z2990,Z2990⟩,Z4318⟩,⟨⟨(R u24 Z1205 24),(R Z5715 u36 36),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u45 Z2398 45),(R Z6606 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3233 u64 64),(R Z7692 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4682 u43 43) u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1316,(R Z5751 u60 60),Z1316,Z1316⟩,⟨(R u49 Z2503 49),Z6684,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3299,(R Z7770 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u72 Z289 72),Z5266,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1487 93),Z6018,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2652 u36 36) u60 60),Z6957,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩,Z3563⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5410 u48 48) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6202 u10 10) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2828,(R (R Z7238 u10 10) u28 28),Z2828,Z2828⟩,Z3882⟩,⟨⟨Z1065,(R Z5577 u48 48),Z1065,Z1065⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6448 u64 64),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z3041,(R Z7518 u28 28),Z3041,Z3041⟩,(R Z4399 u43 43)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4707 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1352,(R Z5803 u43 43),Z1352,Z1352⟩,⟨(R u113 Z2521 113),(R Z6768 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3316,Z7833,Z3316,Z3316⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R Z5305 u48 48),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u29 Z1504 29),(R Z6060 u28 28),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2694 49),(R Z7039 u10 10),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3635⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5458 u43 43),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R (R Z1786 u36 36) u39 39) u43 43),(R Z6264 u104 104),(R (R (R Z1786 u36 36) u39 39) u43 43),(R (R (R Z1786 u36 36) u39 39) u43 43)⟩,⟨(R u24 Z2856 24),(R Z7280 u10 10),(R u24 Z2856 24),(R u24 Z2856 24)⟩,(R Z4236 u48 48)⟩,⟨⟨Z1131,(R (R Z5638 u43 43) u48 48),Z1131,Z1131⟩,⟨Z2231,(R (R Z6532 u28 28) u64 64),Z2231,Z2231⟩,⟨Z3087,(R Z7543 u104 104),Z3087,Z3087⟩,(R Z4458 u60 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5203 u48 48) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1390,(R Z5862 u43 43),Z1390,Z1390⟩,⟨(R u113 Z2553 113),(R Z6835 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3382⟩,⟨⟨(R u65 Z440 65),(R Z5331 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1556 29),(R Z6100 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2764,(R Z7094 u64 64),Z2764,Z2764⟩,Z3767⟩,⟨⟨Z927,(R (R Z5496 u43 43) u60 60),Z927,Z927⟩,⟨Z1860,Z6368,Z1860,Z1860⟩,⟨(R u113 Z2933 113),Z7328,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4294 u48 48) u84 84)⟩,⟨⟨Z1164,(R Z5696 u43 43),Z1164,Z1164⟩,⟨(R u109 Z2319 109),Z6578,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,(R Z7596 u64 64),Z3158,Z3158⟩,(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5237 u36 36),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1412,Z5978,Z1412,Z1412⟩,⟨(R u49 Z2590 49),(R (R Z6906 u10 10) u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3463⟩,⟨⟨(R Z538 u43 43),(R (R Z5370 u60 60) u84 84),(R Z538 u43 43),(R Z538 u43 43)⟩,⟨(R u93 Z1594 93),Z6156,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2784,(R Z7175 u10 10),Z2784,Z2784⟩,Z3850⟩,⟨⟨(R Z984 u84 84),(R Z5537 u48 48),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1940,Z6410,Z1940,Z1940⟩,⟨(R Z2996 u106 106),(R Z7391 u64 64),(R Z2996 u106 106),(R Z2996 u106 106)⟩,Z4336⟩,⟨⟨(R u24 Z1212 24),Z5721,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6614 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3242,(R (R Z7706 u28 28) u104 104),Z3242,Z3242⟩,(R (R Z4565 u36 36) u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4584 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z5740 u43 43) u60 60),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u109 Z2424 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3260,(R Z7718 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z232 65),(R Z5253 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5992,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u113 Z2605 113),(R Z6921 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3491⟩,⟨⟨Z556,(R (R (R Z5379 u36 36) u60 60) u84 84),Z556,Z556⟩,⟨Z1639,(R Z6178 u10 10),Z1639,Z1639⟩,⟨(R Z2810 u39 39),(R Z7205 u10 10),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3861⟩,⟨⟨Z992,(R (R Z5545 u36 36) u43 43),Z992,Z992⟩,⟨Z1969,(R Z6420 u104 104),Z1969,Z1969⟩,⟨Z3026,(R Z7493 u104 104),Z3026,Z3026⟩,Z4354⟩⟩,⟨⟨⟨Z35,(R Z4691 u43 43),Z35,Z35⟩,⟨Z1335,(R (R Z5775 u36 36) u43 43),Z1335,Z1335⟩,⟨(R u113 Z2509 113),(R Z6698 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3304,(R Z7790 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z5275 u36 36),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1492 93),(R Z6028 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2662,(R (R Z6984 u28 28) u104 104),Z2662,Z2662⟩,Z3575⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z5421 u36 36),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1735 u36 36),(R Z6216 u10 10),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u103 Z2833 103),(R (R Z7244 u10 10) u28 28),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4198⟩,⟨⟨(R u93 Z1083 93),(R Z5598 u36 36),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2029 103),(R (R Z6502 u28 28) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3046,Z7527,Z3046,Z3046⟩,(R Z4410 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4723 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1357,(R Z5811 u60 60),Z1357,Z1357⟩,⟨(R u49 Z2526 49),Z6800,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z7847 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z343,(R Z5311 u60 60),Z343,Z343⟩,⟨(R u29 Z1509 29),(R Z6070 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2731,(R Z7060 u104 104),Z2731,Z2731⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5464 u36 36),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1797 103),Z6284,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2877,(R (R Z7291 u10 10) u64 64),Z2877,Z2877⟩,Z4250⟩,⟨⟨(R Z1144 u88 88),(R Z5646 u48 48),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2239 u108 108),Z6546,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3099 u108 108),Z7555,(R Z3099 u108 108),(R Z3099 u108 108)⟩,(R Z4490 u43 43)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5217 u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1396,(R (R Z5867 u48 48) u60 60),Z1396,Z1396⟩,⟨(R u113 Z2558 113),(R Z6859 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3425⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5347 u48 48) u84 84),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1567 29),(R Z6126 u28 28),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2773,(R Z7129 u104 104),Z2773,Z2773⟩,Z3795⟩,⟨⟨(R Z933 u84 84),(R Z5502 u48 48),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6382,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u42 Z2965 42),(R Z7348 u28 28),(R u42 Z2965 42),(R u42 Z2965 42)⟩,(R (R Z4304 u60 60) u84 84)⟩,⟨⟨(R Z1195 u88 88),(R Z5701 u48 48),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2324 109),Z6588,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3199,(R Z7610 u104 104),Z3199,Z3199⟩,(R Z4536 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4610 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1286 93),(R (R Z5744 u48 48) u60 60),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u49 Z2490 49),Z6660,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3292,(R (R Z7726 u28 28) u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u14 Z265 14),Z5257,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z6000 u104 104),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u113 Z2615 113),(R Z6948 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3505⟩,⟨⟨(R Z560 u76 76),(R Z5386 u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u80 Z1648 80),(R (R Z6190 u10 10) u28 28),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2818,(R Z7212 u10 10),Z2818,Z2818⟩,Z3874⟩,⟨⟨Z999,(R Z5550 u36 36),Z999,Z999⟩,⟨(R Z1974 u104 104),Z6432,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3031,Z7498,Z3031,Z3031⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4698 u48 48) u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1343,(R (R Z5781 u36 36) u48 48),Z1343,Z1343⟩,⟨(R u113 Z2513 113),(R Z6723 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3308,(R Z7806 u104 104),Z3308,Z3308⟩⟩,⟨⟨(R u72 Z328 72),Z5283,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1496 93),(R Z6036 u10 10),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2675,(R Z7000 u64 64),Z2675,Z2675⟩,Z3613⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5432,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1757,(R (R Z6232 u10 10) u64 64),Z1757,Z1757⟩,⟨Z2843,(R Z7252 u10 10),Z2843,Z2843⟩,Z4210⟩,⟨⟨(R u24 Z1107 24),Z5606,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R (R (R Z2055 u8 8) u36 36) u39 39) u48 48),(R Z6514 u28 28),(R (R (R (R Z2055 u8 8) u36 36) u39 39) u48 48),(R (R (R (R Z2055 u8 8) u36 36) u39 39) u48 48)⟩,⟨Z3050,Z7534,Z3050,Z3050⟩,Z4418⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4730,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1374,(R (R Z5853 u43 43) u48 48),Z1374,Z1374⟩,⟨(R u49 Z2530 49),Z6812,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3351⟩,⟨⟨(R u72 Z380 72),(R Z5318 u84 84),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1530 93),Z6082,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2749,(R Z7084 u28 28),Z2749,Z2749⟩,Z3690⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5470 u36 36) u60 60),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1808 103),Z6350,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7311,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,(R Z4258 u84 84)⟩,⟨⟨Z1148,Z5661,Z1148,Z1148⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6554,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R Z3104 u108 108),Z7562,(R Z3104 u108 108),(R Z3104 u108 108)⟩,(R Z4496 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5221,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1405,Z5954,Z1405,Z1405⟩,⟨(R u49 Z2577 49),Z6876,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3452⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5353 u36 36) u84 84),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1581 93),Z6136,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2777,(R Z7148 u104 104),Z2777,Z2777⟩,Z3813⟩,⟨⟨Z957,(R Z5511 u36 36),Z957,Z957⟩,⟨(R u109 Z1906 109),Z6392,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2983,(R Z7362 u104 104),Z2983,Z2983⟩,(R Z4312 u84 84)⟩,⟨⟨(R Z1199 u88 88),(R (R Z5712 u36 36) u48 48),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2357 109),Z6596,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3207,(R Z7626 u64 64),Z3207,Z3207⟩,(R Z4544 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4676 u43 43) u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1299 93),Z5748,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u49 Z2495 49),Z6676,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3296,(R Z7758 u64 64),Z3296,Z3296⟩⟩,⟨⟨(R u72 Z277 72),(R Z5263 u48 48),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1484 93),Z6012,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6953,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z3545⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5407 u43 43) u84 84),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6196 u10 10),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2822,(R Z7221 u10 10),Z2822,Z2822⟩,Z3879⟩,⟨⟨(R u24 Z1008 24),(R (R Z5572 u43 43) u48 48),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z2016 103),Z6440,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3035,(R (R Z7514 u28 28) u104 104),Z3035,Z3035⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4703 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1348,(R (R Z5786 u36 36) u60 60),Z1348,Z1348⟩,⟨(R u113 Z2517 113),(R (R Z6753 u10 10) u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3312,(R (R Z7811 u64 64) u104 104),Z3312,Z3312⟩⟩,⟨⟨(R u72 Z332 72),(R Z5302 u43 43),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1501 29),Z6050,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2679 u84 84),(R (R Z7015 u64 64) u104 104),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3620⟩,⟨⟨(R u80 Z757 80),(R Z5449 u48 48),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1762 u106 106),Z6254,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u24 Z2850 24),(R (R Z7266 u10 10) u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩,(R Z4230 u43 43)⟩,⟨⟨Z1120,(R Z5616 u36 36),Z1120,Z1120⟩,⟨(R u109 Z2128 109),(R Z6524 u28 28),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3082,(R Z7540 u104 104),Z3082,Z3082⟩,(R Z4450 u48 48)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5197 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1383 u28 28),(R (R Z5857 u43 43) u60 60),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2550 113),(R (R Z6831 u28 28) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3359⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z5325 u84 84),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1553,Z6090,Z1553,Z1553⟩,⟨Z2757,Z7089,Z2757,Z2757⟩,Z3756⟩,⟨⟨Z906,Z5477,Z906,Z906⟩,⟨Z1847,Z6362,Z1847,Z1847⟩,⟨(R u113 Z2921 113),(R Z7319 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4276 u36 36) u84 84)⟩,⟨⟨(R u24 Z1155 24),Z5676,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2316 109),(R Z6568 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7583 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4510⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5230 u48 48),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1409,(R Z5962 u10 10),Z1409,Z1409⟩,⟨(R u49 Z2587 49),(R Z6893 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3458⟩,⟨⟨(R u12 Z517 12),(R Z5361 u84 84),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1591 93),Z6148,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2781,Z7165,Z2781,Z2781⟩,Z3823⟩,⟨⟨Z979,(R Z5527 u48 48),Z979,Z979⟩,⟨Z1924,(R Z6400 u64 64),Z1924,Z1924⟩,⟨(R Z2993 u106 106),(R (R Z7376 u64 64) u104 104),(R Z2993 u106 106),(R Z2993 u106 106)⟩,Z4322⟩,⟨⟨(R u24 Z1206 24),(R Z5716 u36 36),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2409 109),(R Z6608 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3234 u64 64),(R (R Z7696 u28 28) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4683 u43 43) u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1328 u10 10) u28 28),Z5752,(R (R Z1328 u10 10) u28 28),(R (R Z1328 u10 10) u28 28)⟩,⟨(R u49 Z2505 49),(R Z6686 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3300,(R Z7773 u104 104),Z3300,Z3300⟩⟩,⟨⟨Z292,(R (R Z5271 u36 36) u43 43),Z292,Z292⟩,⟨(R u93 Z1488 93),Z6020,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2653 u36 36) u60 60),(R Z6958 u64 64),(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩,Z3564⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5411 u48 48) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6204 u10 10) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u103 Z2829 103),(R (R Z7239 u10 10) u28 28),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3885⟩,⟨⟨(R u93 Z1070 93),(R (R Z5578 u48 48) u60 60),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6494 u28 28),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z3042,(R (R Z7521 u28 28) u64 64),Z3042,Z3042⟩,(R Z4402 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4708 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1353,(R Z5807 u48 48),Z1353,Z1353⟩,⟨Z2522,(R Z6771 u104 104),Z2522,Z2522⟩,⟨Z3317,Z7835,Z3317,Z3317⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z5306 u48 48),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1505 29),Z6062,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2708 113),(R (R Z7042 u10 10) u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3639⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5459 u48 48),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R (R Z1787 u36 36) u39 39) u43 43),Z6272,(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R (R Z1787 u36 36) u39 39) u43 43)⟩,⟨(R u24 Z2859 24),(R (R Z7282 u10 10) u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩,Z4238⟩,⟨⟨Z1139,(R Z5642 u43 43),Z1139,Z1139⟩,⟨Z2235,Z6534,Z2235,Z2235⟩,⟨Z3089,(R Z7544 u104 104),Z3089,Z3089⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5204 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1391,(R (R Z5863 u48 48) u60 60),Z1391,Z1391⟩,⟨(R u113 Z2554 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3384⟩,⟨⟨(R u65 Z441 65),(R (R Z5334 u43 43) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1557 29),Z6114,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2769,(R Z7099 u104 104),Z2769,Z2769⟩,Z3769⟩,⟨⟨Z928,(R Z5498 u43 43),Z928,Z928⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6370 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2934 113),(R Z7331 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4296 u48 48) u84 84)⟩,⟨⟨Z1186,(R Z5697 u43 43),Z1186,Z1186⟩,⟨(R u109 Z2320 109),Z6580,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7597 u104 104),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,Z4518⟩⟩,⟨⟨⟨Z194,(R Z5242 u48 48),Z194,Z194⟩,⟨Z1440,Z5980,Z1440,Z1440⟩,⟨(R u49 Z2591 49),(R Z6907 u10 10),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3465⟩,⟨⟨Z550,(R (R Z5373 u36 36) u84 84),Z550,Z550⟩,⟨(R u93 Z1595 93),Z6160,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2785,(R (R Z7177 u10 10) u28 28),Z2785,Z2785⟩,Z3854⟩,⟨⟨(R Z985 u84 84),(R Z5539 u60 60),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1943,Z6412,Z1943,Z1943⟩,⟨(R Z2997 u106 106),(R Z7396 u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R Z4346 u43 43)⟩,⟨⟨(R u24 Z1214 24),(R Z5722 u60 60),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2420 109),(R Z6616 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3245,(R (R Z7707 u28 28) u104 104),Z3245,Z3245⟩,(R (R Z4568 u36 36) u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4602 u48 48),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1254,(R Z5741 u43 43),Z1254,Z1254⟩,⟨(R u80 Z2471 80),Z6654,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3261,(R Z7719 u28 28),Z3261,Z3261⟩⟩,⟨⟨Z244,Z5254,Z244,Z244⟩,⟨(R Z1462 u76 76),Z5994,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2612 113),(R Z6924 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3495⟩,⟨⟨Z557,(R (R Z5380 u36 36) u84 84),Z557,Z557⟩,⟨(R u80 Z1642 80),(R Z6180 u10 10),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2815,(R Z7206 u10 10),Z2815,Z2815⟩,Z3866⟩,⟨⟨Z993,(R (R Z5546 u36 36) u48 48),Z993,Z993⟩,⟨(R Z1971 u104 104),Z6426,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3028,Z7495,Z3028,Z3028⟩,(R Z4358 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4694 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1336,(R (R (R Z5776 u36 36) u43 43) u60 60),Z1336,Z1336⟩,⟨(R u113 Z2510 113),(R Z6708 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3305,(R Z7803 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5276 u36 36),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1493 93),Z6030,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2665,(R Z6987 u28 28),Z2665,Z2665⟩,Z3589⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),Z5422,(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨Z1750,(R Z6218 u10 10),Z1750,Z1750⟩,⟨Z2835,(R (R Z7245 u10 10) u28 28),Z2835,Z2835⟩,Z4202⟩,⟨⟨Z1091,(R Z5602 u43 43),Z1091,Z1091⟩,⟨(R (R (R Z2051 u36 36) u39 39) u48 48),(R (R Z6504 u28 28) u104 104),(R (R (R Z2051 u36 36) u39 39) u48 48),(R (R (R Z2051 u36 36) u39 39) u48 48)⟩,⟨Z3047,Z7529,Z3047,Z3047⟩,(R Z4411 u60 60)⟩⟩,⟨⟨⟨Z88,(R Z4726 u60 60),Z88,Z88⟩,⟨Z1358,Z5812,Z1358,Z1358⟩,⟨(R u49 Z2527 49),(R Z6805 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3327,(R Z7848 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u103 Z344 103),Z5312,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6072 u104 104),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2734,Z7064,Z2734,Z2734⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5467 u36 36) u43 43),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1798 103),(R Z6290 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2887 u104 104),Z7307,(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z4251⟩,⟨⟨(R Z1145 u88 88),(R Z5653 u36 36),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2240 u108 108),Z6548,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3100,(R Z7556 u64 64),Z3100,Z3100⟩,(R Z4491 u43 43)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5218,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1400,(R Z5868 u48 48),Z1400,Z1400⟩,⟨Z2574,(R Z6860 u104 104),Z2574,Z2574⟩,Z3433⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z5349 u60 60) u84 84),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1568 29),Z6130,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2774,(R Z7136 u64 64),Z2774,Z2774⟩,Z3799⟩,⟨⟨Z934,Z5505,Z934,Z934⟩,⟨(R (R Z1870 u104 104) u108 108),Z6384,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2973,(R Z7349 u28 28),Z2973,Z2973⟩,(R Z4306 u84 84)⟩,⟨⟨(R Z1196 u88 88),Z5707,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2325 109),Z6590,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3201,(R (R Z7611 u64 64) u104 104),Z3201,Z3201⟩,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1287 93),(R Z5745 u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 Z2491 49),Z6664,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3293,(R (R Z7731 u28 28) u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u14 Z267 14),(R Z5258 u36 36),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1473 29),Z6006,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2616 113),Z6949,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3506⟩,⟨⟨(R Z561 u76 76),(R (R Z5387 u60 60) u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u80 Z1651 80),(R (R Z6191 u10 10) u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u103 Z2819 103),(R Z7213 u10 10),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3875⟩,⟨⟨(R u24 Z1001 24),(R Z5553 u43 43),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1975,Z6434,Z1975,Z1975⟩,⟨Z3032,(R Z7500 u64 64),Z3032,Z3032⟩,Z4368⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4699 u48 48) u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1344,(R (R Z5782 u36 36) u48 48),Z1344,Z1344⟩,⟨(R u113 Z2514 113),Z6743,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3309,(R (R Z7807 u64 64) u104 104),Z3309,Z3309⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5298 u43 43) u48 48),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1497 93),Z6038,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2676 u84 84),(R Z7001 u104 104),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3614⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5433 u36 36),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1759 u106 106),Z6238,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u24 Z2844 24),(R (R Z7256 u10 10) u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩,Z4211⟩,⟨⟨(R u24 Z1108 24),Z5607,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R (R Z2056 u8 8) u36 36) u48 48),(R Z6516 u28 28),(R (R (R Z2056 u8 8) u36 36) u48 48),(R (R (R Z2056 u8 8) u36 36) u48 48)⟩,⟨Z3051,Z7536,Z3051,Z3051⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4731,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1380,(R (R (R Z5854 u43 43) u48 48) u60 60),Z1380,Z1380⟩,⟨(R u49 Z2531 49),(R Z6817 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3352⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5321 u43 43) u84 84),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1531 93),Z6084,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2750,Z7085,Z2750,Z2750⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5471 u36 36),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1809 103),Z6352,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7312 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,(R Z4266 u84 84)⟩,⟨⟨(R u24 Z1149 24),(R (R Z5666 u36 36) u43 43),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2313 109),Z6556,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7578 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5224,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1406,Z5956,Z1406,Z1406⟩,⟨(R u49 Z2578 49),(R Z6877 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3454⟩,⟨⟨Z512,(R Z5354 u84 84),Z512,Z512⟩,⟨(R u93 Z1582 93),(R Z6138 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2778,(R Z7149 u104 104),Z2778,Z2778⟩,Z3816⟩,⟨⟨Z959,(R Z5516 u48 48),Z959,Z959⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6394,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2985,(R Z7369 u64 64),Z2985,Z2985⟩,Z4314⟩,⟨⟨(R u24 Z1202 24),(R Z5713 u36 36),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2358 109),(R Z6598 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3208,(R Z7629 u64 64),Z3208,Z3208⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4678 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1304,Z5749,Z1304,Z1304⟩,⟨(R u49 Z2497 49),Z6680,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3297,Z7761,Z3297,Z3297⟩⟩,⟨⟨(R u72 Z285 72),Z5264,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1485 93),Z6014,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2650 u60 60),Z6955,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3546⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R Z5408 u48 48) u84 84),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6198 u10 10),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u103 Z2823 103),(R Z7224 u10 10),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3880⟩,⟨⟨Z1042,(R Z5573 u43 43),Z1042,Z1042⟩,⟨(R u103 Z2021 103),Z6444,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3037,(R Z7516 u28 28),Z3037,Z3037⟩,Z4386⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4704 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1349,(R (R Z5787 u36 36) u60 60),Z1349,Z1349⟩,⟨(R u113 Z2518 113),(R (R Z6756 u10 10) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3314,(R (R Z7814 u64 64) u104 104),Z3314,Z3314⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z5303 u48 48),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1502 29),Z6052,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2680 u84 84),(R Z7026 u64 64),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3632⟩,⟨⟨(R u80 Z758 80),(R Z5454 u36 36),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1763 u106 106),Z6258,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2852,(R (R Z7269 u10 10) u104 104),Z2852,Z2852⟩,(R Z4234 u48 48)⟩,⟨⟨Z1127,(R Z5620 u48 48),Z1127,Z1127⟩,⟨(R Z2133 u106 106),(R Z6528 u28 28),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3083,(R Z7541 u104 104),Z3083,Z3083⟩,(R Z4452 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5198 u36 36) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1388,(R Z5859 u43 43),Z1388,Z1388⟩,⟨(R u113 Z2551 113),(R Z6833 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3373⟩,⟨⟨Z406,(R Z5328 u84 84),Z406,Z406⟩,⟨(R u29 Z1554 29),Z6092,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2762,Z7090,Z2762,Z2762⟩,Z3763⟩,⟨⟨Z907,Z5480,Z907,Z907⟩,⟨Z1848,Z6364,Z1848,Z1848⟩,⟨(R u113 Z2927 113),(R Z7321 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4278 u84 84)⟩,⟨⟨(R u24 Z1158 24),(R (R Z5693 u43 43) u48 48),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2317 109),(R Z6570 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7587 u28 28) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4511⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5233,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1410,Z5974,Z1410,Z1410⟩,⟨(R u49 Z2588 49),(R Z6900 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3460⟩,⟨⟨(R u12 Z518 12),(R (R Z5363 u36 36) u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1592 93),Z6150,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2782,(R Z7169 u64 64),Z2782,Z2782⟩,Z3824⟩,⟨⟨Z980,(R Z5529 u60 60),Z980,Z980⟩,⟨Z1936,(R Z6406 u28 28),Z1936,Z1936⟩,⟨Z2994,(R Z7387 u64 64),Z2994,Z2994⟩,Z4326⟩,⟨⟨(R u24 Z1208 24),(R Z5719 u43 43),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6610 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3235 u64 64),(R (R Z7697 u28 28) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4554 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4686 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1329 u28 28),(R (R Z5756 u36 36) u48 48),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u113 Z2506 113),(R Z6688 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3301,(R Z7774 u104 104),Z3301,Z3301⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5272 u36 36) u48 48),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1489 93),Z6022,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2654 u36 36) u60 60),(R Z6963 u104 104),(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩,Z3566⟩,⟨⟨(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R (R Z5412 u60 60) u84 84),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6210 u10 10),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u103 Z2830 103),(R (R (R Z7240 u10 10) u28 28) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3886⟩,⟨⟨(R u93 Z1076 93),(R Z5579 u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6496 u28 28),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z3043,Z7522,Z3043,Z3043⟩,(R Z4403 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4710 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1354,(R (R Z5808 u48 48) u60 60),Z1354,Z1354⟩,⟨(R u49 Z2523 49),(R Z6778 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3318,(R Z7836 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z340,(R Z5307 u60 60),Z340,Z340⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6064,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2714 113),(R (R Z7045 u10 10) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3642⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5460,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6274,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2867,(R Z7285 u10 10),Z2867,Z2867⟩,(R Z4242 u60 60)⟩,⟨⟨Z1140,(R Z5643 u48 48),Z1140,Z1140⟩,⟨(R Z2236 u108 108),Z6536,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3091,(R (R Z7545 u64 64) u104 104),Z3091,Z3091⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5206 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1392,(R Z5864 u48 48),Z1392,Z1392⟩,⟨(R u113 Z2555 113),(R Z6848 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3385⟩,⟨⟨(R u65 Z447 65),(R (R Z5335 u48 48) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1564 29),Z6116,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2770,(R Z7106 u64 64),Z2770,Z2770⟩,Z3773⟩,⟨⟨(R Z930 u84 84),(R Z5499 u48 48),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6372 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2939 113),(R Z7343 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4298 u84 84)⟩,⟨⟨Z1187,(R Z5698 u48 48),Z1187,Z1187⟩,⟨(R u109 Z2321 109),Z6582,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7606 u104 104),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,(R Z4531 u43 43)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5243,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1443,(R Z5986 u28 28),Z1443,Z1443⟩,⟨(R u113 Z2602 113),(R (R Z6909 u10 10) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3467⟩,⟨⟨Z551,(R (R (R Z5376 u36 36) u43 43) u84 84),Z551,Z551⟩,⟨Z1606,(R Z6168 u64 64),Z1606,Z1606⟩,⟨Z2786,(R (R Z7180 u10 10) u104 104),Z2786,Z2786⟩,Z3855⟩,⟨⟨(R Z986 u84 84),Z5540,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1956,Z6414,Z1956,Z1956⟩,⟨(R Z2998 u106 106),(R Z7490 u28 28),(R Z2998 u106 106),(R Z2998 u106 106)⟩,(R Z4348 u43 43)⟩,⟨⟨(R u24 Z1216 24),Z5724,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2421 109),(R Z6618 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3255,(R (R Z7708 u28 28) u104 104),Z3255,Z3255⟩,(R (R Z4569 u36 36) u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29117 ok29117)
