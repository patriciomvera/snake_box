import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33372 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 1107993268392230980) (lf 90117)) (node (lf 990878240020267148) (lf 6420169582758764707864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2089151) (lf 1098963530759962638) (lf 2089151) (lf 2089151)) (node (lf 1990887) (lf 140747018534926) (lf 1990887) (lf 1990887))) (node (node (lf 4899151881) (lf 1144021517400522768) (lf 4899151881) (lf 4899151881)) (node (lf 7046897673) (lf 9371720694350722990108) (lf 7046897673) (lf 7046897673)) (node (lf 57730333810761) (lf 90170356072484) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927727) (lf 1153049058022850582) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 954857684640038947) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 6641611587432091074604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 138004683128942) (lf 15101206673) (lf 15101206673)) (node (lf 2056427) (lf 130855843250256) (lf 2056427) (lf 2056427))) (node (node (lf 7822230218758660702340) (lf 6641512492847125954576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 1008922871206674486) (lf 65424633159703) (lf 65424633159703)) (node (lf 778267) (lf 7305793433487435923464) (lf 778267) (lf 778267)) (node (lf 3408159) (lf 1062950678269722662) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1153056757825585222) (lf 1597587)) (node (lf 319523) (lf 6641602569237720039448) (lf 319523) (lf 319523)) (node (lf 565315) (lf 882790749182656534) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 17181081620) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 963853888912908312) (lf 9597722763) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 1008892084880850972) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035209) (lf 91269867700262) (lf 128107132035209) (lf 128107132035209)) (node (lf 1657385142991847472) (lf 101166210285606) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 114908697059469) (lf 900818886352986164) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702701) (lf 1144008871808253996) (lf 11879702701) (lf 11879702701)) (node (lf 12544308436063486623764) (lf 7674521149379438624776) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445881521099197104318) (lf 135255903092846) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118207768879239) (lf 9371648630159615164432) (lf 118207768879239) (lf 118207768879239)) (node (lf 516157) (lf 698136016694919176) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 1107960283043397640) (lf 2056395) (lf 2056395)) (node (lf 3440943) (lf 140753327407142) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 140753998102616) (lf 10000375941)) (node (lf 1026915284114751620) (lf 9371756720948718764056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 954873085387358340) (lf 12348489755) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257863) (lf 108861718052886) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 900827138327379996) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460010125) (lf 7822194193255813709854) (lf 103915460010125) (lf 103915460010125)) (node (lf 182524299477004) (lf 140754334122032) (lf 182524299477004) (lf 182524299477004)) (node (lf 16443662517) (lf 15839133744) (lf 16443662517) (lf 16443662517))) (node (node (lf 10134659219) (lf 117660831105078) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 954858784151748654) (lf 64324987412501) (lf 64324987412501)) (node (lf 65427317907479) (lf 6789140484234552836104) (lf 65427317907479) (lf 65427317907479)) (node (lf 3416479) (lf 1153018272636338212) (lf 3416479) (lf 3416479))) (node (node (lf 31337759285257) (lf 8264916043329066860560) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 85221278679048) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 1153012773467504652) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 9076689893756261417008) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 711647910458277904) (lf 4765048839) (lf 4765048839)) (node (lf 7046750245) (lf 6346391615862070296604) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453701) (lf 1933467) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 8781442895090918227990) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879765196806) (lf 107212987351070) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 61026049777679) (lf 9371756724247253647390) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071971074081079438) (lf 1098986071620747332) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16577896681) (lf 114362363281476) (lf 16577896681) (lf 16577896681))) (node (node (lf 117108257235091) (lf 1008922871206674499) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 1008905279020384308) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 6789194527430081380360) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457297) (lf 1062977066414964772) (lf 3457297) (lf 3457297))) (node (node (lf 101165338640520) (lf 954842291477331984) (lf 101165338640520) (lf 101165338640520)) (node (lf 499741) (lf 85221547114508) (lf 499741) (lf 499741)) (node (lf 141302345474257) (lf 9530179598) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391821) (lf 129754720829496) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1071986466840494148) (lf 1138821)) (node (lf 1302559) (lf 7895909108658213191704) (lf 1302559) (lf 1302559)) (node (lf 12819308721) (lf 747682760227078164) (lf 12819308721) (lf 12819308721)) (node (lf 1925315) (lf 6789077440436839301140) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370119) (lf 878288798956634136) (lf 110511187370119) (lf 110511187370119)) (node (lf 3154485291) (lf 7822203199355556839452) (lf 3154485291) (lf 3154485291)) (node (lf 99135754527527676485877828) (lf 1071946881670430756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943791) (lf 101166076067876) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175854089) (lf 963864884029186092) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 7895990184446622285868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 5534662808028219293704) (lf 14430150867) (lf 14430150867)) (node (lf 3113020) (lf 1933400) (lf 3113020) (lf 3113020))) (node (node (lf 30238650343447) (lf 7895891089861657165840) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 1144037459110920246) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 1062957273326321672) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 8560172046994641551398) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1062977069367754832) (lf 1409359877)) (node (lf 1368227) (lf 9371720692151699734552) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1098963531296833558) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 7231952420594004721684) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 1143997876692082712) (lf 13624270987) (lf 13624270987)) (node (lf 11068316684945203691532) (lf 8265042150715703230492) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249747592) (lf 1071947981182058534) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443662547) (lf 11140792358) (lf 16443662547) (lf 16443662547))) (node (node (lf 97316510998665) (lf 963869287243235380) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318457409680) (lf 8265096202707324796972) (lf 97318457409680) (lf 97318457409680)) (node (lf 134704470204565) (lf 91268592222216) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249067233) (lf 6494001601647080685604) (lf 17249067233) (lf 17249067233))) (node (node (lf 7895918115861830975622) (lf 711647909585862672) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 10402988040) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 1153056753664835592) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 8560118009296671146032) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 1153056760107286632) (lf 13221666949)) (node (lf 3691372583) (lf 1008889885857595416) (lf 3691372583) (lf 3691372583)) (node (lf 1630279) (lf 13154607172) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 15838920726) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 963856087935901724) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 6641611579735509680158) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966988999) (lf 138001058037816) (lf 14966988999) (lf 14966988999)) (node (lf 1103514964915290292) (lf 17181311024) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7748434236364146507923) (lf 139651063988278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 7822320302841473335342) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 1062939681140015112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 1062950678135504932) (lf 3547567) (lf 3547567))) (node (node (lf 10330428896601853558792) (lf 7379481334988652527632) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466523) (lf 1098963530357309448) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 140746884317196) (lf 14967038111) (lf 14967038111)) (node (lf 3260741) (lf 129754183958576) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 810737552788455440) (lf 13355786375) (lf 13355786375)) (node (lf 3825524745) (lf 7379409283991684235292) (lf 3825524745) (lf 3825524745)) (node (lf 48933703852103) (lf 16846323828) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943787) (lf 7674674279463350894614) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365063) (lf 954849988058832926) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122169870) (lf 1008893184392478750) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 140750776483867) (lf 1712209) (lf 1712209)) (node (lf 16577798329) (lf 134153572876356) (lf 16577798329) (lf 16577798329))) (node (node (lf 86321931657349) (lf 1144030866671910996) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 8265042163909842763828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 792708307113869320) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277077) (lf 1153052357497307172) (lf 3277077) (lf 3277077))) (node (node (lf 253979) (lf 7822320286348798918672) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 1107970729880502284) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 17181032462) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375445) (lf 140753327554616) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 8560226107782356140102) (lf 1138823)) (node (lf 10551960982613777399822) (lf 6420178589958019465240) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248526513) (lf 891797948303196180) (lf 17248526513) (lf 17248526513)) (node (lf 8929278100447367282850) (lf 96766955749396) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 684626317392527492) (lf 810737553325326360) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15772000427) (lf 7379508363183486566428) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 140754334023716) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718383) (lf 11006574628) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361882121) (lf 878300895061114926) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719405) (lf 7822230229749414133804) (lf 3288719405) (lf 3288719405)) (node (lf 8929188018558074372242) (lf 5534689829625983565832) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1720444884563640382) (lf 2097240) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 47832446984211) (lf 6346382602065745772560) (lf 47832446984211) (lf 47832446984211)) (node (lf 3825655861) (lf 8265105225299742343240) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 8560181037701221892104) (lf 1810587) (lf 1810587)) (node (lf 3457321) (lf 8560226090190170095654) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3211639) (lf 140753327751248) (lf 2483134469)) (node (lf 3557138469) (lf 7822203197156533583896) (lf 3557138469) (lf 3557138469)) (node (lf 1613893) (lf 11006148635) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 936830092259754004) (lf 7047274567) (lf 7047274567))) (node (node (lf 1946296333) (lf 774708756574732316) (lf 1946296333) (lf 1946296333)) (node (lf 130304007577771) (lf 9371900838335818137628) (lf 130304007577771) (lf 130304007577771)) (node (lf 614411) (lf 140754334040102) (lf 614411) (lf 614411)) (node (lf 16309182643) (lf 134151559610406) (lf 16309182643) (lf 16309182643))) (node (node (lf 792713258540826760) (lf 1008913530995081268) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7717969971) (lf 9371954890327439704108) (lf 7717969971) (lf 7717969971)) (node (lf 1098995421161226388) (lf 108860778528776) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 8560036937906308562980) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 8264852992934283558928) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417819) (lf 747682759421771784) (lf 417819) (lf 417819)) (node (lf 6510338135) (lf 90169349013516) (lf 6510338135) (lf 6510338135)) (node (lf 3408183) (lf 1153022671488221232) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 95668720124038) (lf 8265042148516679974936) (lf 95668720124038) (lf 95668720124038)) (node (lf 14430052551) (lf 16845946950) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 7231862349700968775702) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907278172292) (lf 1144000075715076124) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1433647) (lf 7895990176750040891422) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 1130534360702631992) (lf 16040730767) (lf 16040730767)) (node (lf 13798700558169410289718) (lf 12348751928) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 29139004497941) (lf 963880284506996808) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 7896161322331974303790) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 6789149491433807593480) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 882795692824231972) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 9371729694952907980816) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056347) (lf 698139315498287116) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 82472901722126) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 140753327489072) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 954842291477438480) (lf 11208417415) (lf 11208417415)) (node (lf 3288637449) (lf 9371657643955939688476) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964745) (lf 2097307) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307833233580) (lf 882787996242837526) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671497359) (lf 1008895937332641822) (lf 10671497359) (lf 10671497359)) (node (lf 105015240155303) (lf 8265042151815214858270) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510223377) (lf 130852286480472) (lf 6510223377) (lf 6510223377)) (node (lf 17248886969) (lf 13288276038) (lf 17248886969) (lf 17248886969))) (node (node (lf 117108257235077) (lf 1144031966183538774) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772796967) (lf 9371900851529957670964) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972287513) (lf 7231952413996934955016) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424537) (lf 792724799788285990) (lf 3424537) (lf 3424537))) (node (node (lf 1269907) (lf 7896161305839299887120) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 792718756098211854) (lf 4228309039) (lf 4228309039)) (node (lf 843811) (lf 6789194530728616263694) (lf 843811) (lf 843811)) (node (lf 3359063) (lf 1062958376864497732) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 129755660353606) (lf 1204363)) (node (lf 999903581552459926) (lf 7895918115857467949080) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750240579768) (lf 1107970730417373204) (lf 140750240579768) (lf 140750240579768)) (node (lf 15906709733) (lf 9932832788) (lf 15906709733) (lf 15906709733))) (node (node (lf 900803498022609030) (lf 900803493190197272) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1417261) (lf 9371756723147742019612) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 882796796832153638) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449747505) (lf 134151425392676) (lf 7449747505) (lf 7449747505))) (node (node (lf 10035389090457605750792) (lf 1008901984982138926) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 900814488306368556) (lf 3288702993) (lf 3288702993)) (node (lf 64327403610133) (lf 1153002877594271752) (lf 64327403610133) (lf 64327403610133)) (node (lf 141304358953199) (lf 15973843054) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 87421443301523) (lf 7379400270195359711248) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 9371909876321398472788) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 8560226073697495678984) (lf 1826971) (lf 1826971)) (node (lf 3457325) (lf 129753512869926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 134156257230936) (lf 9463472261)) (node (lf 125906229502117) (lf 810731499434704920) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 16845684774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 90170020102166) (lf 7986798631) (lf 7986798631))) (node (node (lf 3020136461) (lf 810737553593761820) (lf 3020136461) (lf 3020136461)) (node (lf 97318390243469) (lf 6420241643651337650206) (lf 97318390243469) (lf 97318390243469)) (node (lf 182524299526212) (lf 96767425839152) (lf 182524299526212) (lf 182524299526212)) (node (lf 7852564565) (lf 107763951239216) (lf 7852564565) (lf 7852564565))) (node (node (lf 936845489248239752) (lf 109964249595958) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1482805) (lf 7896017207143898185774) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 15838806024) (lf 48934106587159) (lf 48934106587159)) (node (lf 3285391) (lf 6789194542823244169252) (lf 3285391) (lf 3285391))) (node (node (lf 48929945346069) (lf 774698304369164304) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548459) (lf 1130504670667014152) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 15838838796) (lf 6376054815) (lf 6376054815)) (node (lf 3391803) (lf 1062957276010676272) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (node (lf 1035923583015338118) (lf 9371900836136794882072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036103) (lf 1269848) (lf 14430036103) (lf 14430036103)) (node (lf 15638241481) (lf 6789194535126662774806) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603750411) (lf 783713201077731358) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026184060967) (lf 7379508364282998194206) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966907023) (lf 107762542116932) (lf 14966907023) (lf 14966907023)) (node (lf 17114783959) (lf 134152767569976) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980732527781374738436) (lf 1144024269602144328) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 9371909855430677545006) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 8560036922513145774088) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244303) (lf 8560181053094384680996) (lf 3244303) (lf 3244303))) (node (node (lf 828746454143238280) (lf 7896017190651223769104) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 792718755963994124) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818520) (lf 91268994875406) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375433) (lf 1062957276547547192) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1122313) (lf 1008885487811190800) (lf 1122313) (lf 1122313)) (node (lf 7046733833) (lf 7379472334386467536924) (lf 7046733833) (lf 7046733833)) (node (lf 44535120437257) (lf 828752501791981604) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 936831191771381782) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 1144021518340046878) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221903) (lf 9371900839435329765406) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436416017) (lf 138004548878440) (lf 5436416017) (lf 5436416017)) (node (lf 140753999036600) (lf 17181491270) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 117110136348821) (lf 5756068777307456864272) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508503) (lf 954873077803057206) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210438467608) (lf 8560117987306438590472) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3473693) (lf 1153018272770555942) (lf 3473693) (lf 3473693))) (node (node (lf 1279055281468424212) (lf 9371909838938003128336) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8523341871) (lf 85221681332238) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1153022669206519822) (lf 1990885) (lf 1990885)) (node (lf 3277145) (lf 1062963874422718532) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155659) (lf 3473755) (lf 140750642413636) (lf 155659)) (node (lf 990895282651873428) (lf 6641530511643681980440) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819226783) (lf 698140415546802196) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1062977064938569742) (lf 1892547) (lf 1892547))) (node (node (lf 79791760533807327459983364) (lf 734172511369134104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920940896786848202760) (lf 6641611578635998052380) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 48933703852041) (lf 137999715860516) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523735087) (lf 140753327276054) (lf 8523735087) (lf 8523735087))) (node (node (lf 9346855575561) (lf 954857684640227372) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781442908838841073806) (lf 783720896786710572) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085524113) (lf 17181925612) (lf 123709085524113) (lf 123709085524113)) (node (lf 3113076) (lf 135253889826896) (lf 3113076) (lf 3113076))) (node (node (lf 7822230220957683957892) (lf 684626311821590544) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 1144030862041055286) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680011) (lf 7674728314962298044424) (lf 680011) (lf 680011)) (node (lf 3440927) (lf 9002839861568947552294) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 1044949469739286608) (lf 7158066364012550996100)) (node (lf 352291) (lf 774702702415675416) (lf 352291) (lf 352291)) (node (lf 581699) (lf 85222218203158) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 6494001592850987663380) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 963877532842246168) (lf 11476770955) (lf 11476770955)) (node (lf 11068316686594672508964) (lf 1144000075715231772) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1044949476249747652) (lf 137999850078246) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 202317119488048) (lf 107763280150566) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 97316511015049) (lf 900827139937992756) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524526737) (lf 8265042159511796252716) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308434414017740820) (lf 675614716802023432) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9408965512754617893054) (lf 17181818990) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118208171532435) (lf 6346391609265000529936) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 698139315229851656) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 140746615881736) (lf 1663131) (lf 1663131)) (node (lf 3457327) (lf 1153052357631524902) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 1071986469256413288) (lf 11074117765)) (node (lf 1026919682161262724) (lf 900803493190090776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026930679425286276) (lf 12349300792) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 114359276273686) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 954852741669879836) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 7895981169550786134046) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027415751) (lf 882806692436803640) (lf 14027415751) (lf 14027415751)) (node (lf 16443547861) (lf 130853695766576) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013707411) (lf 123151745310774) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 963865983540707374) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 7231862342004387381256) (lf 65426780905495) (lf 65426780905495)) (node (lf 3449251) (lf 7231952429390097743908) (lf 3449251) (lf 3449251))) (node (node (lf 48929945329673) (lf 9371720687753653223440) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564827) (lf 1044920334828765192) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 1062946278478315532) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 8560226095687728234544) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 878288798419763216) (lf 9597689991) (lf 9597689991)) (node (lf 3825606695) (lf 6420178592157042720796) (lf 3825606695) (lf 3825606695)) (node (lf 48933166964805) (lf 2056428) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 9076590800270807924758) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 900806791725080606) (lf 87420906365067) (lf 87420906365067)) (node (lf 91276186993368266130636814) (lf 900806791724974110) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978771065159822) (lf 1107993270875504708) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577896633) (lf 13154058308) (lf 16577896633) (lf 16577896633))) (node (node (lf 99516339626131) (lf 1008922877850550356) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 1144013269854765108) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603593) (lf 7231916385199915925512) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522833) (lf 1153049058962374692) (lf 3522833) (lf 3522833))) (node (node (lf 101165338624136) (lf 963849490866290704) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548469) (lf 1044920335097200652) (lf 1548469) (lf 1548469)) (node (lf 1153045214564942032) (lf 15838855182) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440973) (lf 1062977067757142072) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 140753327652932) (lf 1204357)) (node (lf 34636696838159) (lf 8264843990133075312664) (lf 34636696838159) (lf 34636696838159)) (node (lf 17248542905) (lf 792718756500865044) (lf 17248542905) (lf 17248542905)) (node (lf 1925283) (lf 675621313871790100) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 774702703288090648) (lf 84122371432581) (lf 84122371432581)) (node (lf 7181033515) (lf 7895990175650529263644) (lf 7181033515) (lf 7181033515)) (node (lf 99135164195684672269221896) (lf 1130534359360454692) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114718439) (lf 107763145932836) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898505) (lf 1008900885470511148) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450033) (lf 8264925065921484406828) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 78074452492296) (lf 14295916691) (lf 14295916691)) (node (lf 25502318652) (lf 15972810840) (lf 25502318652) (lf 25502318652))) (node (node (lf 47830836387863) (lf 8264825971336519286800) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 7896161336625625464904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 1153029265873731592) (lf 1810643) (lf 1810643)) (node (lf 3178789) (lf 1062957275339587622) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3539313) (lf 1153049061915164752) (lf 2483101701)) (node (lf 1400995) (lf 6641611576436974796824) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 1107970730551590934) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 7305739396888977145876) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 1144021517937393688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068316686594672459788) (lf 9371846795140289593372) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1044949476249731208) (lf 1130534359494672422) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443662515) (lf 127554489745446) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697043081) (lf 963869282075697204) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 9371900847131911159852) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 96766150443016) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105569) (lf 6789149506826970382372) (lf 2105569) (lf 2105569))) (node (node (lf 963857191877664914) (lf 7379409277394614468624) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 516139) (lf 16845438984) (lf 516139) (lf 516139)) (node (lf 14832803997) (lf 78074720927756) (lf 14832803997) (lf 14832803997)) (node (lf 3473717) (lf 1062950678940811312) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 1153056760509939822) (lf 13221798021)) (node (lf 3691307015) (lf 1143997876691976216) (lf 3691307015) (lf 3691307015)) (node (lf 12027664485213765386246) (lf 16845930564) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 130851950936086) (lf 16577781959) (lf 16577781959))) (node (node (lf 702640716170477700) (lf 963856087936163868) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488486540) (lf 783713200205316126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730823) (lf 1044936279022436408) (lf 16040730823) (lf 16040730823)) (node (lf 2023543) (lf 107764488110136) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 954873077803057219) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 7896107279136445759534) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511405016791359471638) (lf 9002749773083725561864) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 9002839860469435924516) (lf 3178761) (lf 3178761))) (node (node (lf 10330573028832560988180) (lf 7822203192758487072784) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056371) (lf 1107970729612066824) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 1062977064804352012) (lf 2089183) (lf 2089183)) (node (lf 3293509) (lf 1107982273275953200) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 89619861782544) (lf 10134610055) (lf 10134610055)) (node (lf 7046897703) (lf 7822131141761518780444) (lf 7046897703) (lf 7046897703)) (node (lf 57729796874311) (lf 16510050422) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 828744800714293270) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96216999387271) (lf 963857187447529502) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943850287122137102) (lf 1144001175226859550) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223433) (lf 1044949473161969744) (lf 6510223433) (lf 6510223433)) (node (lf 17248985321) (lf 135253084520516) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516339658901) (lf 1008923970718318659) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 9371846808334429126708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 8560081958509419560968) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277079) (lf 6789194543922755797030) (lf 3277079) (lf 3277079))) (node (node (lf 221203) (lf 7896107262643771342864) (lf 221203) (lf 221203)) (node (lf 12685058205) (lf 698139315632504846) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668560) (lf 738668410120208398) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391829) (lf 1153052358839484472) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1062963874556936262) (lf 1204359)) (node (lf 86441664369572064459407374) (lf 6641539518842936737816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17248493745) (lf 85222083985428) (lf 17248493745) (lf 17248493745)) (node (lf 7047258181) (lf 101165002326036) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 810731500307120152) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452171) (lf 7822230220953321111580) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 792724797103849499) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144045712696983726) (lf 127554355527716) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44533509398541) (lf 107214061092910) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288719377) (lf 7896017206044386557996) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 81372987424776) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 15839592552) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 47832447049751) (lf 6420169578360718196752) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 9371909869724328706120) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 1062958372837965832) (lf 1827027) (lf 1827027)) (node (lf 3375405) (lf 1062963872409452582) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 129757942186072) (lf 4630618117)) (node (lf 6778363941) (lf 7895990173451506008088) (lf 6778363941) (lf 6778363941)) (node (lf 5704851525) (lf 11007123492) (lf 5704851525) (lf 5704851525)) (node (lf 7047274535) (lf 129752304910356) (lf 7047274535) (lf 7047274535))) (node (node (lf 3020038157) (lf 878296495806578716) (lf 3020038157) (lf 3020038157)) (node (lf 95119232770189) (lf 8265105201110486532124) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 828759098861748272) (lf 1925323) (lf 1925323)) (node (lf 9224480056519836713138) (lf 135251071254566) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936828446616682632) (lf 1144013269854871604) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170899) (lf 810743594062610478) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 114358336749576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 1062940782530707492) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 9371657637358869921808) (lf 1253401) (lf 1253401)) (node (lf 11584834534455200006170) (lf 1130494775062216712) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8523620447) (lf 96766418878476) (lf 8523620447) (lf 8523620447)) (node (lf 3424567) (lf 7305793455477668479024) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (node (lf 126455515504802) (lf 9371846792941266337816) (lf 126455515504802) (lf 126455515504802)) (node (lf 13490512007) (lf 13959299099) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 8781388851895389683734) (lf 1908841) (lf 1908841))) (node (node (lf 774704907479523460) (lf 1144000075715338268) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941189349415) (lf 8264925058224903012382) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040681671) (lf 1130537659237564472) (lf 16040681671) (lf 16040681671)) (node (lf 17114783987) (lf 127555697705016) (lf 17114783987) (lf 17114783987))) (node (node (lf 46731190542357) (lf 1008916274136809539) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740197) (lf 8265096203806836424750) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 7231871349203642138632) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 8560172045895129923620) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462613) (lf 810727101388193808) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 10403020812) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332690018385) (lf 6789077437138304417806) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 9076870037741356564528) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 954870333050617872) (lf 13355901063) (lf 13355901063)) (node (lf 7046832165) (lf 6420241642551826022428) (lf 7046832165) (lf 7046832165)) (node (lf 57729259986953) (lf 2097403) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906717868) (lf 1153029266813255702) (lf 15906717868) (lf 15906717868))) (node (node (lf 11745239183) (lf 1008893184392585246) (lf 11745239183) (lf 11745239183)) (node (lf 97318524477583) (lf 9371846796239801221150) (lf 97318524477583) (lf 97318524477583)) (node (lf 663569) (lf 134150821412952) (lf 663569) (lf 663569)) (node (lf 140753999134952) (lf 127556637229126) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117110136316053) (lf 1144037459110920227) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508531) (lf 8265105214304626065460) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287234073) (lf 7305739390291907379208) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375389) (lf 8560081975002093977638) (lf 3375389) (lf 3375389))) (node (node (lf 1269899) (lf 8265096187314162008080) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 828747553117241358) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 8560081961807954444302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408215) (lf 1153030369411907652) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335435) (lf 3195235) (lf 140750776631366) (lf 1335435)) (node (lf 999903581552459918) (lf 8264852997332330070040) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750240579760) (lf 10403102742) (lf 140750240579760) (lf 140750240579760)) (node (lf 16443580645) (lf 15838904340) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803498022609028) (lf 954852741401444376) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055131661) (lf 900805692213346332) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035269) (lf 1130511269750145062) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047094321) (lf 135250937036836) (lf 7047094321) (lf 7047094321))) (node (node (lf 10035389090457605734408) (lf 1008901980485607470) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 401453) (lf 954857684640120876) (lf 401453) (lf 401453)) (node (lf 64327135043605) (lf 82472499068936) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445881521099734106334) (lf 16376496244) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118207768879251) (lf 7822122127965194256400) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515701) (lf 9371954912317672259668) (lf 1515701) (lf 1515701)) (node (lf 1728715) (lf 1153035862943596552) (lf 1728715) (lf 1728715)) (node (lf 3506477) (lf 140748629147686) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 17181802584) (lf 10000343173)) (node (lf 125905692565637) (lf 7379508360984463310872) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 11811553307) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 91269531746326) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 878300893853155356) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304007577765) (lf 6641602572536254922782) (lf 130304007577765) (lf 130304007577765)) (node (lf 1495239061718728716) (lf 1044931880975925296) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 7852433461) (lf 114361021104176) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 116553870237750) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 8264952088618760306734) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 135249057988616) (lf 65426915254343) (lf 65426915254343)) (node (lf 3293443) (lf 792723700276658212) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301641) (lf 7379472327789397770256) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548443) (lf 882790748243132424) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 135249326424076) (lf 8523603999) (lf 8523603999)) (node (lf 3440955) (lf 891809489148756016) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617368583) (lf 684626312694005776) (lf 2617368583) (lf 2617368583)) (node (lf 3288653861) (lf 8265105198911463276568) (lf 3288653861) (lf 3288653861)) (node (lf 127008023044231) (lf 2056280) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108541542600) (lf 7305703369191469744150) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 25840603750407) (lf 878297595452440606) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060943) (lf 7822230222052832739358) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040648847) (lf 1044942876092203076) (lf 16040648847) (lf 16040648847)) (node (lf 16577781975) (lf 135252279214136) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840614172431630340) (lf 963886874261880867) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 9371954891426951331886) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 1062940780651659272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293455) (lf 1044925280483475492) (lf 3293455) (lf 3293455))) (node (node (lf 84122707067016) (lf 8264952072126085890064) (lf 84122707067016) (lf 84122707067016)) (node (lf 499765) (lf 828747552983023628) (lf 499765) (lf 499765)) (node (lf 193520556818512) (lf 96766553096206) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408201) (lf 891813887195267128) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1677860873) (lf 1008913528579162128) (lf 1677860873) (lf 1677860873)) (node (lf 3825606665) (lf 7822194192156302082076) (lf 3825606665) (lf 3825606665)) (node (lf 57730333745221) (lf 882795697320525860) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523735147) (lf 1153035863883120662) (lf 8523735147) (lf 8523735147))) (node (node (lf 11745222791) (lf 783720896249823267) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 8265105202209998159902) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223377) (lf 1071984265065775208) (lf 6510223377) (lf 6510223377)) (node (lf 140753864818872) (lf 13959364688) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 6641530511650192507012) (lf 5829855753602429288464) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 30239992635415) (lf 963880277192015926) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210304249880) (lf 1062950676256456712) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3490077) (lf 7231952430489609371686) (lf 3490077) (lf 3490077))) (node (node (lf 1279055281468424204) (lf 9371954874934276915216) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8523341855) (lf 1044920335231418382) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 882783598196326414) (lf 1876163) (lf 1876163)) (node (lf 3293529) (lf 1153035866970128452) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 1062977068562448452) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 702645108377616408) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 10403086356) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 1153049057485979662) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432583) (lf 702645109250031640) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920940896786848186376) (lf 783712100693688348) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57729796874249) (lf 1044925283906158628) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718443) (lf 91270471270436) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854093) (lf 963864884028997667) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715651726) (lf 7379481350381815316524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123159329702032) (lf 1108016360619688046) (lf 123159329702032) (lf 123159329702032)) (node (lf 25502318652) (lf 17181573200) (lf 25502318652) (lf 25502318652))) (node (node (lf 7822230220957885309060) (lf 7379382255796850196496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855654) (lf 1008923970718318646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679963) (lf 882780299661443080) (lf 679963) (lf 679963)) (node (lf 3473695) (lf 1153022670817132582) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3408241) (lf 129756331442256) (lf 1089541)) (node (lf 417827) (lf 7895981166252251250712) (lf 417827) (lf 417827)) (node (lf 614467) (lf 1044920335768289302) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 6789194534027151147028) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 1008889885857701912) (lf 13624254603) (lf 13624254603)) (node (lf 11068262641749675245580) (lf 7822320292945868685340) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 936859236700815496) (lf 1044926383417786406) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986913395) (lf 108862791794726) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697059465) (lf 954862087988478004) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879702673) (lf 9371846803936382615596) (lf 11879702673) (lf 11879702673)) (node (lf 134704470319301) (lf 1153003977105915912) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249067233) (lf 135256305746036) (lf 17249067233) (lf 17249067233))) (node (node (lf 118208171532423) (lf 6420178585559972954128) (lf 118208171532423) (lf 118208171532423)) (node (lf 499755) (lf 698140414741495816) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 1062977064535916552) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375413) (lf 7231952435987167510576) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 1099008067020685416) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 954846689523843096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 16845832248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 10067050518) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 954848888547205148) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 8264916051025648255006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730827) (lf 1130511270958104632) (lf 16040730827) (lf 16040730827)) (node (lf 16443547829) (lf 134152230699056) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161191059) (lf 123158389325878) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 1008901980485500974) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 738665111585325064) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 828752497295687716) (lf 3482023) (lf 3482023))) (node (node (lf 48932092846101) (lf 6641611572038928285712) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056383) (lf 138004548091912) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 1062963870664622092) (lf 1827031) (lf 1827031)) (node (lf 3178821) (lf 1062963873080541232) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 774708755769425936) (lf 10134560903) (lf 10134560903)) (node (lf 3288653833) (lf 6641539521041959993372) (lf 3288653833) (lf 3288653833)) (node (lf 57729259987013) (lf 15973179502) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 1153018271696814102) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387275) (lf 900827138461597726) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169894) (lf 954849988058726430) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065127054) (lf 1044943975603830854) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17249001705) (lf 127556503011396) (lf 17249001705) (lf 17249001705))) (node (node (lf 117108525670547) (lf 1144030864524427348) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 7822320306140008218676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603545) (lf 7305703361494888349704) (lf 48934106603545) (lf 48934106603545)) (node (lf 3391763) (lf 1099008062457282596) (lf 3391763) (lf 3391763))) (node (node (lf 1269787) (lf 1008885487811084304) (lf 1269787) (lf 1269787)) (node (lf 1548461) (lf 1071941932861472780) (lf 1548461) (lf 1548461)) (node (lf 123709958095056) (lf 130851414065166) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457357) (lf 1153049060304551992) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1153056757691367492) (lf 1335429)) (node (lf 10551816850382935736334) (lf 9371648634557661675544) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17248542897) (lf 828747553519894548) (lf 17248542897) (lf 17248542897)) (node (lf 1990851) (lf 1153003977911222292) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 783709901133471768) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745468587) (lf 8264925057125391384604) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527527676485877768) (lf 1130537657895387172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140203773452463) (lf 108862657576996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44533509398543) (lf 1008900880973979692) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288719405) (lf 9371729710346070769708) (lf 3288719405) (lf 3288719405)) (node (lf 16309215443) (lf 6493893499862860808200) (lf 16309215443) (lf 16309215443)) (node (lf 2089087) (lf 16375513176) (lf 2089087) (lf 2089087))) (node (node (lf 47832447000599) (lf 9371630615761105649680) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 8265096218100487585864) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810635) (lf 7674737322161552801800) (lf 1810635) (lf 1810635)) (node (lf 3309863) (lf 891803991590617126) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 1071986467645800528) (lf 4630585349)) (node (lf 1466531) (lf 783709901670432792) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 140747891458070) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 828743701202665492) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 711654507528044572) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 7896161312436369653788) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 1130537658029604902) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 15839051814) (lf 16577880275) (lf 16577880275))) (node (node (lf 114910844559501) (lf 963877534721294388) (lf 114910844559501) (lf 114910844559501)) (node (lf 3691421747) (lf 8265105209906579554348) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 101164197019656) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162371) (lf 7231871364596804927524) (lf 3162371) (lf 3162371))) (node (node (lf 963853893275631750) (lf 7822131135164449013776) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516123) (lf 738675560167014408) (lf 516123) (lf 516123)) (node (lf 123160135106716) (lf 81373255860236) (lf 123160135106716) (lf 123160135106716)) (node (lf 3506485) (lf 9002839867066505691184) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6912663591) (lf 7822320290746845429784) (lf 6912663591) (lf 6912663591)) (node (lf 12027736542807803314182) (lf 13288128539) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 135249997512726) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 1008892084880957468) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 7379481342685233922078) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027382927) (lf 138004548485176) (lf 14027382927) (lf 14027382927)) (node (lf 69826975031351) (lf 108863999754296) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15944596496403) (lf 954873085252239432) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593337364) (lf 8265042160611307880494) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038389123694614) (lf 1153011673687425032) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 1153022670682914852) (lf 3211529) (lf 3211529))) (node (node (lf 10330573028832560988168) (lf 7895990169053459496976) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1400987) (lf 140747891343368) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 140753327194124) (lf 1826975) (lf 1826975)) (node (lf 3342661) (lf 1062977067220271152) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 79169333936144) (lf 11208351879) (lf 11208351879)) (node (lf 7046750217) (lf 7895918118056491204636) (lf 7046750217) (lf 7046750217)) (node (lf 44535120453641) (lf 16846340214) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906717924) (lf 1062950677195980822) (lf 15906717924) (lf 15906717924))) (node (node (lf 9731956871) (lf 963857187447791646) (lf 9731956871) (lf 9731956871)) (node (lf 97318524510375) (lf 7822320294045380313118) (lf 97318524510375) (lf 97318524510375)) (node (lf 663625) (lf 1071971070926241872) (lf 663625) (lf 663625)) (node (lf 17248985273) (lf 17181474884) (lf 17248985273) (lf 17248985273))) (node (node (lf 117108525703317) (lf 1008923977362178134) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 7896161325630509187124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 1062946278209880072) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375385) (lf 7231916401692590342182) (lf 3375385) (lf 3375385))) (node (node (lf 1286299) (lf 8265042144118633463824) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 10403037198) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652176) (lf 7674593210272011567118) (lf 140752589652176) (lf 140752589652176)) (node (lf 3424597) (lf 7674737355146901635140) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1153035867104346182) (lf 1335431)) (node (lf 855771350710796430) (lf 7379409281792660979736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 104466222612656) (lf 1044920335634071572) (lf 104466222612656) (lf 104466222612656)) (node (lf 7852564549) (lf 107762072190996) (lf 7852564549) (lf 7852564549))) (node (node (lf 900799099506311300) (lf 83567380447256) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772016811) (lf 7896017197248293535772) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 792724804284579878) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944145) (lf 15839035428) (lf 7449944145) (lf 7449944145))) (node (node (lf 44533509398537) (lf 900827139535339566) (lf 44533509398537) (lf 44533509398537)) (node (lf 401455) (lf 8264952087519248678956) (lf 401455) (lf 401455)) (node (lf 64327403610181) (lf 6124985639985762959368) (lf 64327403610181) (lf 64327403610181)) (node (lf 1720444884026638398) (lf 135255500439656) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517546404981246148614) (lf 6641530507245635469328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 9371954905720602493000) (lf 3825655833) (lf 3825655833)) (node (lf 1827019) (lf 1153030365385375752) (lf 1827019) (lf 1827019)) (node (lf 3391789) (lf 1153035864956862502) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3277175) (lf 140753058463832) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 8264925054926368129048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6778691653) (lf 16845668388) (lf 6778691653) (lf 6778691653)) (node (lf 7449927751) (lf 140747421188116) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888517) (lf 783712101566103580) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125901) (lf 9371909845535072895004) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663115) (lf 882802294390292528) (lf 1663115) (lf 1663115)) (node (lf 2007157) (lf 17181229094) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248256140) (lf 1144021519816441908) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16308936883) (lf 7379508373079091216430) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653250196) (lf 9127526408) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227907) (lf 9002758795676143108132) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 6420241635954756255760) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 792718755695558664) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 114358605185036) (lf 6510338079) (lf 6510338079)) (node (lf 3473719) (lf 882802289893998640) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583015338118) (lf 7896161310237346398232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 13959913552) (lf 118210990497927) (lf 118210990497927)) (node (lf 860233) (lf 6494001593950499291158) (lf 860233) (lf 860233))) (node (node (lf 1171471) (lf 1144021518205829148) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 9371729702649489375262) (lf 26941189349391) (lf 26941189349391)) (node (lf 13624729743) (lf 891820488761327684) (lf 13624729743) (lf 13624729743)) (node (lf 16577880279) (lf 15839199288) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801155093) (lf 1008916280780783688) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 9371900848231422787630) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 7674593206973476683784) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162383) (lf 1062957275205369892) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462601) (lf 7379508356586416799760) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 738675560435449868) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 8559964868217642598414) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260743) (lf 1153052358302613552) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13356032135) (lf 963849490866397200) (lf 13356032135) (lf 13356032135)) (node (lf 3825508361) (lf 6641602571436743295004) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852101) (lf 747687708499165220) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307833233580) (lf 891795195497594902) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671480971) (lf 1008913529518686238) (lf 10671480971) (lf 10671480971)) (node (lf 131403519221927) (lf 7896161313535881281566) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223433) (lf 135247849783323) (lf 6510223433) (lf 6510223433)) (node (lf 140753999134904) (lf 15839313990) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 99516339626117) (lf 1144037459110920259) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 9371909858729212428340) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438565960) (lf 7674674271766769500168) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3391773) (lf 1062946280223146022) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 9371900831738748370960) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 882790748645785614) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 7674674275065304383502) (lf 1892581) (lf 1892581)) (node (lf 3424599) (lf 936856480538820676) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 1062977068696666182) (lf 1597579)) (node (lf 8191210140077751713934) (lf 9371657641756916432920) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750240546992) (lf 738675561106538518) (lf 140750240546992) (lf 140750240546992)) (node (lf 15638241477) (lf 134150351650836) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 954846689523949592) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 954848888547098652) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 891803996086911014) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317522337840) (lf 17181212708) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 79724190736521) (lf 1008913530592428078) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288702993) (lf 963864884029079596) (lf 3288702993) (lf 3288702993)) (node (lf 12544308436063486623812) (lf 6789077433839769534472) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445881521099734106302) (lf 16510713974) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 87421443301511) (lf 7895909104260166680592) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416622745) (lf 9371954913417183887446) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 1044909887320686600) (lf 2056403) (lf 2056403)) (node (lf 3359023) (lf 1062977066549182502) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 140753461166168) (lf 11074084997)) (node (lf 810742502000967812) (lf 7896017195049270280216) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907571875973) (lf 11812429872) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 96767089967126) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 85766403702812) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511117) (lf 774706000950558750) (lf 103915728511117) (lf 103915728511117)) (node (lf 182524299526156) (lf 138004548419632) (lf 182524299526156) (lf 182524299526156)) (node (lf 13724904574675183108148) (lf 11811881008) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1543675923) (lf 117658683621430) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 9371756733043346669614) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106488855) (lf 17180983304) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 8560081973902582349860) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 7822194185559232315408) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056381) (lf 891797947497889800) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 17181016076) (lf 15101321431) (lf 15101321431)) (node (lf 3473723) (lf 8560181059691454447664) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764852231) (lf 702640711203520528) (lf 4764852231) (lf 4764852231)) (node (lf 3825524773) (lf 9371909843336049639448) (lf 3825524773) (lf 3825524773)) (node (lf 8486466154191170060422) (lf 15570526312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 792716003695263766) (lf 1925227) (lf 1925227))) (node (node (lf 9961376916589078724614) (lf 810734798842003486) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 25841409253391) (lf 7896017198347805163550) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978771065159878) (lf 138004548583492) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1144050111280365782) (lf 17181376568) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 86321931657363) (lf 963886874261880899) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025317) (lf 900818886352879668) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553853078) (lf 9002758780282980319240) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3375377) (lf 129753378652196) (lf 3375377) (lf 3375377))) (node (node (lf 101165338640532) (lf 9371756716550672252944) (lf 101165338640532) (lf 101165338640532)) (node (lf 4094009373) (lf 882790748511567884) (lf 4094009373) (lf 4094009373)) (node (lf 193520556769360) (lf 101164599672846) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457353) (lf 936849883469054008) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40133852274697) (lf 1144003925214478352) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046897713) (lf 7895981168451274506268) (lf 7046897713) (lf 7046897713)) (node (lf 48933166948361) (lf 1130511269615927332) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960495) (lf 140747555405846) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745353871) (lf 810742495423397932) (lf 11745353871) (lf 11745353871)) (node (lf 131403384938639) (lf 9371909846634584522782) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 1108013062084804712) (lf 15101206729) (lf 15101206729)) (node (lf 2089211) (lf 127557308317776) (lf 2089211) (lf 2089211))) (node (node (lf 7822122132367603810436) (lf 6346364587667236257808) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633258023) (lf 1008916274136809526) (lf 65424633258023) (lf 65424633258023)) (node (lf 778323) (lf 9002839845076273135624) (lf 778323) (lf 778323)) (node (lf 3522845) (lf 828753596807315494) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 5829873772398985314328) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 1071941932995690510) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 891790797451083790) (lf 1876131) (lf 1876131)) (node (lf 3359067) (lf 1044942872669519940) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1106053) (lf 3539291) (lf 1153049061109858372) (lf 1106053)) (node (lf 8117414155484147122316) (lf 7379400274593406222360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325151) (lf 738675560972320788) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 82473304375316) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499207) (lf 711652308504789016) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 7379481341585722294300) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 138004548321316) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773485231) (lf 96768029491236) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898509) (lf 963864889196724268) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715618958) (lf 7822203208151649861676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 76974940848136) (lf 5839167571) (lf 5839167571)) (node (lf 25502318652) (lf 15570108504) (lf 25502318652) (lf 25502318652))) (node (node (lf 1237015) (lf 7822104113566684741648) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1144031961552699446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558297153620230170) (lf 8560172030501967134728) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3490079) (lf 882796792335859750) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3457393) (lf 140751447720016) (lf 872488965)) (node (lf 1351843) (lf 8264916047727113371672) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 1071941933532561430) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1153018271562596372) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 11476787339) (lf 11476787339)) (node (lf 11068316686594672508940) (lf 7896107269240841109532) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1044945627757707400) (lf 138004548337702) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577896691) (lf 114360350015526) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559503) (lf 954870335466537012) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879686289) (lf 7896161321232462676012) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206597) (lf 90169080578056) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105599) (lf 17181884534) (lf 2105599) (lf 2105599))) (node (node (lf 711652314142883974) (lf 6641539514444890226704) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 499739) (lf 9127026696) (lf 499739) (lf 499739)) (node (lf 15101305045) (lf 1153049057083326472) (lf 15101305045) (lf 15101305045)) (node (lf 3391797) (lf 828759094365454384) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 140753327947880) (lf 11074183301)) (node (lf 1368103) (lf 963853888912801816) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 13153894427) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 127553416003606) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 954870333855924252) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 9371720695450234617886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027415695) (lf 101165472350264) (lf 14027415695) (lf 14027415695)) (node (lf 16443416757) (lf 135251742343216) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013723795) (lf 139646432993334) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 1144009971319881774) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 8560027915313891016712) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3514795) (lf 8560118002699601379364) (lf 3514795) (lf 3514795))) (node (node (lf 48932092846089) (lf 783705503623921680) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466539) (lf 1071941932593037320) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 129751768039436) (lf 17114587351) (lf 17114587351)) (node (lf 3195205) (lf 1044931877553242160) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 783715955024183312) (lf 11208302727) (lf 11208302727)) (node (lf 7046832167) (lf 711654506655629340) (lf 7046832167) (lf 7046832167)) (node (lf 40136939708425) (lf 16375832692) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 7305739397988488773654) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 954852741804097566) (lf 9731956875) (lf 9731956875)) (node (lf 91277957880799342247591950) (lf 963857187447685150) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071978770662473870) (lf 1071965573368102982) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17249001657) (lf 15839297604) (lf 17249001657) (lf 17249001657))) (node (node (lf 117110136283283) (lf 1144030862041055299) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 7896107282434980642868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348809) (lf 7674638242969750470664) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178773) (lf 140753327390756) (lf 3178773) (lf 3178773))) (node (node (lf 237595) (lf 1143993478645465104) (lf 237595) (lf 237595)) (node (lf 1548445) (lf 1098963530625744908) (lf 1548445) (lf 1548445)) (node (lf 140752589668572) (lf 135249460641806) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490125) (lf 1099008063799459896) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 936857580050448454) (lf 1597573)) (node (lf 10551960982613777399830) (lf 6346391613663047041048) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685090993) (lf 882790749048438804) (lf 12685090993) (lf 12685090993)) (node (lf 1597603) (lf 90169885884436) (lf 1597603) (lf 1597603))) (node (node (lf 110511187435657) (lf 878297595049787416) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234443) (lf 9371729701549977747484) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 140748495478820) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 114360215797796) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175837705) (lf 1008913530458210348) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189365777) (lf 7379508371979579588652) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134419) (lf 1152999579059339272) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 16509747288) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 30238650327059) (lf 5829873768000938803216) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 9371900862525073948744) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 891787498916200456) (lf 2056413) (lf 2056413)) (node (lf 3326247) (lf 936839987864404006) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 1099008065410072656) (lf 1409392645)) (node (lf 1351717) (lf 7379481339386699038744) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 140754333909014) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 8560117993903508357140) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957921293) (lf 878288799225069596) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 8265096193911231774748) (lf 97318390292621) (lf 97318390292621)) (node (lf 876619) (lf 140748629696550) (lf 876619) (lf 876619)) (node (lf 16577880243) (lf 130853024677926) (lf 16577880243) (lf 16577880243))) (node (node (lf 114910844559497) (lf 1008905279020490804) (lf 114910844559497) (lf 114910844559497)) (node (lf 3691405331) (lf 9371909854331165917228) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269653364884) (lf 107761266884616) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 747687704002871332) (lf 3187075) (lf 3187075))) (node (node (lf 963857191877664902) (lf 7895918111459421437968) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 417835) (lf 1130493675550572552) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 6051207673089068548108) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 9076626843361478115376) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 7896107267041817853976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 13288824902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 17181098006) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907479523466) (lf 1008913529384468508) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488437388) (lf 7822203200455068467230) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845521) (lf 1071957876786708536) (lf 16040845521) (lf 16040845521)) (node (lf 65427854778423) (lf 114361557975096) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 29139004465171) (lf 963880277192015939) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025196665124454420) (lf 9371846805035894243374) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116164807) (lf 6494001586253917896712) (lf 135804116164807) (lf 135804116164807)) (node (lf 3227913) (lf 7305793448880598712356) (lf 3227913) (lf 3227913))) (node (node (lf 10330573028832560971784) (lf 8264925050528321617936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056363) (lf 140754333794312) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 81373390077966) (lf 17114587295) (lf 17114587295)) (node (lf 3162439) (lf 1071986465498316848) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 900827137522073616) (lf 13355835527) (lf 13355835527)) (node (lf 3825606693) (lf 8264852999531353325596) (lf 3825606693) (lf 3825606693)) (node (lf 57730333745223) (lf 2097179) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307833233580) (lf 1153022669743390742) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 96217938927759) (lf 963877533244899358) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510351) (lf 7896107270340352737310) (lf 97318524510351) (lf 97318524510351)) (node (lf 794705) (lf 127553751547992) (lf 794705) (lf 794705)) (node (lf 16443580601) (lf 114362497499206) (lf 16443580601) (lf 16443580601))) (node (node (lf 99516071190661) (lf 1144031961552699459) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 8265096207105371308084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332377) (lf 1153018270757289992) (lf 53332287332377) (lf 53332287332377)) (node (lf 3408153) (lf 7674638259462424887334) (lf 3408153) (lf 3408153))) (node (node (lf 1302683) (lf 9371846788543219826704) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 738675560569667598) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 747675609374965774) (lf 942181) (lf 942181)) (node (lf 3490133) (lf 891820484265033796) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1044943972181147718) (lf 1597575)) (node (lf 999886538786652302) (lf 7822131139562495524888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153025970829459632) (lf 1098963531162615828) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 6778560549) (lf 114359142055956) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803497552822404) (lf 107212584697880) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8633859947400709554314) (lf 8264952078723155656732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 828753601303609382) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944113) (lf 130852890460196) (lf 7449944113) (lf 7449944113))) (node (node (lf 10035389090457605750796) (lf 963877534318641198) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288719377) (lf 9371756731943835041836) (lf 3288719377) (lf 3288719377)) (node (lf 48933972254741) (lf 666607517547266056) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884494345342271550) (lf 17181769832) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 84023517546408279781031942) (lf 702640710331105296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3825639449) (lf 8265105231896812109908) (lf 3825639449) (lf 3825639449)) (node (lf 2056415) (lf 936823495189987336) (lf 2056415) (lf 2056415)) (node (lf 3440941) (lf 1044926379995103270) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630683653) (lf 3309943) (lf 130857722298456) (lf 4630683653)) (node (lf 99517413499013) (lf 9371729699350954491928) (lf 99517413499013) (lf 99517413499013)) (node (lf 5704818693) (lf 11141341222) (lf 5704818693) (lf 5704818693)) (node (lf 7986798663) (lf 1062977065341222932) (lf 7986798663) (lf 7986798663))) (node (node (lf 1946263557) (lf 878297595318222876) (lf 1946263557) (lf 1946263557)) (node (lf 103915728511141) (lf 9371954881531346681884) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436383245) (lf 891809493645049904) (lf 5436383245) (lf 5436383245)) (node (lf 7852679253) (lf 101166881374256) (lf 7852679253) (lf 7852679253))) (node (node (lf 936845489248256136) (lf 109955995164726) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1089970077883973778) (lf 7822230230848925761582) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 1153012775078117412) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301653) (lf 6641602564839673528336) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 828747552714588168) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 9395961868) (lf 8523604055) (lf 8523604055)) (node (lf 3359035) (lf 8560172052492199690288) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 126455045701766) (lf 8265096191712208519192) (lf 126455045701766) (lf 126455045701766)) (node (lf 15503909063) (lf 720923) (lf 15503909063) (lf 15503909063)) (node (lf 15638257865) (lf 1153012774138593302) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603766799) (lf 774706001822973982) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189316623) (lf 810734797969588254) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040681615) (lf 936856485035114564) (lf 16040681615) (lf 16040681615)) (node (lf 17114783975) (lf 130854232637496) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801187861) (lf 1144024264971190339) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 8265105211006091182126) (lf 134702322573477) (lf 134702322573477)) (node (lf 999917328870719638) (lf 747672310840082440) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211535) (lf 891802892078989348) (lf 3211535) (lf 3211535))) (node (node (lf 101715094446217) (lf 7822230214356251344912) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 747682759690207244) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457315920) (lf 90169483231246) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342663) (lf 1153056756349190192) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7305658333200028598407) (lf 963877532305375248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046897701) (lf 774704901438930972) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874309) (lf 792723704772952100) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906668716) (lf 1153030366324899862) (lf 15906668716) (lf 15906668716))) (node (node (lf 11745222795) (lf 1144001175226966046) (lf 11745222795) (lf 11745222795)) (node (lf 131404458762415) (lf 8265096195010743402526) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750363153) (lf 17181139032) (lf 53331750363153) (lf 53331750363153)) (node (lf 135256306679992) (lf 135253218738246) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117108525670533) (lf 1144037463741677664) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508519) (lf 9371954894725486215220) (lf 65424767508519) (lf 65424767508519)) (node (lf 12691760790363645214744) (lf 828737104132898824) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3440925) (lf 9076590809066900946982) (lf 3440925) (lf 3440925))) (node (node (lf 10478020865789331144716) (lf 8265105194513416765456) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228243487) (lf 891797947900542990) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 828740402667782158) (lf 1925349) (lf 1925349)) (node (lf 3211609) (lf 8560226106682844512324) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1153049061244076102) (lf 1335443)) (node (lf 303139) (lf 6420241640352802766872) (lf 303139) (lf 303139)) (node (lf 140750106329264) (lf 792718756635082774) (lf 140750106329264) (lf 140750106329264)) (node (lf 15638241445) (lf 135249863294996) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033287691) (lf 954870333587488792) (lf 5033287691) (lf 5033287691)) (node (lf 26941055082509) (lf 963856087936057372) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 936839992360697894) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317522141232) (lf 96768163708966) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 97316511015053) (lf 1144021519413788718) (lf 97316511015053) (lf 97316511015053)) (node (lf 401425) (lf 1008900880973873196) (lf 401425) (lf 401425)) (node (lf 12544182333624451366932) (lf 7305586267904576503816) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9445881521099733975230) (lf 2097388) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118208171548823) (lf 8264843985735028801552) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515673) (lf 698134917183275016) (lf 1515673) (lf 1515673)) (node (lf 1728667) (lf 129751499603976) (lf 1728667) (lf 1728667)) (node (lf 3408175) (lf 1153049059096592422) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 140753863868504) (lf 13221568645)) (node (lf 1026919682631049378) (lf 8264952076524132401176) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276696404162) (lf 16845766704) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577798375) (lf 101165136543766) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 900805692213452828) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577741) (lf 7379472335485979164702) (lf 130304007577741) (lf 130304007577741)) (node (lf 182523896823820) (lf 140749300785200) (lf 182523896823820) (lf 182523896823820)) (node (lf 16443662549) (lf 127555160834096) (lf 16443662549) (lf 16443662549))) (node (node (lf 82814444134824463330082835) (lf 117653516083254) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 900815587817996334) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 6125057697579801018376) (lf 65426915254295) (lf 65426915254295)) (node (lf 3326211) (lf 1062946280088928292) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846103) (lf 7895981161854204739600) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564851) (lf 936833943771676680) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 738667310608580620) (lf 1843423) (lf 1843423)) (node (lf 3522875) (lf 1062958375522320432) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764917767) (lf 878287698908119056) (lf 4764917767) (lf 4764917767)) (node (lf 2617548809) (lf 9371954879332323426328) (lf 2617548809) (lf 2617548809)) (node (lf 1646665) (lf 16846225512) (lf 1646665) (lf 1646665)) (node (lf 1630363545428901930) (lf 1062946279149404182) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9961448974183116652550) (lf 86865915330590) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049810447) (lf 8264952079822667284510) (lf 61026049810447) (lf 61026049810447)) (node (lf 999913480043151502) (lf 1071964473856475204) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17249001717) (lf 108864805060676) (lf 17249001717) (lf 17249001717))) (node (node (lf 99516071190675) (lf 963886881576763476) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 954862082686631988) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 1153012773199069192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3408145) (lf 140748494929956) (lf 3408145) (lf 3408145))) (node (node (lf 828746454143238280) (lf 900799095143579664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499757) (lf 891797947766325260) (lf 499757) (lf 499757)) (node (lf 141302345490641) (lf 114358739402766) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375437) (lf 1062963873617412152) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4899086345) (lf 1143993478645571600) (lf 4899086345) (lf 4899086345)) (node (lf 7046832137) (lf 8264916049926136627228) (lf 7046832137) (lf 7046832137)) (node (lf 57729259970569) (lf 891802896575283236) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735143) (lf 1062977065475440662) (lf 8523735143) (lf 8523735143))) (node (node (lf 6420178585566483398790) (lf 900827139401121836) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010555477762724118670) (lf 9371954882630858309662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027399313) (lf 140753058881640) (lf 14027399313) (lf 14027399313)) (node (lf 2056435) (lf 15839395920) (lf 2056435) (lf 2056435))) (node (node (lf 7822230220957885309074) (lf 6420151563962208682000) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633258007) (lf 1144024264971190326) (lf 65424633258007) (lf 65424633258007)) (node (lf 778315) (lf 1153022668803866632) (lf 778315) (lf 778315)) (node (lf 3359007) (lf 8560118003799113007142) (lf 3359007) (lf 3359007))) (node (node (lf 846763051944411276) (lf 6346382606463792283672) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564831) (lf 1130534357884059662) (lf 1564831) (lf 1564831)) (node (lf 1925351) (lf 936826793724870670) (lf 1925351) (lf 1925351)) (node (lf 3391835) (lf 129755526135876) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p33372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185428d86bc8eab20ec3aa45e98b8217a23dbc84f0f6e0eca84ac13d0372145c01b815aa10b070c28c8576906f20dc041483d8c32421241bc7530f821f5c225c423089517be21081c50bdd1fee01d80928fef08a484a47c783a2025a29ac03b012114c6298858b0a6917be28b80370aee1fdc3fd883d10121f1c41b84390bde1b428c4c5510d79461e01d8096a2b345642ae4445885211128c2c0df0eb21f4a8c1c5ab040146062cd85950aa945ae3e3883d00c245aa8bfc3b905fd45f62cd8554a2f710a40228442a2f31f1c28b883d0fee15ea8bbc2f3218545d63018605004545ce31a844ca2e3015c226516f80ae18da8b6c5cb0e45206e248865a8f9720f440d85f28aa315443e550fba1f6020a8b5c7d1221145868b08082a17f074c85f516981e604da8b3c7750f0143ee87d87c6a2cb00b42ae51638c86149a8b0c7530f821f5c8844637884618dc29d844ea2bf0bd4861515d880e173c10c515b8d4a1b4215ec2bd055e0f4a8acd0970fa11cbe39787c4a2af181c349455d8842185428a84388ab7156c2c9855ca2ab14242ac51538a2e10e2834c42920d145460328096a29f192c034845c906700e408e91208eb320cc3ac514d8016001c0d3514b800e06a23b5c8210ed5452628090e686df1b640d5436b86de0edc1b5514783d216cc1fd871320a2083a8a2c5c508a215528a1c5a7228316f42f2509580ea425289fc16d0b5614ba89ec5bf0bd1427e202909ea27700e40488011019906be0d78e1303863b420d7c1c1038e38620d5c1af002606aa89cd13922763a4c13a8ed2a27709e41408e88a27334dc69682771a4d44de1138043047944d689a8e191da206dc7225135a26a384c0df8e06a26b07140dc8e3e8cef05040bd46738b4e17922fbc6770bee19ca899c0b321ba0a9c898c8470f3320a43cc512f89ca137405480fe848b18ac122512d81ea008a895c141035144a62fa85f70d25447e39585eaa0cf419c1744795a23e1e52893c1410301449605080fea24717142d2512181420332420c3b3108220fa88fc84310a144560b2911484b308a43268258a1b70ff486d45ed8b1217b288ec5bf0bca17b62c684dc8bd717b42c485eaa23716a4873485990b21efe1d987c30f7d44661c3911790a61ece41c87b2888f10a431384470b5614a482651158b56413210dc403043508160f68204a2270ff434951118b861792887c0a101954436115828f0045442e38c86928f9f0ff420a472f8e5e1f3c22651098c761136211844ca20f108c030844e905b2084416510587760f341625103809205f2880c2290c92184287fc64900ce095287ec06321c943ee41e874ca1f31f3c41d874aa1ef0a3417f50f58a3a43ce42287ed90721fb2420c84f0f6d1d064208741101a17623c5c78b21e320ec3e750efa1de43c4755825b1d2543c613982671d0943be7438ebf04c23a7a876c06300d2137a875c9891306064c4bd50e987b61c12354c6ff0d51439e2df85e48d531aa42d250e5851a029c07f50e3a1c6044c0828ddea1c736ac0868db481a7173c2038720819f033c00480d2a1c307a41f98189041d437e20086fd0da61c9c38f50dd87be1c2210cc1ef0431107e2e0841ea1b70a341908304a1b315b42ea441f8dfa1ca40c2c4010e4105fe0bf800b03091076113803d0c520d74121409b883e0ed420e40998136001c04c50d780ca0262399c04908811cc600287330e61435605280cca1a7176c868c715219f413c40550cd864241da3b8c8390ee1432e2028722a193187421f50c78c3e196a862c7f50ea1149e11482568a4b149429385a4a18708a43218254a18310ac24a864108b91fe602481808e731ce43fc8576a17f05040d647238dfa1c8a128c22904a12ffe2148446905f10a4113804b00451cf6311843e8aa31cf441744c9898613242a885a497fb2ffc5fe85a4a17b18ac0258442a17714dc2bb42f182860f4a055c1f301550bb617882ed07a51fd641087f88eff1fd43bf47498f12176c3a48816a1730ee418250a9a1521dfa85bc679060942d637e82590c92193439150b38c9a095a858c22904b142be0a381a6a15b05040d350ab87da080a854c84f1015429e0bb8165004505c60b081710045429607e828d0609080e2d58202a147134426d8eeea14342342ed421b8b9a07bc07e821aa13f1bf42e586910e414276114864f04b1426e1f3841aa11307b484450998f921da64108768a12f20f43e350958c9e095a849c80b0fe3213c3f850918eea2032847c8430f29423682a880ca1171fc43fac84f107d1d0e3a187f4a1130f9c10250878aee1f1c41e87f68e3b1bf438e50858cc219ba426c84d0d3d420e3d48839108942061468300a0ff1d1c424507d8d422136426884f1045209e1fd8ae28e8b1d14413507b87ba1c2283cd04f107d41de1f284148ef70e643bd5075878e0c22839c22b045a0f4a838c28d05951dd642187748f4f210c3d3506f885a10bc2d245498a0e152282bd0570d4507e60f381f8a0db0fac0b5904ca0d7092474f50698c4e111240cc72f103217ca833c71520cb21543d1c8290f45418e17488230f3b213c3ce50618282008a82fc1ef04354176284852ea0b71a7c82cc70920af209482ac8431081414e427877ea0a3215c3c3c8150f0d413e427884c8ef70f8c20a47478e8e1dea101c1ed02da080a826c1ed0405) (ReplayFast.packedGroup 6 0x10e2527ca4f23de064c12782d71d0d000e00191cf1d19038674283451042210c00191cf1d1a017474780990252040403087d30eb203848f98b7ba3b2065e0cb8aef03122dea0cbc18d03162b8a070cdaf013a037c1708e531006187425b8e508007375c8778e85068a208442191e9013204048f881291d1a47cc02c80610fa61f543ac876b23c2479c06e80e1000602741248dbf032d479e4218e8f00c21f5440087d11eb2108c1a28189031636c48f384b700763a2c8348e991d3a1b9c8ad8e9aa3e7293c29e8e90a3e30d1471c51efa3b228528f4c8211d1e01a404b803f007247a46d847358e6a037a8edc03f23d547460868e869eb318cc31d8f58a36f01a404b4f399d1e474474949eb87ce4132410c9eb1042190c32d86191d2920868ed8345108646dc410812913d647bc0eb8e8d1c723a4429e91ab1e722e2c3778e0f0a323a628f7ce851d12098c74349eb93d646dc033825709c127ae8db884323b60d14410812921dd2086747882113d6478c27d8b90a3db0ccc0a451b780d246dc41491db23da04a47498e970d2e3a1a8f6c06922a700e404a48439d1e454c42151eb8c3a110a79cd1a90dde14ba794cf291e8e3cac1338f38a3b736c474791db23d312dc7454843908601a44148e8b08ee3a4a39ac7590e6947962ca85e4a3bb0bd487f51db9bae477430e91cf23b536fe6d7853d1b7d47768ee91e503ae3a3c8ea9153068a27ac042813509c247a47a78e84a3d33a3421180610fa2479e02d82211c1e36c471c813d005e027439851e59d1e47548ee915323c2019c8f28f519ea204d28f2c34513d727ac8f1ce8d1d2214f471c51e19d0a477e744826b1d2541a62949068a3bb01a422e85f5007e110a8e7c0691051454e8e7806922a63a3a8e7d1cf105218748edc80309c1473e8e78e8ea3b3173410b4345868a47628e9c6190cb546f603281ac868b476c03291bd10520d1401d8039007e474c74751db80ca46f44148345007e210c74751d980ca0d148ebc00b0359474e04591d323ab375c0838db0a3a727ac8d591a9104214b44f689e90ac23a428dec345001601940d6806503aa46f474451b78c8e11721a2c34500ca46dc74451cf9d26120474846a78df61a9c37c434580ca3a3c04b81d1237a20a427091ab22a646a431e865b1c1e3a441c7861d0c363a2c296836b1d32145c1a28b64a37b3a3c74991bd09c2473c7a791d18d363a1a8e7c26b1d0947363118442a39700bc39851bd88ba191c74991ad8d2a3a5a8d4c5930b36137a8a9ce9108d23a32899c0bb0045434e395809aa16b415483d4f3d8b86417a794cf291e7a098c7984f2984d609f47944f57a1ce16fc8d74f5189c23d3e17a884f8c9242c2421c8431eae11847a8484388ea11a47a7483b8b9a101c82f40058ed2001241cc5cd20bd20d6375809a8c9f193c22e48298c821172410d0e70b7e46a240fc42921a520760388250902b0f7c8994813845242d2404c3df054d201e01c91bc900b018c8d648038c7a196a106c1e9041908460f48210846b087c11a41fb83ce07ea0fbc1e703ed084e0f48212841f07a4107424f8442093a3e1c47b22a51e263e187888efb1f0c3be47638f861d8a3ddc8150f751fbe40a88128fcf20543f747c1902a1f9a39fc7c10e7d1d4e3e087528e77202439d475b90121d6a3f2c8290fc91f7641487dc8f2320a43c8476190521d823d4c8390f511ee642187b88e6f210c39b413f908604fa3f0c8430fc1197e427865e8f7b213c3de47af909e1eba400c82110691cb641d872c8cbf207c32f45f3903a17ca2c3c8070b0d1ffe40085868ffb200c2c347bd8ffa161a3ddc8050b0d1ee63ff858687671eec1d947658f7a0eca39bc7b9076504fe3b2813e800b1cdc00247358e6a0012396c72d00091cee39d80048e7f1cfc00251838c0e19ba8b9c1ed230545be02e9172a29f10ac8a7510988e245ba122c227048943fe11490fe80c30184884473388521cca866c3fd2199061637e81848e7b10a439e50c9885243228e4c0710a4d05260f881488d671bfc359429784560a5a38dc6fd0e351c7e37e871e8e431bf439042538452094a0ffc1ed03fd08060f68200840f07b41034243844e090a11fc227047d09061138240888310a4220466b8e0219aa22ec42b08b90cde11683368a2310bc288423d844e08f210bc1ef042d08760f7821c842b07bc10a51c787c21c1a221c429088510fe214843ea38b01c4859518d8b9646328c5c64b2315470e0389162a2ef01b48bb40d38dfa034a84ec075213942f621490bc84ab008c3018254a38314242aa51bf8332008a8dec129012146ee32986f6a37301948dbc1d5012d435e0ea90d6a36b16ac0c051b38d4e1b728d8c06704520bcc12a42cf896a1692164c2c907720b3a8d7c58d09c546b60918090a2a700dc8a951ab8b1246a62c684dea34f188c8bd51a580ce095e114864904ad1e3e3e0878ea347162c2aa50cb8b8e432a8d0c067012d467e39887d0a33b166c2af519b85a2037a8ccc2290c9a094a859c22921651fae42187eaa2a710843099152889f108c2274439884210e28cbc07104b1465607b8022889f14f42275193814a16928c8c6630b49463e330866ca31b1a448654195827a06e40ca518783ae461a26cc4d90b49462e21580730aa61172869c049088513962d990d289c313842ca84e48d7b)) (q (ReplayFast.packedGroup 6 0x1482960c4b525814b3614680f305fd434e1cf90d2a5970f6c35d8706a4ef213434f857f24ee2092964c68320b54b1e1f680c503fe05740b492370b1a0214011910d253e048c05552c381864b0a962c6830e294b0e05e8022a583039c05552bf8f76212295ed23b09714aee1c392b9a22e1c4a95bc32d24db0f6c9368706a56b1ecc3c152b38c92094a957c3ed255d4ac62858148a55f16a491b52ad873e105294fc0c503fe4a7c16552ab85964aa694e82c4a54f16a494452a5863e1a8a951c4010e4e0f94950c39f08314a7e1628169253b1894121529b87c21c2294cc7450d4149661f2832124b14a5e2848556a52b1ad41b4438584920e12949c39f01354a4628085eaa27b140489e528f82e60da2946c68310994a2e2d4872b251316fc2f3528789e6416a942c7a30f694a0e42487ef0ba94a06395839b013549fe07990daa4fb100493dc727083549e603990ac909b213438a52778fc212f293ad07b24e744c41514765865a09243b292718f460b92937c15103f149b6841834ca4d70db41e382c6a4d30f04163526788021ca420d52658afe12f2931c1792099498683c8706a4bf1eec42b525d8fda147292dc32524b30ff420d525787fa0c1292ac5a913d5494e3668712a4a31cac921524f865a1eda926c33f0551492e2de85e6a493478425c524787ae02e4922c15703ed490e2d385e6a48348fc0fb5235a46a072291fc7e50ef148f601e8096a4771f044245239908e1f9425e5237818a081291ac7750edd48ce1629231852219b2917c049239948b6023823ca457187c11f52298b524222913c23f047a17d400390b0a44b16a410252238ec21e12895c1d1225548860e28517006e421c21c521f8c3e487601e8240a39f12648e7521b8082060c0f681fd0b49207e30e881ea0c301ac830414382860cda90cc3f1242f0ba43d187649b5f146c6d7444f80da113a90ac7b70f260a9a909c02908fa3d42908c04304811c163db883f0e09483e314823ea41b10341e9481b8c3a206a8fec62b23f947e602391f8a417172482f5209800e090a355c6ab066d481e023862906c6090a902c7f30a89480e02284408cd318ac0258bfe852f19a414b51ef85e647ba900c14106b606028ffc35d048547f60258444a2f7187424d917aa0d3012483451fb897a47863f287fc89b318748f044d589aa13628fcc61f23ef0d6c12151f590961c2a8f9c49b0cb547c6320865aa3df049c19451e98c86094a8f1d1e30a4e17d412191e786a60bb412851e3856e0d6411e51e18922110a8efc2ad07a54756013810323a301448b790f9a1f2020a8e5c7ed0ffd46b63148242a33f16242ac5185833605228bcc06722c5456e30f8240a24714248914f598b2617927a8c51708713ce603280909d2f07440484e8b80ca0252729c62b048539461f284151c730f04165485990b21c42707c4a10cb5375e01f849d012936fe31582408fab06e439cc05f0a7a1ce43ea4db1827a02740178db083ab01940ea80909b63108c8cf805e986300f411e4b7b807e0252527c037084204f40029094909f019c04848218b8a1552400c069093202523c6c5cd043115ee01f849f012915e60318090889f0bf4427405f80be113a2bac6a50aba1b4440087c88a7317643dc880c8a5301748b782db23090d7e14a861081bb16642d184de813f18648c740038a522ffa000c0030002027c224806701ba10c48b184a281bb03740018e8b093e3a4a06ece8f01ba0002127c44909c1037634d869501b906562ff866c81bb019c74b8f4f1d0d027e04f80dd1d19027e747869b1d0e000c04f819481bb037400141959d1a037624c8e92813f00040338f4f235a3a3a02dc3ff083500066eb8e851d1e016c8e8809f0006117c06e849f1d0e3a2c748805d00c20b5c3e9875901be00043e890970aba098c74486ef1d31037606e82671d25037602d8e86813f000c04f80dc82770ffc41c40dd9e72016e742805b02763a44747800308be01843ea87f5049e14e424c819501ba04a42bd4195a3aa00e4403801300ca38e48f184fb0af215d40df81b90a2614547448e0f03020d7c74c40dd8006093c29c863b0932065406e8e3923c63a240df89888a73117c29c8e908ed70b44194453980c21f543fa87d1212e06cc29c81d11c7214f42bb85151d321bac74e45399c1e3a7401b855d0dd63a62127c49f1d15065603288208277000c02d809f89323a3202dce911bae3a1404f8f5900b6477a070c78d049d016e747800308be065402d80dd8006117c74691e31c72018474e87d510021b9c3768e9b01c23a6202dc065100e4754746842300c21f443e9875900b608846d8809d01ba08240d4912b0276472c7074195800607540eb805b08be3a3470791e31c7201843ea876b032a0e0474d86e71d39027e7428dd723be3a440348e8f0a72027c403857a82b30d7c295409f800607540eb8e9300b608840d9842108be3a3c52780ad1c7230c470780370f86145c09e87c50f921cb43b487f5013e0562527ce8f0af712dc6d845398006124c7454159a12a05642bd857707b207ec2e985390f7a1dca421d1790f8520868eb80908f1f06fc1bc853f148d0d162e7905e8007000c03388210132025c01c864f1ea1059e0b3814881c30e048ad40039bae3a140018821068a210c0708e3900c21f5c3c7863b00ba2dec5274daf8c2a) (ReplayFast.packedGroup 6 0xbcc0368f4f26e10a7e0f881f3053d4e062dd8210a6e3168c2cc909d09b932be65f8265195d4db665d8473196d4d8e23f848719b14d7e61e8c5d04ce30da9a0d341192a09fc652534184ca09b465d517584f6325a633c015002e18f46334005800a056a676c6d90aa933ae0168c3d17a604140878bed00c62ea2632c5fb0bfa008a417c623007e1274221402d905e30f4016822704524d82016c02d19d6319461e827326d933ae0f981f10046337e63086090bf619b2632cc5d105f095c0168c610b460f342cc83c30c32128432d863d0c861904180935f09cd095e417825718c9335e011842b09bd31968ba8c3d18ca33b434b8cea98cb30f4016882f22ea08a48b88c65096e335c66f5175a2c620ba5dfc155268120be0168c3d18c220bc5df938126c218649b88c9f8932196a5dfcc9f177e136c627517183e207cc214803f0045327e61e83cd077620bc1628c610b4616649b0883d09c5319634d8be2977f11244178c3d27022efc9b04c27933202e44dd4bbf98c219841dd83cd105e0b149c5482f98aa2f4c0f981f1105e12dc624429f844e00f4011402d98c230f49c1802d053e2efc30c918f27012f5e8e18c26977f2f8c5e18ceb03e207cc25b8cdb105e2c161388c84853f1fdc14f4675858a17da14fd171005a2f5c5df8b9f03e207cc8ba8c6118ca0a7c3308619079a0eec33a429f97ae2ec40168b9f18ca30f41e681f107760f0c0f98301178e0b6464f882f09220b145d6829f1609327e5df8c9f173d45d64178c9f896e2eea633c6190792167c33086110dde1ba43594bd7805a30f40f881f304ca4d8c5eb8c9f105e319a8b8cc650c82117c8b84cd78d32335a8b8d1d318c1319e25b8c989037190440d4c65a70630f45e1826519492d4613d8cca805b4e0c62e9387187a31841e683bb0c324e24162802d173e2d446328bbd178e0f341e1865b08be14a45d0938f0a4e0c025a8cbc703e607c441783cd0786190c320863f22ea2ec4180804705b22e8c5e58bbd177616642c8859f1782155429685170a762d42016c02d270e168c2cc8c670c82139a633c02d270e318430c939518cb125432d402d98c200b422f86358c32065432d402d83e607c41dd83cd27120b144179387187a312401686350fa2425c13d8c430dde47e49c98c668c6b31942668c4f0c6a45c29cac5a30b32139a9c9cdaf22ca304a9c8c27104f631e29c7c1f303de4e3627f80fea71317dc630536787760f249159367008e0da29c3cc610cc24e1c9c4938b8c3219ba5eac02b004e2f529c4d38318b94e1e630866107760f3416293858c4a19b233ac2c50ce94e0e61e827f17514e062d1859909b914a604e81050a514dfe0248676a6fb098463b537b89fe04e29bcc4290856129a9bbc1b10fee155265ac1f10b22167c0f98cb502b2302c29685170372227c44d802282b307c40f685910b3e05f40ac817a80ab015c02a8cb70fee3252397c72f08714dd61408279196647dc63b53738a76257a8bac1f103e645d29b8c5a30b3218f432084dca6df17fc33a536d807a30ca9b5d36b009600fc5d6536b977600f463d534d8b6a4d329afc1f303de4d7a12ac22904a94d9e0f881f326cd4da612d8e8ea6cf090411385fb00454d969b0849f26c74d8c12d827117614d8e63a826517594d869b0827304ce31d29b0cc8504b632929afc12501fd4d761ae823ea6b702e40fd53598c46188429546678e02199c2d240a98b5602a405085a5077a08129abc1a3034a008a18cc31900f6046a9aac5c9033e085a9a9c5c9033e08629a8d3432122176a40bc763102d4d3e2cd85950ab14d3610882aba1521762152c2ab074a0a929a5d04f20a60fec98282110cf24d2606a84e6a33b17148ce84e6a68f14242e28451228a155c9a2c6cb030e451a9a1c3dd015e07ea9a0c6bb0e1643cc290c5070aca148299fc5cb0e3d420e6a48f6104da3cca1a8d08306a14cf6310866f2677181c3645339875e0d3a99bc5c508b2139a183c6d90b8e1c7a181c30707820c0a99ac5c5033615628b9c16d22e54bee1f592faa31b1b648c65333a5064372998c0ad02654cbe0b6852ca65b06840f0532b8b5241b2994c8530e254c9e200872926194c961fe8300a64702b40ff532185120c3c40a531f8802105298ec50f02914c6e1fe8328a63300ec04a53178f3a1e4a98ac72b24954c4e1fe83e7261f0e7c9875311873e1f9a987c72b08314bbe2dd83fb0d9a4bba986c3e307321062985c06d04a14c26144824905c94b3e9678844a60f1a0c982c3fb0b761c52981c5c10bcd4c0633c905aa5ff12d405552fd87fa0c9420a52fb82d607fa97cc62504814bde3d68708a52b052c94a52d987fa4b62923c3dd248e1aec8fac77d23e9455e3009156a42b0a2490a52f586224a32979c3e308314bc688b8716a5df064c38b9051042517a639485e8a16f035485b52db815a4b6a976c7b70f260a8a975c5a922794ba61cd84188f2f0f5c196839104620d243cb82aa9e833d047e892e78c4a08fa972c24905c54b8e05984bca5c3169c92552df8e4e427a96ec4bd0afe175296dc14b03fd1f9e1f384188f5b0a2441f88470f3a1e643a282e50546098434e479b8f361d1c0fb4585869a1e943d687b70fce161429052d9864a1dea96bc28906220a9a3cbc7a90f2d4b5619686bb24d94b4e82a90dca5a319e438a52cf8fda))) (q (q (ReplayFast.packedGroup 6 0x2fc41058cf10b462f4c2c885990b3e2ff422f81df0bde2f5431781bd17ad18de32182f585ea094a317c05117ca341408190f90c6d17be3218c99000e149a1ddc5990cf22fc45e985a3077615d624a84e287772f4c1dd420b83da07cc15f820b025a129402280d08777168c2cc867909cd082e0f68c0483cb322468282750dd2333a0efc1df0c862f4c2d185990fee094c17a84e683bf013c5e085910b3e2ec41058ba503ca2e8c0dc8575176e31940ef825d06ea32641dd936b0a5a145c5224575974a2e8c5e081b9176216642cf86e90ab22f2c1c0853f03b6291a0f2c04f04162e945d88bc1079a16641e1859f0c5e31943748559179618e41c0853f03ca24f46338bc70e462e1c3418b4301f60c220f2c04f0dd22f2c5e0802500922eec0f285748417013c10585ef18ca18be0238c988bdf1ba40e985ee8aeb1bbc2ba8bc88bdf16642cf81ef215a06ac03985548417013c10583bb18ca15763788bcc8777012c64c420b809e2e8c5e08bbb03ca082c3778c651932001c3708bb7176207c40f78bcb03620ddc31c85370bdd082e0f2804f17822e8c01b84211762088430c8bc90c2a15743e287c9105a082c3748bcb0c721a9435e8819068e19746088bac8417013c1dd83c918ca0da415d922a83cb013c5e0845f08c614cc5de418f98c2013c0f881ef14aa08bc3128c990576011c0038025047e0ce40c781e526d62f0c5e08ba30c2611ec7a885170f921da43fa9095174a069c0d881b32175079662e826d186d063e6308a550c4a0aec11f83390eaa4d7464c804b008e14c40128007008608bc185804f0b32167c5fb8bd321661564396820b031e2fec5fc8beb18022fd49b181e522c9082e6128c211806308c6158c290c26484c28b86a52311063e028818f19de33645f08c1319e64d8c08181b521f64e4a0c7c18f0a7e33f46718c190c26484c0f2d0992129063e0f281ed03de063c1118225120a232447583dd04164bb20c7c18f18321d9c5f4418f80a214c40f7895b182a305c6078bd126c618bc8b285150aea108404e87cd15ea063c39f495b8ece2f8c5f38bdd26c6459435285508ecf06f40288103013a293c66d8ce126c6421486280828e5b16642cf8559004a4dac5e08ba3173e2e945d08bcb0842425428b813d013a016429f876712b61cb252aca5518e92f4e9b8806d17e529560278c0917b62f4c003806d17de301c080810314aa2f8a603c04f18122fdc60e8bdb19de2f4c03a8ce50a7a11c4642802b037a014c41b4bd3809e30245fb8c1d17b632140158cef037a014c2cc859f216633f42ac8bd3180e1d2c041845f08e2193c6724c07a1e244243fb8ce497a7013c6048bdb03da04045e98bef02062f8c602c2bf019d2fde0f885990b3e07bc03891c526ed2fce0938bd297b709e46194755809e1d545ed8bf718a92f6e5db8c0517851d560278c0719320aec0238043000e00940258f4f187a47bc5d4804f180e2fcc63d805117b633bc6658be319b611f40e3809d0206020c8e8874b19ca1d548cd909c97b701449b18281181a2f6c6618cc703861f0c08190fa987b301c0038f4f1879301e6038bc3176209ac5db4c7b999e0a0467d4bf397f60a045f94c6598ca2eb45d8825d176d31e615d85f694ab07b40f98a54987b16642d1937109c5302661e8c09178515462a886bc97df2fec13c8bee983b309413c8c1c98eb013c5d44c11857619ba603cc0718213196632827504d231d2632cc9704be31e262acccb04f231e25fbc28117ed30f661e8ca504be321261ec26d04f231d2608cccb04da325a604cbb104c22eb2603c28104d23292602c27705022eb25fbcbc304ea32125f8c64323a52f4e0f981ef05e603fa52ac2bf01910b0e31282c30481013e5e99179186e013c621826304ba295249ec1f103e624f44a0802297bf128c04a4bd3809e310c62e827704fa295661982571879013e1cf804f03e207bc60d880580ca069a12bc03d1931013e0278007007e00e401d802d17a6312412b84b718a9095e0978257013114ce30c91f084af125c0acc5990b3e061c2ab85910a5a313c52a8c58809f013c092866d03e207cc632412583e207cc304860b0045013e0348125100a013c06e4125809e2fc45ef8125009e061c2cc859f012e024412b811d17ee14cc24c855702b23024000825b196a32e25fbc5a303e216640f9822919ad2f7e092804f17e2025c8b8822917bd2fc62d1859921d914ce9b0853297bf127c9b2853399764df464a4125809e168c2cc86251932090416190ed0059013e5f8812b025e00b40438067024a1894121835b009d0496882935f0c324dbc32d404f97e204ac097802d00d2019c092882f0b22167c312841d048614cc016804f030e16642cf85571812088462c833914aa2fdc66a8c1117be02745274a55980a29546244bf1905e061c2cc85910b3e0264048845f0942125c027806300ce155c0ac852d1812301c3128c9904820b0c5f88cdb182a339452a8cee97e30884319826717e22f6465c8cb71b62302a603c59f0b2214b42cc81870aae301c63d8c7f14aa32041308cee98ff33941308c7e98f731ec1308cda980f30541308c0699330aec97c4c098b3e16442968599030e155c6508c9d1932302452ac53d0a2e06e452a51ff8c5247fa9c3c4670899454e0959152a707168c2cc81f303de03fc17c84dca6e3) (ReplayFast.packedGroup 6 0x332c82f50998d8e05cc1b54be387d22f8c1b250958332332a14ac2950cd518be279862ea11b1144252508597f2459c1d44f51829607e279ec6b5196d0d1620385cf06893a2e1e082cc86f7035c1bd4c95849232526f8cac517ce29ba6dfcbe7154136c622884e09b5f1fdc2ad4d05834211542ad4cfd8866130267dd051041d33ce1168c248fa74c1485b9380833f067c3e94cf1a0fe1662615c691185533be380829107a508e61f482390d8a0d9a1bdc1e920a61e741bd87b6981f16ec607437d86fa0b92675c19d237d339e031809499cb2c2c5f38a8c99c70a241514ce194de035c5464cdb8eea07e266cc3e907a60d9411b910c99af08e4362836a991f323c58f4cd583324ac2665c0f92259331e0f18e8b03b9330e284913e997f0fdc10840fb81f6465264ec3e1193a07e2171c2e3075e0e3265dc65919731b1437b4cb7846e05bc1b54cb59be24c2c7b54cb3872a3282657c22f06c92fe606b83f717f132966ee930b1d4132861248ea0993b41fc8e34c978f321de264ac0d715d1323e9a18aa0990b0ea45504c8187522a3263fd125000e448263dc16302ea008a63ccb9f0a6131de1e383b7040a306400880a10a4e0c2263ad3570431204e1f483c706aa0b121a2c81300da0d12633c2491ed5319603890b0879b0a1c1e9435f878e0ee41e6835e98bb296c0c98a1a98ab057c0114c4f94922e140c58ae8987b0cd435945518aa22eda485c90b121e1842619c0d5023130ae2028bfb051a03f43e991c5061130a636c90ca8cd712cc3354c258666008a1bdc2e306f60832611c301183a0c12610cefd1d1e09847534c19a09a3064102435fa0e60d7c1e94c1f8086456a60ec06d0a4d306602080cc982f081482680412241305612483131d3d304e8718db31d76041c6ed4c11822236ca607c0d7042130360c9820c98170f4c83982910c210d4e1f4835323bd302600c81ac980f02b408d4c0580ce0942601c3af05c9300611b82c897fb0d4c1e94bfb8b9e101c391435b86b60b22346c68d0c2124f62d5893c97f316e41084bf78eea0ea25fac0d7031208325f9cbe7156d2e961f58ba497df064c2dc820e97d713cc82b870897d305cc2984be7a0f641fc9a14be5a0aa1c225f1c3c705992f861aa82cc97bb1ad43834bdb81660a9a5ecc3eb2099138e2e284e2863302cc18c4bd788a2156a5eac3f925e92f4e1f0927482b71d9c9634035806a056a054c1ed0151210e23d884297a3189c21f4bcb87f24b123c5c5ab0f152f261ff873e8a9316c42a44bbf87b62efa5e3c50f26692f0e1ec926e978318748f941eb828e06b209fc1eb027d2ef61ee935a91d716ec475481987ea206232ec5cb0cb916460348590977711f48b24bb7806e36ba5dac06522552ec61ef870a975b0fb491b4ba58b56498a5d1c3ff1e792e861f382028fa717343e940038c4e000a5cfc04b1b7d2d4624f91da8c9f01d432742458096091252ac3fb20a6413c52a4b0587fe4d4a52ac5bb11d6083c36581870ab1293e27785da92b742f48d382c4927b413410280a1214d24160bb820691d70fec38948c987c21dd482a81f9252a471a416c153104f0f840fc48198b6e494a3ebc5bb20a6413c10783790e251f4e20180fd04391e2e0bc86c70a5d1d9e06292fa8eb316c42ec437da09e1c54388858106fa1eda3abc21124460462002c09d005e00123aac5b90316083a3a7c0f102651cfe193841a8e6316d42ed84e5101619e482990db01aa0842396c3f5104d1c6e2e686d781e2417a35ec5d90d17433c38945498ac21522342c5cf080e1c7a32ec68b0dae1c6a31cc4f3022d18de3be884b0e1118be08b875d0ebe414c3f0926504210966036825887170e2c27145f181ae17be2da87490421168e34286108b330f840fd43a9816207ea1c5d12500de13721c4c38b07520e221d3c3a70ff9056e28c834702b5164624b915280070124001455d8932476a226c065028207440d643bb989231642318c4e86bb047426f42c38de21052105c20b1302054c4ca420b82ae05544bc41df8f1611320c7c48f239901568508708805b4234384402798c2063c0ef8c75268201540f2802d00ea077c63a805503ca00b49a0806d004d015602a8cbb04f231da02ac27f1609009e63a85a30b32139c33081df0792167c9a086490416472402a827f04e233945fd8c25190a108c02b81090c4a07940168be3002e001c013809d2202090c1ad835d182a1acc0da813d23320b4406f87570eb21cc43e9874f0be24e1c0418cdb08be42f202ac1df26da307c65b8cbb00aa09e43188c77089a18940f287d7005a33ac5ec8753000e009c0419375036a302a105c20b050209fc659420b96a232ea0efc619231e077c0f2802d009e2ea4161820b00da01d49ca42c38dd20b0c0278ba90c86082c3788cae8587077c0f2802d009e2ea416186f118ce32bc1e683c300da0c1412942c38c32077c0f2802d000e090c00b804f1752089c1e683c30792167c105806d04a60c1433086110d821aca105c20b22ea3252105c26504d232ca0f2c0430585077e02781df176a2eb4027826f0aba2eda0efc1df18ee4e443788c8e83bf09d41388cb30de232fa0c7cc61031e077c0f28c791866097c61b41e58b4616645e98bf10c6e07942ba820a83cb18dc1dd81df0d961ba437081e519320aec003936684170eec31b8ce7009e)) (q (ReplayFast.packedGroup 6 0x4df62828f04a4ef13cc18b83f90d0649da9bbd125000e443a9bac7f709cd4dc60ce91d8a6db4acc7bc536b84c23a8285dc22f21754d9e15c8364a6cb018c03382fea6c71a3c29382fe976b2ed451a536197fe19a402282c4a6bf0fa411b882aa6bb0ffc20c4285850a44b29a0d2b31dad4cd61248ca48aeb1a0c54643578aea139a012c02507fa0d5a991c0bf01554b1e1f083a89a130c7c7644c4384f609fc1328f7e900f098c6a94357804a10041ab4541999647621abc39b004a310c1ab83ff04a23014038809b100e15040b581d8987b143436a86c11879310e01283ff1ba60d5c18f809b1d6e3a7c1bb826b1d8e1b9475f4357804a0ffc2068357213a094c959919926160944602864300e234221abc02507fe374c01283ff081a0efc1f48eb506ae09245ad43579d6a310c76e92c704920dd413582691e4e2b4c1ab8f171a7a1b840e88368a5f3092475a52f582de025267dc3fb0b7633ec98252c79d6a0ddc76e52c587c22fda012c39b004946261fd9188804b43341cd8024a56313cc25e529580ca018c10a4d19837234628dec5cd23770864035905ea33b0fa40ba80c703fd3f4e0488d0d007607fa730c83f209e20626f9ce9f1bb60b847614d0d80720242670cccb042921662c4858d09cd201e123825304a24c2c3218071100e2d1451a8ad300f60e540c48d1c900f0c5c68680d715d2216450d4541a13a091c12992b323320944985864300e2150439391091bb9150618b8727100e0fc468680d719c22bfc8ce91bb0d062bec8278e611fa6150438a4d0d9a1a32d41408df2a197432c40251bb87c2466e41f8708a1cb439489282ca900f1c9c403485980f60e546b0437186e221628b6c4512203171426e504b84920e547b54e05878e0b12012c02507d210526fcc0390125343e8808d5e804b0e6c0124d099a1246746ee4d099a1e201c06b8aff233a1a0c57d86cd2095009601292b3233237e48b68c0504a6190c128807126164664959824703c2342451a8b4500f60e546964d09900e342406b8aff14361a0c1ca8ed69a13342465283791bcd37e68cd80249a1f343c70282811bf143e6031824b012142ee0a583649cdf018c04a824b801203fa012c3e90e4200941258c439886374e4038b44988704046218a3515a601ec66cc395031238fc6968c95a29a3ce2621cc9507e23a841ca8bb59436465452f47218e4e106232ec5110b49092e012824a8b47146400243578b760fec737820f06ee0a163c3885711d509362e5865d0b461c82125d30d0e4e092c0ee814b02d609345a28b5b15a62a341fd85bb07c207e43b99053209e1f5c10788eb07023a82126c3e9100e32547508c39186e38ec1bc8eb30dca2ed4755424b849a0c2c0c3819b0342092c64a891d168a2d6c56983fb0b76083c3c287870f22215c47586cb06ee310c6228cd9050a078c696835504be3a22142c07903a20a141b58e890dd609847694285845e0d5c8dd8284992b0924403424b87d23a8461b8dd3049632526e9cea103a242ec6e9836a849b3774403824d049230da6eecb4516ae2d6c5698dd58b720fec40c819319f509361f4824d100e09247508c391c760de475986e51d5607745dac2771baa3a12403cae91712185e1fb9194849b0fa430b880702be2ed40d8806b049a325611a82ad07a62eac1348c38900f0fa41b483650dd60ab41e98c39188a09ac62f4617866606c4032806b049609367508c951bb9092e0f18355046b08d413a82691d0908d6694825d1a4d077e0ef826b04d234da0efceab050234a2012c30b004a4c340ef8727168a2e241fc884c83bf08d45828b57123a2464986872716b61b340ef8edb0dbe32dc84a41df923a246484a8cb703be1bac36f826b1e2908d61f481ef049230e4839930d160a1c9c0ef90950c1a180c4bb896d0dba1b3475941df9d4208dc6e98cb6804b0a6419c8101100e28d45a2807b072a34b475080990f1a0934125845f21f201941998091237a009411b803f1d123b2c2288617046a077c766523587c248d40fc480783de0fa44039295149201ec6948bab1a5a097469382ad1a6a0f4c0e283551a254a561248d291d4209d474290bb85763ab2426c683104713cc426905b0d3e16bc1d2882320be1e7485d4dd5855a32161aa83d290b30fc41bb82dd10b1201e1f4810108321e340328091100e08dc01d81ff06d61ad46ea8aa107c2471c4248747190937561248ea11ba73a1413b86eb1d5534266848dd30502375287cc3e900ca43e404852759f0a357c13a8f36a12b173410c909520bd49be13b8e84a1f308dc87c5263872a3a82929c249072a354291bc4f920f9488e1f08be487131ecc1c4482b80720b123b1c1190d421d8c41552138d961c5a8f9c401083147be0388f4e99b30fa41e98cd902de44328efc3d300d643928c4c28d05fe420406a867923124e028edd2b323321c723b7c7eb0edd46fe18291a505fd469e0338526a33709449858071042941468288bcaa32b1a0c6079189a0a24c128bad323023545c66b78c051ef145962db8bcaa27f06241c35105a5664412896c5bb21c144ae8d48556a213466484e825100e2156a882d09d26161382880cd4d04c2369a87dc18d0d9a0e2287cc03b06c943b686581aca1c701ec03f8a50a1970ccc0a08364a18b0ccc1b350bb81aa0ba285bc0991a7942ce1df83332143) (q (ReplayFast.packedGroup 6 0xece0a883d903ce0ecc1a4463787c218daa18c187031a08642e48b9ca85f0edc16546b18d62143c19b53fb86420ff49fd434b865a0d2a8d7c589235d4bc61fa92f1071946ce37c91b30df550b600c800b019550ae00c80ca8fa7414c82787d2a4db1aec0aa926ca7b30e4c1a44639862e18e26eec5b727b1320654683d915a6377483f85c516a6142452a8773190150a622884a8a84f055455753f9a38e1b2c9fc542587b61c2283fd3f320fe4b2a956c3ff2559508e01c80caa84317d4349541f831a44621e6c3cd0f6d50761f2841aa837062c0e554198b722e72a0bc0d305f220eaa0ac7af0f6e0e0c143824705fd0dee1fb802506f62d82a09c6410c2150468278bca992f4b5c64b935a87671ea41d9540fa7422d141fa8b5aa81b1c9c38f540b87e61ebc8298383041a091c06a82fea7db1abc9f642fb85122d12053c2fb014d44661fa86cd22322062a04c2c5280f18949fe5405851a41c4a01c2c72803010c9ffc61f04854ff601e8242a7f70a3491188510f021f4a91ac6831fd50bae03d815124690b9e17583ab05cd4fe635a86f4a7ef190c60e53f58d861bea9f9c3d902ae07e23e9c3fb0fa54fc65e19343144d4e4601d817a8c6f18dc9634bef87e62fba9c7c0af271e4d0a647c02516c22a8458f8c8f04624e42729c04b1ca54fbe0c985b9070e4ad410753ed80160cda9f5c7a90f054fa69f48b61072e29229f4c395072228fa20bc3fd0642105a9e4c8490e8e2f0a9ccc00b002602429c5c6c30c2147d61f091f50b314dae9b58ed28d1b042c69546878d0e1a328ebcce523ae03329c0c4e708a214129bac66309cd4bd603d8a1aa277001c0be50cb86d2011c1b34ce58022001c0664c778b760fec1074bf387f61f5a2c8c3fb27010096672821b004910160b5921125f500961cd802481ef130491d90dc804b3394012840507c61c82012c591004a03dc5748a1b072a0bbe2fb8ed481ef16440128bf301ee4e6452440f78b2233941f183fd082a03dc52f8189072a01ec71f8d2d1daa095c8654297872a38fa07bc3e319ca0ff420c80250b2210545f983df052e37c433c913b02ea03dc1aa822d02c605d4672802502020bbc07d9399114d0bbe1e38309109e0bbc10285890b1a3362177c3c7061207f463b8643227103de0128bf319ca07b4185810125ea0bbc07b83d30b1e306297ac1ed02024bd410285890b1a33641438814a5eb033414980a507a6165c66c513b804a339408081ff17b244ec2c4858d24220f1c66c91212776010c37591389be34c146dfcbe510a133669ba830897e72fcc58f4297804a040406782970bee36e25f9c101144e4f2466c4bdd8bee3c7a2c8cbdd25f602b4836858d0b12162c0b583eb19ca00941fe8415061617dc6df859117e62b126dfcb3117e70f7c3848beb1daa211c13b938a8b2307740c383fb0b76083c3c0878720aa215c47593050d9616445f9881921ba2c7a5f9d0dd1659164633c855503c6164441984e297bb00946f88dbf17e60fcc2dd92f5030e083c3c090530f0e1dd482a885711d61b2c9f4802507c23d445ee836b03c6487c37b52f5804a04049f588eb10321b2c9f6855b03c20774228806925e94fb65598be716594fae0128851209e1dd40ee8f5127d34f9453f4f5187c23d429f3c45122552fce5f98b30a7cb20fc86e512b8b8a44aa9f1c18d03122bea9f0c67901aa0c0a9efd3d3107d4f7625991228e47171c39153dba56a0e0a9ecc6cd0e2d4f5e344868f0c214f4e82793d30cf24c129e9c3f303d2414c827938106fe03549e987b6a7ab057c1b453d3850e0c129e8d36300e20bfa1bfc3f50b7623ac1bf820ea6c74d8c18253cfa1c6349e69b8d2904c2349a9e6c07b14690a5e05980b114fd029e0538296a79701ec50553c980f6289a9e1c07b14914f063c680651a1933961cd8ce4a767143c2d250a18b9a41bc85053b18f061dc40e54ce599ca1c9c9d9539987be1c2442387e50ec220fc829831d016613cc40a84bd0bee046c1d5857f1daa06ec1074ce599ca4e641ff83eb276210529dad12103fd4e7e36385ab276948469e0921106c94e6601293992786374c1449395061e0f7c9e48aff273e466a9e4c3df05120c3c341837d23354f1642a8bcaa7872d6c569802527320f7c6728ddd0b8a4f149e193c797ca1e029e2d06d0e12162c52a883ea7872b4c5ad8a35225a2d129d6d0dd22624eb29e0c3650c520da29dfc5f71d814ef6365855ea167173485953bb87d605d41b5804303fd4ee61ef82a7276f44c438553b582f241729d9c09b276304040128328a7334e6458553ad81660a920e4c7830ee207222c1c571086614742c184b897eb303c5fa8b88a7470a249d1462f81ae18ba1bec3f90f3a0df2672c3e3275a33929d7c06b034d0a8614482a0a75b1004390539b85120c3c9cd53ab87e21eda9d4c401273b1c9c9864ce582020094672939d07fe0f8c9c953a787fe417a9d2c3ff10714e8e1ef8bb122622f6a9d0c3f107f22e2241cc0d510714e7e829837b181e2e229cec02527320c5c6f8939d0c2e2ada9cec289273702bc9a187790f3220229cccb310c2e2b126dfcdbf163d4e5e13b8f72a72b0fdc1fc8afe9a7f354469f82771ab14e4e1948414a72302bc9c7c77927171e6415253898ee60fe48298c0ea70f077c6968ea104da3b4a9a4c7e10ec212f408b84ad2691) (ReplayFast.packedGroup 6 0x27ec9c089e5065a4f049c7898b24b24eba9c7c32d02a24e3c16e825f28894f0602789e513f6273c18a86830492377416e89f713160e7c8848f6aa703013c4fd89b1133e276c4f2938106422704118938f13164ebe4ed89c10e0b08c41cf8704a71f0cb41ec8151225a4fac1a45381809e276c4f2832d13f6273c12482dd26db262c4e789e517eb0e7c5fa42dd87f6062416e533f8d060f646f85335809e276c99a933b8722279299ac5cd0436013c4fd89db07fe273c18a868307f22794196824921c54bd61ec87b725da20fc1a190e8814f029ca1a4dbf9b7e2f2a36bc5cd07fe1b5a16ed3db2259083682987af0f6e083416e83828e6f1a0c2dd81e9065a0fd41888737051221443c0879f0e2e083c1c082e4a42f18848f9d33b0cd92466196873685d744dc91681fe809f0bac20085cb0e3e013c1cf82eb12320c1c1b78c8f989e393a62ecb3b15a62d146478b56989f31746274dd387b64a1a125c5ab0409013e175804f07ce47ca049c0630496024a6d9d21907a5342611d93ae85f70bec58f4c5da7c6317248cc9191a11306e2d5852c97db0a2490b491d82d207fa48cc2eb009e0f9c9ae839b014f1a141f3935d080e173c10c91bb1076034c0f686fd24320f4c05382bd03fe0c1c85f404f863e013c76448f19b6634ac0818dda8da71004a0e462d99de4fb4121437b807a024211dc019002603fa0f5c25d1d1d056626d84d10945013e1bd82eb08020c840f59335009e0ab499f822708020c1c1cf81ab071e009436586d30dd2247412683e50802009437e8101047618ac0ac8dd3094e12ac158c5cb099606120acd39901220cdc0bd806907a6056460d404f85d6100499f82eb06f60c84200933523b60e7c1c781eb060e0f9401286fd0d961b4c37186e9123a013c08082b128660932158c6fd049a23c448c404f809e349c9e5807b07c22fb2027c02502024db431682b12732013c97a536d8202026424e84f318414bd619b83d2923b23d4498891d128a25b41fb92f483d70bac200830706f60c841f286fd020207bc34280d30b9e0d1499a86e9073e20ec8dd821909a2136c0d681eb00160f4c04882ad09524f3a99ac2eb06f60f948f952f5865a4fba90cc1470d5f1abc19b511785124862649c1870425323e196844f87e64fba1bdc2eb02020dec04d909f06510dee1cf82eb089e427c1bd4c1584623b549738e8886f70c7c01282eb08020404194841b0b960f5438f9199182a2c5454b8b3b15be0a249a1837b0ee530560808329063e445c60a8c8e889f0bac20085cf043246ec41d80d30d0a00942278c93282e026c18386e9035a43bc005823c99270bac41d80d3089e0c7c01286850d960404194809b071e324c6478c151675324e18f8c8f065a445c1f88249070a324c3d887750e6e4fc453f5117951a46545854ddd87ea1b346ee9117070949161ec9244a52b0944602807103b14a3e0f381e914dd3f567ea824926d948d631086c8a1c7086482f818701aa0e0c94282e6a0cb05ac9b392fa998341941734c758d8e4a3a5fac249246a4acc7c249059cc241ea426c1a100c60782385c5c918e918be0c4940a85d74a5417583e7109a438c57f831f004a2ddc1ed8905174249645cd8b5b171250dc35d862f065a0e4438580ad108a07fc3d49380920b213494a82eb07ce07b4871831f004a2ddc0808a5f00f60e5c5fa828d06420ff46608d6f07a60cac9368b9b120a4d940484bf594be2bfc5ad9395004a2ddc1cb8b8917ea0cb40c4824927b54a56012884d16ee2cc41189447109a02cc59842eb909a2adc8718aff004a2ddc8ca8b3105d60e7c0128b7724b22d6c5c480d707224cd2175c84d004a2ddc55b90e315fe297c1cb82eb03122e228cac31f04624e3a871d0e3109a0c7c0128b7702020f948ca943526ba0f6c5f58f1f05763a741cf82792529465642683ff21c60f9420c838f156e00945bb83ff073e297c5c4943105d5438e8718101286a45c610d8328a1c700944268b77166208c418f938f156d21365ee884d21c6009456f83fb232a496459d50e3909a2f741f28c8124b2009451f807b063e2cec3418b61049245c475a8d3d23ba3c8a482c5ab07da031c4824dd3820202648718d3c99030ffc950484d97ba0f944269259073e4d7476e83911ba521365ee925910992ed603890ae909b0c7c6408bdd07ca040442692f51a7a3f4c6028dd3281e019475a8bb51c9e09240c48ad2a5eb4bd430b93cc909b0f9408083ff252a4f34a07884c99032f7492c93c1278632046e98d3d0492301475a53c187fe04049e18d3d180a4f0475a94491b794f0e9e693c30d06092479192b31d694a561ff8d3d252a3f4aa26c3ff0f19512e1fa8ddc8eaf035c3ab4c0f87f2303aa24c0b1151a0924550542782a2509a650c39119414c6e1188e9c9fd34c6c20c47059fd24b9c7a6429d87ae0a741a1833b0e09511e6de91371d3951161fa85bb031207223d5c7ab050e1e6415141c98392083aa21c2311d0d5106341876585121d92a1fc0d5210950f602382c494ab171452a543b8daa14342aa54399ad235ac2378d64a6e3332c9b880228a430554290543787e60fec5c4473785120f5c39b543587ce016a89fc32d072644fa9c0c14b069942162e2938109c52fb651a8a1b210a296a478d07311e2035c5f654338036005407f438787260e1a927c3f1249d))))) (q (q (q (ReplayFast.packedGroup 6 0x34ac75f826d1d3d300e23f8ff4930b300c4c24d4f98f6413232ec65d1a9d4cd611582c6a62f15cc2b6898698bb0fac63d8cf318b9438e28790e2a6132ef497bc77d10964372976d0dd13454b4685e843f0e66189c1b552b99aa211021c6c3f525720e326bcc3fd213935664bd856f13591af62d986bc9aa30fac0ba8c43808a07fa608c11318211976621865d04ce09f46a8465d988635641318d7886670ccc1e583350cb94b361f58cf306d20d9c1138c7aa32f465c2aa526b87ee0aaa8c2c0b114c1059e1998166a1d3189490e50e386664612854c5f526dd423e4e38bef13993d0685e8f409fab1a34084810d1a653d1e9b58e889e8314b41b1852a9e63002400380fe97f7172c5fd840723160862605c3e918153cae01c81349b6b403c81184731b2d35061f4926a9a0f45f426e4c558076315404b41058212041468341079a82041c6da81031a65041e083810b1a0d376e0348d61807a02526a3d0a9041d35066ef8dab0222342a346cddb0d1a3aea155c5b50556083a673c03d19cd2ff61ac8bfc9a7f351c6b08d4104c209e469f4d619a8e0a041358d3e9a8335041368f2a9a8f351c6b0825d04ea34fa6b0cf7f04be35e26a3cf471e6209a46a34113822636d40878d328227044c08a8d0698233aec6088d2a9a9f35847b58f730502353a6b0cf411ad609ac6b04f4184da09a47d4454f8a9e1352757c25d1d0d36ce28491230986155a64bc3eb03da30968398c2507a5323e16d82d71d5d0e161f8838498bb081c011858b029130562cd84e698131fbc2ee4c038ade27a227bc57300fa13dc2454bf58b6215123d8c01118111e162d58bac8ecb4fcc8b38bee8e7f03c49aa47058026001c0c1420d87ee07a410646bf8d7e4e2a2bad2cd25ad0bee078883a85bb02e464b421d85ba427c2e5821d05f615d458a873f0e0a2a5a2bac4010ae91cfe84f8b3b0b96061433c8b610dae2b7c1fb8249089e1e7c8478289062a02e440442fb85ba427c2e5821d08020bec84d83270e0b17dc20086d7060e4c440d58c4f1d050bee16e909f0802172c10e857505ba427c2e5821d0dae4a3c20083070e0a0e7c04d841906160f5439f876507222a8417d8b45163e0fdc11890e88ecb427c2e5871f0d960c1c62e909f23b63a841248c15163d1cfe5628ad315d208c4144832d07e24bb2382c1ab191d15d61f2873e889f0c342ba421d809e273c18a89db08021c7c36581850cf21bf44f28391065a0fc412483850f6a1e8c17282e7050e0a2406a89c107ca08744d8832d089e0c1c4fb421d83de36cc10e42dd809e0b741f3876516ee276c36b8adf24b60fec2dd8b3b16c21c141938fd48e0b2cec5b08b77162a1c143d193c48ecb0b741f3804f0f0a27ec36b8aff24b607a45ad83f70eca2d6c5c4832d062a2cc411883d705124bb23c2c2dd07ce013c3c2876524b22794196839107ea273c3418315049237744fb85c50f6226c42dd92f7070606249b647b187fe438a3c2c2dd07ce1ec436b925b05d6503c968809b071e3d042dd8785062a2fd418a8c029e832b1418d8f40a5a30f9c175925b06163d040f485bb0f0a300c5fa839105f62c7c11883d7067b0a8c19e92ec97eb2fd49684c03a7d2300a3c2cb0b04621e12601c5bb03d24b441968c030492289c0c4838325ef1ecc4298bcaa5a30bec58f823107ae0a8c966d4110f253d065628ad315d208c41eb870505124c5a3d8c7b105b9300e1fa831b07ae51023d8c04f138208c41f382eb0f0b17dc7b34765818a0c9c0ff909b07820b141d9c2cb008e4a7216ed3350dae0ecc5bb8adf152e50dc97b929307661d9458a93350dae2ddc5b08adf286e16ec9f48a3f225a1e1c42b82dd167603cc96890da85bb44b43c287a30d060c541248c0305b91d9699a86d707662ddc54b8adf286e4bdc3b29293147d1d961d98a9707ba4cd436b8b7716c22b7c89687810eea4d6a382c31b0d064c222bac28905c90ece99a86d70aea1c1455b8aff171250dc1c883b30f621d949498a5e8ecb0cb40c4876507051ec6123824916b60ff4966476582a20f6466d87b087674a4c598823117120cb41c886d715fe50dc55b83d9251e0ecc52f83fd01e605440c48349282a1e92382c57525261c14505876515420cb41c88575266a49b4a0f8aaf156617142848f4107fa03cc14682ff26c61fdc03885569e832a847ea8a8c8ecb1c142ba8f4114fd1c162ba92930e0a15d499a86d727d21d9492c933f1fab0c547ea533f95a64e3c51a4fd58d063f523b2cae9267e4fec5a247058aea4a4c2ba93350dae4fa43828f4127962b12382cf41163d0ece1d9831506362c2a2bad3350dae4a3c1858327064a503c2ba8ab716622d6c5c483d904620a2419692ec8aeb4cd436b830b064e0c94a07928f0e0a2a8453f8a8d0aea0f5c3b24705a66a1b5c1858327064a0ecc9c08b4516160e443825381a66a1b5c1858327064a0ecca0792f5163e0e445fa43b3a81e4fa49c08ab71662297c5ad8b8904620a2419683b2a7034e045378aa114fe1cdc54653cba71e289a9c0d381267e28d49c78b44a5ef0c2c1938325162a2cec97ac68307ba4bda874cce325ea0cf63cc833d108e43a298bd31705454f0e0b881e29e8308c418d8f40a7032b14569933b84620a245e95335809e276c99a933b27014f0683d88470f324ebe05c82a4a703013c4d889db133e) (ReplayFast.packedGroup 6 0x10a400e866d0b5a032c2898ee71dea378c7898db900ba184c31880330e5d1d8e43783bb119e13bc2158429094a128c3298079085617b48d5867901aa312c42f831f0ec5312e09180f31d760c5445b43bb90de18242fd842b0852312c1dd8c510b5219b42528ee71dfe12dc2798db910be04748d54c519896439a1ddc3bb22362302625c4fd077621bc66f88c10b5210b42178c4b0b7e1692625c6090bf619b463143bb885610a46258c5107763592628c42b18a2119464e8c5e9acb3594718842b193a517a718c42d085e177c2f085a49acb312c2158ef908c63c42625cc4b085610a476f84691dc521be437842b085232746b28edf1dca11bc7714d6590de35942328e17993a18242fd866d1e253596437842b193a3bcc23d8ef0993b117c62dc6030bf6196a44fd469104d21de40685dc8be30fdc2f84873a57a4a6a437c86f1aca4e3c43b8c9d10e6258c83f94651f96227c4b181f5085600840078429094a023c453817d02a638c244fc87710e632744b1907f1f9613fc43748739aca21bc43985031df6316c64e81f50042003c4378873085610a428184a5011e05f49c78d65002e519444f85e52222385c2de81b90352390a62dcc9d03ea0084007886f10e610ac2148503094a023c0be84a3271e3594a339465113e17ac70b81c50de23b3a439cc9d271e359462d946728ca21caa33cefb0bc23c4262dd38f28ce519462d8c590b7e41baa33cc9d10e718dc4394c9d993a21dca338d6510de18242fd84ff0cda3bfa676c42b085e33b24afc42b085e257c676896890ef25446b2886f0bb616cc2d885b50b5e10ac217947128da21dc2aa86d9110318dc44048778c6e21daa36c4ff28d951c6215842f11de33b447c538f9aca21bc625947309fe519c1f094510e1215fc95e4c4ba8e24e3c21485df0bc2312c624906ea8e73594a38c4291dc151b6215842d0b9a51b2a37c7770fda147aa36c0f109bd51ae1f1841a9acb18242fd866d28de3592a33c63710f53f2e43d8025126135962148ee692a3488c406486f9aca2554a36886f09e235944aa842b085e3f2c2ed85af0b6216cc4a88ced12b13f2e214880d0eea41547e58827238e052c35a8531129a51aca33546d9aca25541f0946d28a151be25b8cf0a8db16d42d988e505f62562a35c77520aa209c28d91c69acb32744a686090bf610a43368f0928ca3b9a64ec429085e169c6b2852d0d6a052c64e4d65885210bc6b254698efa212c94d546788523b8a678ccf12535519628a851719394e3e2148eec9f9741543ba8429238e209c35a814b0a3214c44a64807900e4e3a72ecfcb0a8639728c3c12b1a190c16330866506093f8603391869c6738cc0e08fe0a7033af469a81091bc135ae9c08d6aa8c70f9c49e545fa8be3c1c77d846b1de13906a318e410a7e3bdaa31c53d0a76393270ecee91c2a145470e4ee98a32145c77454619e0e3af413e8ed0a8bf517c77e846f1ddd517e24084691de5517624f861d1005508633094210cd94a3618a928ca8b7071c62d5201a402318a74bc0651d2d516634982f909bd515e61c826b1889504e0df8738a2d745ac5db5385a7320602900c701270947de02391f68c9b193436e5121808e480208fc7010dfe10aca09404380860ae408f9120a8ab1b6c2aa4d6180ce3582a29c17d261a060aa28c4ef00a9513e1f381fe86ab0d540a14e859a4e09e41368e84a8931a0c27245f189f617c2a23c3df00a94e76203939ca81b1004a0654458b860ffc10c47c780ca00ec3e35275a81e18fc32d4d4da4ea09a412e8d4c8aef06f429e8576983f0ae460f51078c76441aa20c6e50dd23b727a5ce891d42097c6964f439e963d0c28a8f44a867488c4284d7d8ac21d626b8cd710a2a35f26b2c5a70a55358e6b184631ac950c62da85db219e23aaa0fc3e7049550769ae809b07ca0ca2a0ad4151a9235ec12e8d5aa82b505413a82691e6550567a4825f1f01504613d82751e7d1a2e2d9868aa81f1b9430c8f1ea81704bc04d513b802644ea9f8d15303c51c2e1ff870aa7df06241f982aaa7db169c82e53598012001c04693c2a3234d6433687012321459e4139167041d4fae5e191670ea94fa6196941ea7c713f487352cfa5961aec96753cf80da430a109c3fb042547168e284e0a7034e0423f84731f65482612982510bea48229e6c23d047e001c2fa8526a65f16ac9974c0d87e6303266ac3e726b92f260b08cd48d130f945e442958d120a52398c3fb0e611eb618a87aca69716ec9a5529f87da4a7a7c8c27304b63e42868c5b321a21762683c5c51a0d4f2e6c284771b3931e60b986c718f24262016c02d0bb14f169e289510ac2253284cc39d21314f162b3856d12bd438e0af90e29acf359c12f8f6e900f201c7bd82651ae1201e13d8806a71f358c7b682691f494e2e2d985b50b622bf298bc62717fd423e2d985b5136536ae84789a49a8f17142734cbf81ae32fa60ac5c50aad164e2c98c149a1701cc22e48f19a8e176a082c8f1020a342c0878daaa38b138c22e4985a62e26127ead1c50aa91a363468fd51a1604546ef53819f6e119c7de4d6b9ad6358c2328d64a6df0f740fc468b8d16176a9b6c3bf076a0d9a9b5c16b03c545f68be84e6a6b7006400580cca6ab05140be4d5584b609c46aa5335844e4cd23e7c5970b421372285c3e30f9d059e2858166a67f)) (q (ReplayFast.packedGroup 6 0x165c21682c306ae316a4a6d20112a90b0e62d84a10c1217ec33782c322ee25324aacc8318fa1454646494da402321c5e2825f194d0b0e1de83c50586165c2c78e5c8243003c00e8121019922ce1e788b2928b3a3c6aa8d6692833dac1308fa892730e6404d49318b661c3a496c3f509c9244e1f292ac91eb12dc6dc48e5864e23561f292669167480416348af811e04da16ec3dd05b922062d985b511f1218e1f392fd0de2496a3b1c3211895133e2e383bb06ba19e430486030d26218c44084ef03da17ec3368eff1e3e318c26787629103086c47048638c12180c2e3869304360eec1ae867911c222cc27786090c061a4c10d867910c6220446a48638b6613942ed83a107f620344318bf7115d23861dd835d11e2256447283fb09de1392459c6030c12171c34980f3002e003c00e84ff116604d4068828d07fa4d8a459c6030c12171c192869291470f9c20a45c787760d740d4c1a9080e173c2e38218912f070470545c7821e171c0108017035922264058a4e8ec7184c8374757a88e22ca0d4c017021e00843938401060e06a43ab888911c21d8c72747578e4e427c2008307021e225c47a83f30ead225e45188971217064c72748f58b6a172ca0686cb0e4e100418388f50f06414c3d9880b1182242c2b485d89217250489f892c91eb43843aa8940914f100445348b790de22da467c86f115d229e393931090f742d4406475787ee244a397c3f70ead18363638be8810315c404081ce86bb0d7430486030bf6183443788cf0e5e0f6c1ef89311f96242c06283270cda386c1adc35b1ca11cbe30485fb0e5e19b43848f1f107e1c9c827842b085a25dc4a2881912da1b5c2e2934b11e91cbe43d804f1f960ce443788cf03da0d7430485fb0856008400b800f085a19b470d8c63021e06042d5912312da1cbc78486df035a3902412d29b20f24c123c5c28906222f4a1aec35d002e043c3c5800f01210d761ae8825119d0d763c589390296043c453896302aa24c41f5842b002e10b45ec81ff0b12461c1ae4939829624e23c5c10f114e052c215842911e225542538825119e24e44b1815512621e2c30485fb085219b46c485171b3d24e6214842f18351e2e08788a703862094467842f0f16258c49c86090bf610a433690390a363ffa49cc10f114e070c0a586090bf61bbc3368e32904b043c453814b085220940a885310d8e24c2493c40726a5248e2338d36921f023c0f148c787fe4ba2460c39b25e5217e84885dc904b258c0a988a68e5b0fe486844a59a7a097c75a410f821e0ce41dd86030bf6005c007860d085210bc1cf8243094a21bc467932f12c61b2435d8ed91d3209bc12e82311d8a3ac4487832121611296087839f094a1004393931108320f942fd800f0672090c4378e9d046222ca252c72d021e0f6c41288bb0b6621bc02a842b085213a4252808f09f6217a45dc86f11a920962fd810f06720e7c3068429085e4cbc364882512d21aec76c83911291209608787d787b61e3e2d994508e5b0e7c0878339077623c42fd860d12aa1e3c5d0894d0d921aec76c8f0d278a171c58289591272239439687d7107e4b2a3c7c8f11181043e478810f118223c40878923174205ac4a686090bf610a43368ee7104a3c22087c86f073e3d2c3c788bb073e182430185fb002e231c86690b10cda13bc77f8ed51d5a13fc08784a104d63c4a463c86f0c1217ec0078429048231e433788c71dce3c2476a8f1f1d2a145413b8f1b0dd63c4a3c7c86f22b217ec3068429085e4cbc83286c9124e18242fd84290cda3b9c3c78f08a0cb0e7c836816b0c26078c9889293011e0efc1fe906506513d2e1dd893121ee233a11ac2351e9545661f383e31175446e4069111a0aa4b2a87bc339077623c44aa8fcb011e4daa867c80b1f2f13c42ed4ef9a19e175272ec6090bf610b4217866d18c2340c2d24e4989a217aa680c0b31b7132f667c8d010d2e32f2460c86f118138c67208e449c2f09cc12d8f969acb39747dd4ced8b7a155a66fc3ff241532761cc850a98a30f041624c4b87fa43da478c8f1189611bc70b4c4b8852312c2158ede989723c4231847b08563274779495f8b52179a478c5fb08be180c32d84291dc623c42328f0691e310ac77848ef9f6a119c7dd472f8042003c214842f0e5e06023b1c189031a23ba397c52b0b5605ea2e3c5c719d91c662da83f311e1184e30485fb0c2619b41dd87190ec616ac2c485fb0c1a1b2436f83391f963c24217842b0aaa10a4397856f0ac2228c0b58ee7104b145c70d472f88561cbc77a47638c1217ec309866d0ec51e3e28a8f1a8ec73c242d58589077610ac2148ee71dea3c6c28a89630e5e1b2c3b185b10b66257a3b1ca4f28a2202c1d0904f0e261c9c4b4472f885610bc2aa93731e391c6630485fb0cda1624301842b0042005c214842f09fe17b48d5946d01e612942518693011e1c642aa86f103523c2478e8ed50f1e3922309c76309fe184c43783bb119e13bc087c86f10be4de4329845f0c1217ec215800f0852007433680cb1dce3bd47848db91a7200cc081810f1bc63b043519177104a3ab482a806122b21c0a309c3bb08be182430185fb0856003c21484a109fe1cbc0ac866d0b5a443c2898ee71dea3c4c6dc8f190c2600cc34b84391d821f148d890f100c23ab2397c45f077618242fd842b001e) (q (ReplayFast.packedGroup 6 0x331611482271d5e3a7a1c3c32d070d32f605980b1150132b62da9450994f1fdc3e74ca38232326e40b85da992f00944f64c8f8fa6202a065c011000e032a646c60d217a4262641d2510d9131f60c58569055531ee07891d898e7100c077821498d344ac27081870cf233ea62fd2d3101931561f385a9244a31548264c5d8b9a22ee82f91bb1175006600c801316bd316e2b4875898ab51146058ba2989716cc3a092ca987f114460a4c35873a07724b2c5c10e52100438f452b8a5e4dfc29549298a124512483c4fd0bd5239e9d8820e900316a4981469186f20dd47bb42f99cc60ddc72a42f78c7a182c17b85fd1c1e0034400822b002a08b461a82f907a61bf42cb85a128b10be61f2800d002a18f430582f70bfa383c0488801003e027ca2e83290d220be420783e707c6447c8d491ab043a086c48386cb0dc214aca2981dd030e239c70e8f0891cf25948a388e6920f003400a8095003e089c21c80010362241c7208f08920f241c1188928986b4e0c06e4c258b96437a17bc2f708021a4a60dc08d0112008a21cd1a9228900ce019843898170284020800e97ef417c5f8c3b504092fa633086470c211aa635485250d912f967818de7021634ea002c827000a16625e9c5070b62151a1e5c3cb077a48041b286c885eb192417a400f801e41825dcc00f28c51c2e007870a9767003c9ac4baf801e353a5afc00f259925de0078c0a92e3003c679496d801e31724b4c00f278525360078c249293003c64b493d801e315249ac00f18f51afe00786be923f003c9b84917801e33aa2a0c00f0a81245600793d68d0f003c343424d801e093247cc00f19c12386007909491b7003c85940fb801e03ea467c00f19950d7e007835e9177003c49e429f801e0a7a45bc00f26ad05c600781709157003c853488f801e4b0a0adc00f02b520be007910c8c23003c3084023801e008a016c5b30059180e28392ce8bf700fc2204343868617ec301827718891d5e2d9883f1092413c3f787150d2a176a391c82f1e390d0e2fd8c7318be1bac391860306863112391cc5f0eae2d441e58c5f18e61c8c3ab85fb0dd645e490083bd06ce1c042c786fd0b3a14ac4478b6516e22d7c1fa88810c3219bc3958b6f09ea16cc9468321166d223e4a6888f11561454669825d195922ae664825d1945223e662825d193522069008ccd190e0974653475798be17ec3ab888117e22f12440d201175e2ee412e8bb28eaf17ec9008c3504ea3112391c5fb078a0ef420a4343868631a233acaab16d641fc5c74613a0fe2bb22fdc5fb0c2648041398c348c2730fc2098c728c1f048c86b45fb8bf6317a304d201079e0ef433a4603a40230d22fdc6f118e5171e284852a89bb100439144cf878e0ee41b2442fa81e196a216c231054910ae00780c122650eee71f8d2d036a384a1aec00b2295043e8128dc7096e3ffa066cb2b0ade28a2010d33f004234dc1328eaa804309fc1338d28803b4d2c40540178fda1f8a007c0cd001e0c9c1dd835d099e005c2e38881003a1f3c087802086af035421740218eae0082087c0cd021e003c19386090bf60314336839f1ca1043e1ab83bb06ba005c2e388810bb6202c827800f019a133c08788f9179649fc46d410f86ae0eec1ae80170b8e22042ed880b209e414c267842b085a137408783f71796083c10888ab031603546a3897089bb0d5c1dd835d002e171c44085db1016414c0668731115643844a4410fa0a610ac216891f111e0fec9a587550b8a245a010c8cf117622dc8288590802f1b5c007c02107760d7427785c7110213742ed880b101a413c82a94250c1e0e6c30485fb09ba19b40878603002e003c04890b11d5a3b541348d388c1f0eec470835c89bb03342678603002e149c3e740218776133c215842d0b9a137428283ff03de183c30485fb0042003c3368f1f18c6184c85049118b66176c272880d07422f9247fc321058923c618f807b023123864888935106b16cc5e5425587f2512200ec0cd099e180c00e83fd06420a34611401d8042005c007801d04a91f3e1fe832121011d5e06a84cf116e10be6478df28853031416242c383121c620d4c5b31f2d033606687568243048479f8f4904f63522090c1211af609c47d54121a82209bc6b640cd8c1217ec33782c307ce043c0108017001e007409081a9019a2454a27818107360ca41798241012250520d4c6090bf619bc161810f0f9e008400b800f003a04bc192812d04820954a27941507360602090c3bb06ba06a43e784e9099e10ac21681210a0a1b5c21484e701e62382214c35d0b5e23c2090c3e70f9e048427f891482430b0c1f3810f0f9e008400b800f003a0484a2781810736142c20a83ff27190b0e3e789690b564224095812d03da0b0c8378429085e23fc29593790dde20d247fc3bb06ba16bc3e784e911e3176c406905511e223fa4b4c5ab07ce007460c49599a1e097c13c8f9e894b129474e49419e522504137827304b63dfa4a0c94104ba4e5a3abc5c70f9e13a41dd835d117616cc3ab486f9fd2026a3abc86f0ead2456267842b003a216460c48e191e223844ac86831229258e6a68edc8e3b100438e495581e60c0a47fd0dd11fd1f3e30485fb0ce23bfc1abc3bb09de0d72161c4cf08561f3c30485fb0cde0b0c90084cf197a321c67c8d03082609dc66642c3899e) (ReplayFast.packedGroup 6 0x3c9a036c06d0897190c8e98f1c80db01b477b807522c505ce792810d8dd63c9a036d1791a76015c22f8edb00523bac787844b0fa2425c5dd82751e4a481c74d4061896e36ea014c0291a7601845a88f1480c3018474d80291a7605cc24e8f030d363b1c1308fd71d6501860b980291a761274781869b021900a601484911e2a018474d91f91db601b472691c309b309a4759406d8052124478a8f0f00c23a6c8fc8edb038e01e40c381e104d23acc8b1806d09b209c613d8ec680c320dc2488f151e1e00ac8e18e4d037a09c476391770af60182248c49104f23a6a248c02902e63c3c1368eb309223bdc318845f0c5615748fb866900e23b6c28994131c991c8e03c84a8892301d4248455d8aba09fc763455d80520124635828104f23b6c7a58e9a892305cc2478f031f9605cc2478f031e9e1a6c7634173805205cc76d84911d3609e41308d3b1fc23aca248c62b23ed05ce0148049050209dc1358d3b1d363acc7cf862b23fa05cc12143539e4204bc248410d9d8e012c64c8f1c805300a478a83531a76043477b87f704da3aca294c2791a75124634a8f02821b0d4c69d80291e2a04341408eda821b00a478a86311c3e3c3c1a98d3b090e04347638c6b04f23a6c02591ff1e4a14643ea826d1c9a3acc0388f4a86a70d4c74d80291e2a043476382611d66477479086950e463c0a1a9c10d049f3fa4763410d821a379c0148f150d363c0c34b9060821b043474d802904e63c52086c10d1a76093c03387f70a4e3bdc3248f21217a117c29481e59b76079478e424f80523c541338eb2821b00a413f8f148053124476380291dee157469d9095021900a62488ec700523c0c24d8b51217a34ec086c2711d3500a61a98de700ba1244763861d1c3e043412788030892117c24f8d3b1e1e00a413281c31d66020c3a590f10896206e8e18e40849f0d4c274824e892312445a88d3a89233c3c1a98e1f0052070c5bd80619bce1874030917b0936200c40d8dbb1e423bdc23891d480c3379c03c8f0317ca120c248805101061d2c878806123a23acc8af8f2096f7387c78781c300520d4c6f3805100f22dec726807300e23bdc759847117822f948b04bc18c3a45ec24d88031b7647547904b7b9c3e3c3c0e1802906a601e40c381db1e1e136474d857b106f097c759457b9bce014403c864300ea2f0477b8e4117ca11c441b44d9800e01e47878de7183e36ec08184d900ee156c720864313122f0409943538af6001c031806d1a763acc8328e9b04ca0d4a2bdcb7b1d36458c759804b0af634ec84083539d8e456c9ff8c6b04d23b6c2048352a12b012c26c508196f63a6c2bd8d3b22c60994759457ba2c63acc025849f0af6025c7ad8ec7073a098c76d4b7ba0ca3acc84091771d8e42541388b7b1a7542568bb8ec7093e09c469d508181e64f3a248cef7092241be2998f1ca0cb096c76390650af7018c091857aa0cb097c69d5051807e4142830c4d11e4141460348493012940e61408d3a83af3c3c329845f1dd6418477b84a3025e414475981d70e733b6c13b903883af4774790863103ae00ec70f87c30f8a43c48b78de705e630120ebc84f03aa06cc0eb8e4d0e72145c70f5061892e3c0c7eb8eb320a3098481cce9b1fd3095c78e4fd7a3ba3f2e34a8f209f5f503c9fa4081872a02025f8c217042a16245f84fa38016001c0d64f9f807a46827cbc3e524b53d5e1fc8f569e1b1d9c94f46ff8b2a3c321e5c6ff07952f4e2b08bd2918f0f8c4634f7f87264fa2671c31119c5178e2d385e29d2f00ec74b441787ca105a00cc00b0031171e2d385c69eef074c89042138b76084a1afc3c106bd3d6e30f93fc91670ef44594c87a402321a645d201191532469008c9086e30b841b842e387e20b8a7abc31125e92ebe3d891d687930fac5d7433387920cca1a9d20106a5338e1ef8ce29e9748048f14f29974a4ae25fed20117f931d61ce8c7491b70fcc89f422d845a236a1afc3cf06bd37ce2848c3e9bcb100439383069a8f13c438c4ce19a8e0c2c1f28ce088530fb42144d478616351a6ecc60b0c0a10048894ce18c1617f4670435788ba138216cc3571be6379416c8dd89e371a0c1248fa29e1b166c26985549d63203452743a987b20ea221cc45108713abe27d94489d5b1a0c67d4c398452089c67586f1046930de1f28229045608b461b8eb518724832742c4131d6939962808f569cbb1b2c8a24e558db224a2662c229044e331487786f11d9138d673283811fad38ce196926c9c2716449f09304924b368c73e81b51c69230e0c385468bc716f42f148b98b661c521bec2890d060df244dc56f0bb1220e45c8883113522e645c88c31249382e2da869187be514217cce0b0d220be472c469187021a447b54e0b9f5e1a447314dc78dd625026b6c5b5197d359e1ed8dbe90830a244204d55873610526a7c49d0a61166684885989a9b3cbc1338f5a9a8f182c2fe8d471a9a19bc7604d4d8c1617f4114825b0cde3ab26a3c2270c1617f43378e9491230e7c04848839122055c4414d2989fa447a693c5bf24a1340e281911e918705444614cf38b524f8a675ce851a4e3aac12f8e9299c319b499a48b982a6055445c4cd38aaa155c3658187257533262498554998b33146644ccd820634f2665cd1b037e34d2664c229044e3a24750825b1d6d22c605980b11161)))) (q (q (ReplayFast.packedGroup 6 0x3462e470b801a302a35fc00d18351a1e0068be88ce3003445d463b801a3152215c00d0855003e006800e8c6300345dc462b801a1c2a30ac00d1765047e006811e879300341e44611801a25b2307c00d12d1182e006893c8c0b003449a45fd801a1afa2bdc00d123d15de00689168a8300342a0455d801a2452294c00d0d0d0936006824c89b3003447c44b7801a238207dc00d01f5127600688ce8923003445b4171801a05c222fc00d111d056e006815a889b0034308402380460036670800d198910760ff8201076a0d662c4821886a70fe483342f789ea511a115c5a7227908a62779448844f420c1138f9d04be3692113c27904c2356a0b9c2491cad00568da81fe801b005430585fd045200340b98327082210343378c61110241ca0ebceff11ea3b9a0b9c4130019007e3728438801b00541148227003e0d4c006401f802a18142fe8229044e04bc27f865b04e1003630585fd0cda08a4113800d06b22d4400f400d85ee05cc113822b059a0fa40eb80150452089c091800d003f112c74e400d8c0a17f4006801f0cb6023c24c817b235646a4710852d11050bde00a860b0c0a17f41ac812f02520bdc32d849f0ce240c46e684b720150bde17b841c88973c5c1308eb485ef182c2fe867105ed10761138e9c86b3089c11484a486a704a425242f785ee098482342f784523e8213fc3df24e64372138c9591a1e3cdc1368f6284cf16cc127425787f23aba127c4fb288d079694192ca8193061c9de401b87ca4c3a00ac1e507ca003400d83e70192104400a88b11b7907960f2860b0bfa19b46318c6120e50796204840d10de30dc1138edd04ba3a7200ac1e50812103c209801518e241ca00ac229001a00546588c9104be22445e741e583ca1044206824f10d2095c190886704ce1c9c43e42678c16181411482270e1a1a4c341826720e6333c654825d1911099e6458cd104ba32aa12bc60b0bfa19bc432823118c2321c839424f881a104430585fd0452003411580150036093c3378c6111022532127c40d08220c84393887d10ce182c302870d0d061a4c127824910d5093e114800d0456005400d8ca9195625320f2c22903ca0f8c20c8dd908020ff4435887d1e36219a0f2c8690452089c0f28f851e9a098412f82311fca35fc43282f728820c847f5871d10ce1a0c43e41e5872221aa0ebc229044e30e425241738456089c1f682cc828b06fc0dd8d3480af1afc02b41159bd233346de410d8a121fdc2ab4083973e011c298406d8a12171422b945480bf00843788ec91a7a099475a40578b5622ac82e40358fee3f52019c059013a1cd2014c0291dd600cc78a803508f63c3a01ac03500663c540148f1d00be3c8402b8d3b0d2e075c763405780da3acc0198f1518d631b413f828104f23b1c76d80571d3501b60198f1504da09841338d3b1d36095c763405f80663c540368ec700be3acc13682611a76095c74d405f80da3b1c0198f1518d631b402f805723ba14a474d406d80663c5413f82671a764694759405f80663c5476d8739207100d601a8d3b18da31ac0198f1504fe3b1c1408edb04da3acc13c8e9b1e3a015e31282bb193208fc003835923cd00d678780351d6600cc78a806d1d3609dc76d8fe11c3e09cc76391dd1e42015c77b863100523bac3e187c521e2017c8b78e4d0c1e379a036c057006a3acc0198f15005200f40368ec704fa3b6c787841d23723f8472085311c3a156c5c5406d9ac200cc78a91dd06a5015e01a87f71d6500de01d87c7004605142ac403580663c5401a8e9b04ce093a01ac03304c23c52019c0351d6600cc74d849104ba3b6a019cf0f006e34ec0308ef7243e089c02b80351d6600a477580831c3e47e4903806d1e4a14dc2ad86150a2a441c03281411d2e1f4444790970065020e086805700523bac0418edb1e4a185491085370229020e01b8d3b00c23bdc02b80351d6600a4775841d010500ce0198dba822b00dc69d80351d66018477b805700523bac0368e1f021a020e8b58f2480db3b6c01a8eb3006e34ec0308ef70c76015c0148eeb240e3c9428a9413089a3932030c61f0c82327a02bc0291dd63c3c2318ef708be41ba01bc44b09b200d68bc8d3b006e3a6c01a82751db500d601b8e9b03ca45e469d806d1c3e470c2ae86ef1c9a1f247878f25027a1da401a4037806e45e469d80571d8e04249fb8de680af00dc8bc8d3b22ee307c6f381031b7500de03081e522f234ec0148eeb00da387c01b864300ae45dc6f3805101061d343a890970fea157476d82751d36431c22f84951e1e3bdc28b857723a239348f78f20810700a40418eea80af07948bc8d3b00523bac0368e1f006e015c6f38051022a1f343a98083810611f478741159d8e45e469d855d04f63b6a02bc06103ca45e469d80291dd601b470f8037099a3bdc233805701061d3484b8bb702e501867819179022a127476d8d3b04e200a477591791a763c0c08a849d1db609d474d8c1f00c104567818d3b022a2f948bb8ec6893b45e469d91c31c9a014c0148eeb08f207940368e1f006e020c3a69097176e12720f2d1791a7601b470f81b523863932036c64300da469c69d406d80da3c0c0148eeb0af63a6c25b81e48af709d4225c4911db501b6036844b092a206c787455d80523bac3778f0f17763c9224ec6ef1e4901b603684918de2) (ReplayFast.packedGroup 6 0x22a23edc127114a16c421384230a8e247c3a181e9101e221c2ea82fb09f6216a3ecc6cd11291e264438765884e10943acc1e90a711a162d8842708462fd44b68743075a4ca200bc0170ce316c4245c427084a315c29c4017802e049c4668961091625d42a688f303d216e461b454d8b9e0ac2245c127174a24bc223cf7f12850ac61f383ff0ce1005e09387890562122c46688f30a96005c2a68878802f049c00b85890b1e111c2b1ca3b125d111e28986690842109c1f58d51088e158c3f4851f02960db40ff83bf078e02ec8dd89488ac7315c61c4017824e10842138425177e24bc1f58bd9040a052c056851f002e12fa2a6c1270842109c62b8025187224bc3f481550a3d152e2108ee289170ac462b8c3910161d62244c3ff06b227aa220c8c7014d0ac63c482b1024e25d42d8842708461d6440587f10a8e06344a342b1824e109c21182b111e616c43ac880b0fe2151c0c688de85631c9c34286cb14760ac4213842317ea424c3ac42b1824e24bc093802505f621e2093c4410912122c5f281270562234c2d4922913d602b40a58421084e109460542b188821cac21185eb05623bc2220c48909161cac0938d290882158c4ab8801117d1106244848b0e5611044b788011195122624581270a261104694854b129e25bc2008489149a4c9c987892b07ca491c48444898a96122c220896f0a9a049c210842711f212222a6c1270882054c0ab88a1264e24aa244c54b088234a44a78be50842108c3ed86550911152e245854b0a9a1d942dc87d90326251a3ecc1e7123d1d962dc81e718aa25922a6c1271a52158c2b2895711324c9c4908765126d152e245872b1a52152c4ab88e3083e39245d1454b824e122c5f28421084e108c21285630fb2153447b89650d9612e44ac87df0d761fc446e854b264e0634443454d89161cac5f2812707fe21b42a686d7261a21fc49980b117f648fc922486d974634a420f8bb709a22f942118eee8fb3049c2458be50a2634a4210842311be2e8c4a3841f176e1b5c268886d1fda02c439e92031b89153609389151151122e09388830b6e230c0f3848b0a9a158c60d896d030e1b34a2288de8a9b16dc43287f31a52238ca2281870a9a24da245c8830b6e230c0f388650f0234a42458bef126d122e46183fb110616dc09381e710ca1e043aa8c390fd21f645f28421084e108c2b1848b1836147c03c81870326052c44a839f03b1230e44185b7024e34a4210842711c207a45f487df0fc61fc43f688c30b5218ec4f588e30296158c28f48c3824e34a42138423117e22b42b188c328892fa65f28421084a12e2470c8830b6e2fa2441c44118ba232c44184410c7623b40f49229015a2f942108427084a238262ecc5d03ce2fa65f28be898bb11041f081270e562f942dd88ed0dae231c43a892b0162055c9208bfa98ab1b2c4b6454587ea1b342a28743265130e621384250b6e1ef2093cd27024d30de0c5891e92db109c211896c824f049c4b3928b118a107c0f3844112ba447c2748be90b7223a42688ba2983f1ca44004bcf89d22fa2093c72b254e049c69388c4910711042db85bb119618ec47641278882049c2d785b724a22572093c12711060e7c69388e907f61cac0f38427084a1ee43dd885110924fe438941279746170c4418441223e434c92884e9024e257443885b7179d220e0f384411a52349c4ae894b113a29342db888311d251140c3891e910716dc1fd88830ea9306e2db891e981712ec00b851e97f7108421280b10975131e26385a497d310842138425249111062de84410e56257a220c4211a522fa43958f111dda4b8486484411e2e00fc2438d3c97d32f946948873117d2f96274911e979f1084213842503ce02c44704bc18842109495e90dc926b0f6c49a4bbb83ce07a45dcc85d0dae22b248fc4270846247a5dbc83b09b62fea5d9c58716f714fc4754b6586861692526ca4d0ae215ac4ae4a4d913a158c4504a3b8842109c96586bb21e925b6432920492d316ec3de49598842109c21285630972005c28e493d884e10942db925f103121ce210842510e524d6210842509e64af4384491f90ca1fcc2a34917a1ba211c3f284be922b1084213815328de20b247cc7eb0a3d23868f084ba8f1316e40f48427084a15943dc88e08a9b109c21186cd0a99161e0f48427084a161c3c4820e91eb11448c0916c91071e0c3a1888291c31fcc44148cf8db2451245dc421084e109445bc7bd0fbe12fa458c08f026522ae0f48427084a16ec63487b901aa1e042c8489b88a2232a448c6f70d6a1c0a447d25d0ffd220e21384230316151a440c5c9252d21f670b8d4c90d72e6c55b907f16ed21a60d483a9a1220ea2006c06d0b5607b4228800c90cf01b42e285ab03da14242aa9145001b11641a19123096612d40064865884a109c3dc405587c201522bec56f25964b3c424857d0fde226a42fced106f2391241bc06f1051206e2d985b515f11fd6416856f10bd1f566b782691ef11f4664b8b688f9b1f346bb825f1e891f3612e82691a89092e011817b030202fc12547c9808e4ffa3e2c3ed04091da602382348ea70e4496a4751877e41d238ec7270e391d363a68751140e055c526475182a20554552474d952228ec0a98b648e9719849ba4739823a343202bc6210cc61132006c00d00ad00de00680368e6b)) (q (ReplayFast.packedGroup 6 0x24221d6c6d710ea16cc21084270846109427881a9101620343de87e1189a311c1d68c530976228424780ad17421ccca2743ad8842311c2118c4d0ae6253c24784f118a509161fd8bb2840321d42b0887081d323b42b088e8814302842d98427084a03a410190ab22e6330c1da83d5015a1ad49a98707107e1ef40f4888281d3028400b80e9160a15b42d98201048a05ac87192fb015a0e640ee81e3030e068401c8023017e0eb41fd8586875b108443088d709e203da122c5b3048a109c212892111c64b2c0f492be848b16cc122880b107e176c96584e911ba114445542018b6613bc1004245884e108c2128244842b05ac87192fb0856068404281da8403109c21283e70402413c3de81e9073e4bf45e588d884031084212821481d302842d98427084a03a458288e903d21ef440584eb0bb503a6050894b0b66109c2128b05040102862d98017084e109405085730ade03a44a583ad040323a40f483fb0f7a202c10043ad8ade24ec1fa85c90ae6252c2d98421084e108c21283ff0432061c100880b0f7a0eb46268c47038e124c5d342018b66109c21285db09d208043dc885107631c4c38a86cb0cf223d2100c42304010eb62108427084610943d787bd076231346378c41188e0e0c2498413048e017a122c7bd0403114462640e98b66109c212820103d20fec3dc885101d108062d585b304020eb484480ad1175080628e8ba50a1216cc46e88e30b8a114446f8393065a334a074c0e90e2502a62e48ba50a1216ac0f680a920ba413429682010d860ed41de843b0d520864052849081531724284816502ee072c05484910046115444041cb8b9214242d581ed042e417c5fb8491078a464a050c4ef01422f0444540a1802e13bc050885b0b6610842128bad0f0a162c44e856d1132072c10ac7df0971072e2138425209e1ef41d68e5d0e25028608085b3024e10842138423084a13c40d4880b0f7a311c6268c53091e141200bc41d0142005a085c3db28a102862d9848a802f107410a8017024e25ac050838f0842108c08588a51742258451d892f004a438c43c876725f617dc2158ee71dea1154968410b824e0284085892f0726250a085c0a1024e0fac012939f10f225841c7812725fa246c1fc86d711e607a42dd8587036e072a074c6cb10cd028609380a111e616ec0f4810b114a2e8407483991da1042e09380a111e616ec0f48421084e109408587db289d042e09380a111e6052c28f89610b5605e4497854b021621e45d6890d048a08c4748410b83d216ec43287810b22109421387bd0eda073c3ef84210206042c25d451f8b7607a40e5c427084a472c28f40a1824e1724050814b160a0ffc15888a5043225840c3851f0ede072a28fc421084e147a050c42119be513c050862b008a3b8a27bc70b043112fe8ce849c883b085400b8127097e10746f2896a883b3794393841d088223b225fc017042a25bc0938975097e21fc2788421084a13dc05684bb0fc221da27bc4f70296513a27bc12712ea12fc43f84f10842109c21284b90fc61fb428f84f712cd12fe09389750842109c21286d711ee07a42da87fd0ffe1f943f684bf2112513c2d5814b0a3e259a25fc421084a02b425f453982d630d227bc4f711ee14762e482b089ef049c20e897489bb143c0d1816323d9085609388cd042a16cc213842509ba13dc3ac88ac89ef08245dc44dd824e233410a85b3002e232c21084270846109429c85d9075a07a4405881121a21af4456904f0fba19e43658b05110a13dc45f84dd179622d226ec8cb03d222b42e4889b01fa45f210ac8d3042a22b409388cd083b16d43b24215802e232c1048cdf22ba005c4658127119a108c5dc84fb214613742a98ef0802f108c00b851d115a0854469915d1076061c20e872719d2136c0694215802e085228ec01703d210740c988bc883b005c09388cd0b62247a10ac51d1179005e00b8215083914762db84270846151220ec41d024e1084212944f015a147443c856309e612ea2b1c1270fbe413c45389751032250a28ec41d289e02b421084250b6213bc25d87e1101a175220ec16b02da049c338856312c1085600b841d040645cc1db83b5018202ec10a80ad024e108421384250a3a23cc0f485b9116d14762d88765118508565e480e30aee085220ec0170e8610740ae816902961084213851d0a3e1fa43f888c302d6049c2b1816b02ba05a40a5842317a6061c3ec868581c62fc228ec12712c223a4071883b1276259c3668684883b049c21384230a3a258447485b1118607fc20e83ed030e240c2a3908b21b9147609387f311e6147406080bb100114760938421084e4bec0ff892f07da1aec486851d21e62ec23f9c5b1084e108c46192fb03fe0fb447087f30a8e061c20e8a3b11b9238621084270fd6415428e86bb21ba23f2461c0ad018202ec06288830aee31ea447c421084a245a441c421084a245c46b486d908e4372400c57709111d0e00b85b903d2108421384250e864bec3edc0ad116d1d0e2dc81e90eca03a609389610e8624ba071c0e901c6008a3ecc42711d24b3c46e478987fe12da3a1c421084e109435d888e802f005c09388a50b62109c21187890d962fd43a1880f024e17644524789824e229421184270f122fd43f985b1084a33d43dc47898fb222a409388a50b621f6c3c4818722ba) (q (ReplayFast.packedGroup 6 0x144e2d984fb0bb6202c829912d163913de1278ac28977061c8ec44418e4e1102249d30b04a201c48ec448ba0b21a72223c3e724f51096393929285670e6c451424da33a41b497d816b0b1602fc2bb8359077e05242bd4245849a26bc212863b133a091412689af084a0ffc1f282b3261e2622159c24d135e1094159863b133a0f842d7870910921d1c416925113e1109612689af07fe0acc2d7857f13ee16cc4fc8425133a0ac441d91bb13e203d42778447101a17742b788a71311111e3f09055097a4b2c05689d9084f1814a274425856627dc2d989f9049a26bc2128c2b048910964fb89cd056616cc4fc872709150ad66048848856709344d782b313ee0ad431d899c880f100c85242b5856627dc12689af0b86086c4e6922310a22f2c4fc8729088d0ace12689af084a27e420386fd092607bc41d83e701f203d4a288a4f07b60f7c40689d9137e41548ce8605129a1c0ca2782b30d6a0abc15a8d40884b09344d7821b139a08a61fc8228883b41643ab869c849b10742da89f7049a1ca484f84bb13991076126841d13ee1704212872912bd10964ce83e1278e093421383e5084912ee12687290b82111a212c401261e10944f1441d849a124c4538989083a2222249c99d091f0f84a28448b8b96111e200871f05a2466475a824913c5109e4df824d084e382c4fb44278e522f72212d0e11311093612689cd13f24c1c4289055084a50944ec442593f209344e6868319f64c1c428905510ae4a6c4ce87ef0b76293c4fb932b131206244f14423a60e1086969885086ff0fec0f49053209e0dfc3db4083847a483c04143d58fa6466a126c3d5049a10844fb92550e56276492c89bf245a4c6a210c24d13b20f6c4fc85bb28a10f564ce89f927f60912126c9f9049a0f544fb932b131216ec10089bf07be1c2441f841da0a643844f143d593f216ec1008691137d0f1643d8a4e849b26741008245a61226fa100c32103970e6c28540a18856247200bc0a1002e13bc43941658b9630941268faf0e3d049e36d86d5089903a62848a548143049c1008975048a22940b28b0511e616ec074801703ce109c21281cb0f7620fc42b839f179641ec0504165824e08044ba801703ce05944b54245824e03a436b88f3040225d41fd85bb0b0e06244a140e9824e21e4093802501d1072e093820112ea072c36b88f28403049c393816d880223041d340a1921a433448d4017824e02840b688f303d208044b5801712ea059649e8942802f049c05088cd02ca258400b820112d6159445388a48403049c05082011bca25d2100c0a1024e005c0b28961040222942b8895302da23cc0f48427084a16ec1fd87b910a22f3c1d84201824e02840b2896102da23cc4668de512ea072c41f92cb125e08540128878839707a4213842512d105b60508127119a05b40b2896107fe513c844858920be46ec0a5812701422334100892f01ea18120bcc169096d05b609380a102ca2584466801702da052c0fe817712d61594452906d040224ba0bbc3ff0b9213dc66f416d8142049c056816512c2223c48681270142233405f80c7002e18ac400896b0aca22920b2c127014223342d589eb024e02844668179125e05b4452817702ca0914479849d1076072c4ba844712d509160508127119a05e41228975074f1c9c10e4245824e0284122891b119a05b445289430b760fdc0c48586848b049c05088cd02da22944a1818907e64b7c4ba85bb0b0d03a60938935125d028605080e9119616c41d388ad048a13ec2ed880b1022413c3b08745078a234c40c88bc878b02841e288b501fa20ea1e2c0a1002e159c45f84fb062e0f1439380d2878b19e435086531076035426884db0e460462074c0a1074e22b458280e8848b028442e824511a60bec45683a78b6a07a443285b51d610916050885d1772028400b83a7119616cc12243a78b6602840748427084a1cfc45681e90f723ac2074c0a1002e22142b9856f0ad222fc46288cb0a1203a446788d281d3028444280e9014221742d980170ad2232c2b988bf084e109427f88bd07ea0ec44288bbb0f7103a605088850b66005c2b788c50ad2232c2848573117e22f41fa91450d961c4c42b87ef035102a69a784e2814f116460a40a1802e028407480a7015215bc2b489671bca2572054c8a9113a37942b088a0814f2e9405385730ad202a41d388f703d216d4432878121c2251a1d3cde50e4e23b463785b510ca24fc3c090e0814f22a46f28727114231bc05385b110ca221c44a878117dd02a62a68957015225ba074c0a101d22e84453896681d3005c050851301d20e9c1e288a712662c141ed8cad11ed0f16289816b1c3a19a41ce836a874f005c050851301d20e9c4538b05073e23dc0ee85b5030e251c1f98586875b0f6c65643a78d6a10842138425029605ac0018523188e1fa43f687bd108a16d496588dd124e24ca100c421084e1aec96590f30a4503a6453896f0ac2259a050c017014216cc1d683c501d2080c1ea945081d316cc1d68245078a159c2b0894b01d20e9c27484f10402023c63d874f033a066421543c58ad2158444e8ba50fae224a122c427084a07a492f8244874f1084213842509721f9442383a70e110eb62d98427084a0eb447681e90f7a1ee4405883f10a21e042ed93050b2213a433c80d5235e13c486e8875175a) (ReplayFast.packedGroup 6 0x1b942ad487b8b3645b243cc0c7092102ae2c680aa90ef0a4416646b38a1a1aca43ac459225521ce26a855e90e3164c60a48658a12003460a47e983421fa23abc0bf0ead21860d0855700d2076a42ec5c5182a4d142aa485b87da162c28787c5209a031c0c048238b6a176c074880a8edf13c441145418b92137425f85410ede0f048dd882e9047446c2ed480184920e0a3ffc3a505c91ff622c855a8fe7008c68286e70fb513ae27590d88fd3066c01147e7817e0b123f1c19b02ba07723ded19d0f791f7e41783d28fb7008c35f932c8fb313bc96447cb8dd2129a3dec16b21c64bec05f8023034230d23ddc2c50592186491847b9872638ca1e4c0bf07911e5e26e919d0a82069624e81a509221e46417869c8edf1a7424844bf89ba12fa3b6c3150d06330441a47498b6a1d246b647698026001c0c047658cf2164a3aec03b27091d666de82bf1d911d5e06380228ae30e5c0e64179848a0c7c0bc43898712214a2a5c5f92305151601f81e28a271bd493a86fa82f3152c0bc857107fa144c122839f0e56105c98880cf0a8a17dc6e6457182f2144c12287570ae209149458a8b156a185c53645718b8618ec1ff8a8b0e564c3c928930d07ca2ab454a857114f91d5e20f8c1f264e2a2c54a83db0eae29b40f483f701ae307c9938a95083e19e4200930f153e0f941968bed14f91d5e5d184d1223d1bf627986fc8be70e7c8664523a26220220bcc52302f115de1908c9c8a47144c1228523004a013c5b98727173a15dc5968be715662e841f38b970d760bac1188e99267a3a522bbc39f07fa0f9419092ad11462bec9fd8ab28ac7158c2f945238436144c2bb82450a26148c27d821b25be4e2c2ed880d0eea4b1c3ab4577848a13ec291839f1742229c9c582450bb6203440890550ec215dc86e8b2725962c4a2bbc16b25f602b408d807903c5148e1cf83fd07ca0c8420b92ad11461c9c9c5857714da148c55a474f873e1c9ca0e42b7855a0adc1e947438b12305a39dd389258d15c635d93a28a8b02cc0588a7c896f0ffc39f84b682f309142898179073e13cc39d85450ae216ec30b8b570bb6514440583db20a62ce463b81870e8618dc545474382d607722b8c57115f515165ce854515f91cee4538727009e18dc54585f114d905e60bc85f706523b020bcc3ff0a260e7c12283e526ba4ab4393873b02f212dc39f86371566095c545473f82d2031ca27417987fe2e7431b84fb156a3bfc15f8179289d1cee1cf83ff0a0a173425b808d20be4c2c3b481e280671cac92c4017802e00ca002c0170009168e00b85a28be7005c2f946d5802e1f2a2b1c0170e75144e28986d507aa09142b1872b07fa0f9c91492550fce496420d80ad02960e6c5128a4706161e5c51e46d58a260f5451982450daa282418b84f30e7e28645d180d50e621d0c33c841f14b91cfe05886fc8dab18ec50c8c1f01ae1d0c52e45138daa152c1ea82450a2629b43ab874f0e7e2ad23abc24514fa17dc0678d008e9f185c54583fd06420a343e9883f0e120f6c1008a948e7f144c536841f0e52427c33c8a8b01ae1cc2289cba301aa1cfc55a85130e871a0c398473f9746035420f87290cf21cc484f8a8a8e6313cc18b905b0d3e0e941d090628e3f054c8b346d58daa0f54398871e8e6b06f4727473187aa1cac92c8bdc8e471cac85b471f848a307c91480ad0e3e307c39581ab1c9e06245a18617170d1c7e57e927715a11bf606b81170eba1d7c82987e124ca32fa36ac63b07a91aa612790dd0afe211c3f292e2870f0fc41c3469d896a4c8a2b1c6371411152e31b82448a3b16cc2bb451384362a2a1eac2450a2614741ea4385865a0e121eac513173a152c28983d507fe09145ab83f90d060c5c41145138a26152e10d83d48a270f542898441048a1c9c069854b0c6e19e45458a95062e374a2a5c727118d144e1ea82450a2628cc12b8a5c8a270ffc12285130a960f9434e84fb0d522dd41ed870910921cd42b146a98b6609540858b388d3b13ec34e863715691a762d985db101a1dd412a8a8b17862ce22a5c2450a96099c9908b588a9713ec2a545cb87f22462289c4fb07360ffc2898ba511460c2c2e581a9102201ec3b093a50231172e5cc807b0ade177440885cd0ec230cc82f456397321fbc2b785dc8a2718dc289454b965e095458445139516095455a44f78b6a093a1eac24509ee144c28e83fd15f600945b983db173a152c146832107a9152e52d802516e62cb40278be7063a2acc1f382eb072e08c474384131d11144e1228b570a262e74122851d8e4e013a289c61715f513de28e92df09ee16d4122851d0a26297427d824f0e622892289c2450a3a13dc1fe8513051a0c842b18c8f0351144e12284f70ac616d412785128a4713ec39844f7848a147427b854b14da148c19086708a472b0c18e85228a972f9c561851f8e4e496227bd38b15fa147c27b451d848a14742e5854b0b6a17c427d85db1016414c8708b428ce30f9c93e45238e4e148a2e5cad108022b9c124872723b63ad2141c7910505161e200872725d115de27d80548a3b15c42a2854b0352202c829851c8ae32b4412b8afc8ac716d452e84fb0bb61536405905321c22e1a2a5c5f1146515162f88b588a4713ec27b8ac30b5e0f7c98081848a3f0c840d4880d20aa1c241ed81cb15b91476607912d1685)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33bc60a888b0d26164a2a0c4510b8a162c42c94550c5a451222dc6670d25096637a86f90c36205a0efc45b00ca156a03bc07704b20e6c0ef809a8793098c6af41df80ee09641cd939f04020f942e8919d082a15041df83c104724d8449081df0a0a11441e491250ffa018c37284a6879317440ef850504b2080403b83e51bca0e6c20a83bf0782248422884e9017e08e49cf9361233a15043de88811fa6128403283c9187e1b2c2c986791222246c2b79460910311448ce85410f7a4e7c25393810dd61b945af83c923024cdc0c38679123215bc46741df8ba2096403b892107360f9420a83bf04724e7c1e09361233a15043de8201220a220434687fd09de1b940ef8ece91033f4c04c8065110124861f2839b233a15043de85c50402379472882052842162c2c690851a12155c22c84cd1fa6304248dc8ff1682233c0c48ace922324443a49431146d233e47f88cf19f62b3a48cc9110e9233ec51b47fda24a01ac3fe48c58b16114461f8d0923552296034855680ef01dc12c839b0402229415c8edd1d3a442412e8eb4914b09641cd807719aa171410083e50f7a36f4102944f2212162c48c88a51a123a5c462491192222872452c5d1187e1414277809924ea366c815826d1f29205e2e286f90aaa451422b865a80ef09648ce85410f7a10349cf839b07ca229405f82b91236181415c80ad06160e6c1008de5221201dc031823480ef11644908077225601e4274881702361d8440885db0b6616d440d856f143924860328234923f176c48ed2991021246e2e2904d06ca0dac2c589710dbe11642aa48a587ca08142c7858d0b16513c8ce85410f7a171461e820103da37942e889190db6246c22c85571a124214a1091291149246e2e287bd233a15041f28205289e2464372820122120e6c7e993869233162c45592790aa9096612c92591231189616586250589246612c83e512320e7c39f87e32212237c76e8eb50fb602fc102944f0b1630fc0e882691a7924662e2825903da069448c85090b56219c8c88faf024e0a44333866a923309640d283e511be3b7442d8c3f22123ad41348d3d122f01947e9462d90ee44a43168692834b069488488df113a23f6284885a913b11442e28557228a453437481d5113a09c20d2c1ed07ca17241ff8b050562086446f88790346513c0d2845109b109660f683e511fa096414683fd219a1b9c1cf89158d6217148a2890906860f4a481c10b14811ac62ce86b107a51fe60858a128ebb16848b6834284b309641f291150b5642243ab886510ce01c403286e50dce4e1a34ec3e5082a0f0472982c68c8f2b543eb8ac886270a3c34e42598b8a0c4c6f288fd0ff207b41f28647073e1cfc3f1875d08a21fcca1d80bf051e1a7419b8205289e162c2c78c3f228a0f4c0e886e504b21034010475d914215b456683ad1669191e2e2831309f6379447e87f907ca1744476885b0b6a176c405881120a61d8448a8647082a0fbc2f7820f01aa061c2ab845908a23f4c282868c8c8f37941f2830b081a1d7448b89030c8e08d248bd387241244e23aec0790eba45d248ac5c508261b9c37891090aaa45148778ddb004123b656488851421143628686b119de11323fcc81b02162cda323c6e50c8e4ffa189c4fb1bca23f43a488ed073e1f8c39f88ff03da1fe433491ad04864ffc2fc8313066e243476294610a2a3ae2486d20107ca0ab490647f9873e1f8c39f83e50ba2442411a87f9121a1b946108505187e1afc2c580bf211124365eb855b08b202523fcc1a103a21fe2476c25511d9191e00580c71e624534023820717ae191a484c6b10aaa156422c90ae92074274372864318ca156a47fc81b0bb6202c8298d6d04aa2be247ec3e50b920ffc5828219237621e40d1944f0496011c47e828d11fd23f61ff85c9043221e4a2783e523762c140d1824b008e00ec158905f03da174447e8413261608d247ec03b07ca304428284cd09b10b8e12482e291f300ec33b48f7890e11ec6c148f58cf250fa46cc8d90ada2372479c5090aaa01cc8aa46c98c0217d436d86c90de5082e0bf820b1c41238647089f491db2be45708885143923a6576856f1429238e01f91cc91bf174446f48e1934241fc4ee48df89de4df246ec9f504aa272a46cc9c904aa27ba46bc8d711b2119449148d99de611fc69848d79dbe3b942398d2e91a707c49d948cf97061c6457c48cd8c6e2a22465c0cb00d601946db8de1020634d208ac0cb00d6019408a48c5999a37a2461c66919d5082e105899b130e05444eb48c19b9e344c0818dac917f0fb43ab882f02d2081a3c8c019233a1e445af48bd80d642b2450c5d1114122ee2e88985114314142778efa8ff31d5c0ff44d9a8761fe419b88a0834b069426c48a5914a25da45bc3170d3d22b682a88ac916b26ac2b689ac915b26b496589a688ab26342b789f48793156c455845507921f12455c58b233d22a62848c148afb26344fa89dd02aa26344fa857d13b922961e38be0914333bc447489da7fe226e72984a691331b7c3738368912b480464248778d26508443b4879817e21e2441c49d0a1e135460a46478b1a0fb40f68505210a46ac323915711061a4a3fcc7f9112700ec253488f8cae1964226488b88ae1b6c2ad48878ae615bc5c7488582aa15f240bc5dd102e046a441c33719dd220622a84a310ff) (ReplayFast.packedGroup 6 0x195c22684b3061601e425084df01aa0462049c7cf09660a44185896301260aec274866b0bb619e448e443d8122018c204801f0ba2144c30d86e10cb6096422b863d0b36141488044098b8a0e6c204839f0dde1ba448486b30879143632c8657228a167c286443d803e0f946388cef111e237a0eacf4703aa09ac93741d59d2609747554113807e4c5a031c01f00c6442476e8f1704d63ad2031c091003e0e6c1cf910900c6044c284889c822744240318451073e10241cd809100ee37941f281072732201461f859f0d620ab487e8648820f114446184a6812745b4846942117fe19a402282cc81230ffc00f83e50832018c2e483ff0432337c048850901263a5c0ea803f0a621b8c8a240938b9208640d1850908a212748a2843b0f95024688480630b920ffc10c81a323760e6c58281ef003e0f94048837b08a250ec19b8cef111e3a1478b82611d3902461cd80630b920ffc10c81a319be007c1f285c903de114424e943b066e33bc44786c9094e10f42264063803e237a025c5d10a0a13bc42d8ebb01264ddc089401f820e007c02583fd04020a341f290cd0dce0e7c8a2859f1229012e00f80fd19bd007e08380771bca0f9400f80d50122012c2e284510aba01e403190e50f9e508489784e9063e328a2aec107003e012c228809100ee37941f287cf26ee03fc1cf91090cba194c3728659228a22042848669211a13a42ed88110e8a4a9207fd10900be200a025c107160a1724048801f07ca114407c943b00961ce41bd82c50522223c44085f5216243ba025c0f508a22c140f783e501fe231460a8bd70b1616743728883094e012c2ae40ff88a20f9437386f1228a129c31585090cd21572048c01f01fe01e418580d500ee37940488b050ebd20ae77e8ecf04d63a9a3afc7cf023313ec6514091803e03fc0318079081a104c18580d5020e37941f2837b01223cc401f803b03de442408c81af8dd61b9432c865706d614348a2411988a2128c7a384e9110a04643af876120aa20442ed85b311221b7c298836b1c3a29641cb8b7081ff104c00f81070b8a1144a1d81af160a21340f1910901fe08d40f98355121906be08384510826007c0d786a1a212200a0d7c10708a21714a1d840d0826007c1f281ef0432068c884849d270e1b94447914505221ac411b8234824b06bc6898d2d038a34d200fc125020e01dc6f28877160a0e7c884801f063e20aa00fc7cf08a2007c32e84e90ca61b942ed91451022164c3a28679063e1a8243bc10708a2049403b8de507ca21dc9cc8cdf0c9220141bd8c1517ae032c2c986e72842394243bc3e500ee0494884810719be017c0108235082a041437586e5077e032ca008bd7215a0da22aec045087a220200fc451003e12a2092c10700ee37941858cdf0aba0494415c08d011201e422887cf105630549f3850f09d21afc41785db10221d8460392fe905717140cd87e9105e12d497f84df015a13a464d811a8f9f16cc2da863714e104962ae840d0826041c1f281e103c6068488485c508a250ec9c38235111e011c1aa812519dd15762ae910919be104c08380771bca0f942e284510c9200f41bd80650ab6305494b93e70dbe4d5433484e90f9e387476886e511091f3e47f88cc8c931f3c06580650c911f3e9cc8d0d034e192660a888b10ee164a2aed10919be104c08380771bca1714228943b270e08d437586e5111e0aec15682b90ab6451421c866b25fe061c8a6850f0a124d54274849b0cf2008c46088cf1dd2232a0cac5f50329041e1f285d1020e0a34100832107fa192448889190aba13442e28c2328aa187e2cf86b08abb041c2e8864907ca0c841fe882b122224641cf85c509de50ec2ae82fd183a44042cd94548abb0c843e789450cba187c2ae491989b6329a415c28d26ca025401e882a922314143b183fd06420a349b187f7034244aa324c10707fa0c84100828d07ca026432484150dce086c488805f05fa1fdc6834911899a171448a859f0aa9192686d87630c9243343b6c6e7239236ba083c5d1020e1db4582839f1cde13bc28291091d9e34cc1348ea6918b10541ff8d088edb041c06a8de5118a1db2476d1f10ab5231646280990de2442401048c5820e03546f284130ed9200e9c386e51a12156a3b6c0990ba2141427788a11a663b3c0e3807f04d228bc3b68a52820f17442828803020e0e7c88484ef1d9e3a9c1318eba9007041c884839f10052216783826b1d51200e2e8850509de3a9c767826904d609746998efd1d1e2d4415d82b903ad1a368948802820f02642e88505020e1a32178c2f11f89041e27785d10a0a026420981071a663b3c15c82751d1d0bc68148697205907c60f882f0910348cc16444e38cc6138a42dc68d1826032c6fc48598bba202c82988590b6a43845998885168121664768ace902f28c45158c4b146d1ff6518856d145d1ef69b381fe8ed31f346ab462d88a2171431646678c4a0b2c3a5866c8c5b10e446284e123521b6c22d44d988a2171426c8d09182a4a5c42d44d988a217140f683e507fe03d410c82b10c5621e40d184d9289d15062e293a708a250ec19081ed1bca0f942a085090b5601b488a908908b60cdc316454188a217140f6885b0a823054a2a9145055e48641e98cef0b421a4c842462da10a168415e45418b8a1144a1d81ed0a82081c3b48143215a)) (q (ReplayFast.packedGroup 6 0x85e1f08dbe81bb037436d843881c7172426e8265018202ec0718491042d09ee35d8393065a05542c242658b9213740ba86850922038c055420b89fe45b20bac3eb02ea07fa0d7c80d26922042055d05f078202ac5fb417da2521a1a093c6e70ab5007e3738914801b003492c801f0be6003200fc01f001a142403690cd0b8a0ff4190828d0dce1db4611855509b61d8a00fc00d0402379400683fd06420a3400f857d0b66049c0be85d90bb626146ac84e908a24624634885d05fa21ea0bec80b101a1f4c45641278436003208ad09d0cd6305207fc3f50935007601e803b099e4d7a006c00d003a44241cf92931d6a3b7412e8e9d05763c7a00ec00d003a4424284839f01fe37cc8a286e50dbe4e1c0e88d4f09de20aa07fc06d001a0e7c88485d1022a32342778505035e3d6c0f5401d8b8a00341058451287644241cf8de5160a0f940be801d0dca223c5e391451a0a03fc3308e5121ca1d5c1ba84e9024d00761f284150782114400f800d160a171401090ef011219a425184e9003a049c06a87e30eae199a0bec00d0416007c6f28b050616099432986e5228a03fc33c84ef02f909962e2800d04161144a1d801f1bca2c14884839f03aa4e1c01e82ad057219a404484a3053e13a4486801d06aa03540ee92ff0fd1082e00f8de5114213bc46c41af8ba213bc282882a834b06947d88f8504ca35fa0d2c7d504f60f22093c01f001a2c148478657003a176c06a880b101a413c0939223134105f6847891e81ff11440068b05003e166c2c9916d01aa13a400ec6570d260fec1fb89d0801b0f94006801d22123ad428488df1be603fc20c8edd07fe09a464a8d3c81ff451422885c507361ba444e844b01fe0ffc8dd837b1d390076884800d07ca3ad400e817d08323b741ff826921f234f20bec00d003e0e6c0d2820a803b00346f28eb518e2337c00e8edd04d209ac69e8f1701321284316401d82fa007c6f2800d073615f446f839b003e379466f908f001a31c42e2862d113a3c44274859b1ab200742ed417d801a114446f410d8b3e3a3a083c03f17fd03fe44d827081f344a4121400d87ca171407c80ff0a1201b4086800d02fa11446f991450dce105446283c107fe041c333417d8132017c0be400d81f2171407f806d021a14240f68ba50b5621941588867001a464464a86e70dca05f434e84a681ff03e42e28de5003e0f940d78451221213642d984bf082a14bc1e183ff1ab221742cd934b1016176c274862d21f203fa25fc6e70de2017c5eb860d21dd126e1fc89c684771a0c39641af803e03e404c89852212017c29740f98b8a104c20680f90a1201b4086817d08a237cc8a286e50dbe06bc68480930876224c29841af882605f46f985c5274e32549c3417d81320452086cc65021904569c390c7046903e600f849b0826379408a80f91e6208ec87c817d024a25fc114898c81f312fc08a840d082617141f281ef01f2024c10c930b0a1a0dec74b81af03a914369c382350dca08dc28644d993a211544f382491d51045600f849b0b8a37949d3908f097e114408a84e911ba195c2ed880b209e049c4d087f5131912fe00f8413013226148848ed11a6a09a4754449b881a0f942e881ed09362e942d5886510ce27ac10292190e1615041a182bc8937007c24d84bf1176114487c84130d4112fe24d801f097e136445d449b803e07b42e28de5274e423c45d84510c5a13a432b85db1016413c3598127824e061c24d46b393ce263422a93ee8d631abc3ef46938bde195a335d09d232d196638093dc8caf269412a89b288b7264c0a889c481bb114406e845a86eb007c2778374858f42f44ad82c686eb377c75d8ecf1d4e0b5c4e383750cad116e22885c51b6204648d4845a8caf269438c89c68c93198431e86928b3f3e442cf436d8c420db2322c3ff01251836032837a8b3f3dbc1308fc28af343845bf455d80d642ba297cea91d7a098c76844b397fa0b1224dc55b10e21b2c33c8930889b06ec73c4149878e052441741eb9d4e07ac767443da22a1d5a204c03f007614b212cc06500d24a5a093c85d0eca33ea08cc451235504562e284e109be460425986452215044636f852e820f453406581108127171410c81a30939012e42c8816803f007c92c804a812321f479d8f7104c23f1a031d4030595012e00f80630096026a03bcfa71f8e09ac7b8405b87a61ac435785588097012c1cf839b003e0f9403180770b8a016c20d83c10122114408386670126032c94b914d022350ac0d34107a6ee3cc495540938b8a01dc00f839b073e012c1f2806308360244228943b0782442433380cb1a1a041c44794010e960b1a048c5d10a09012e1cf8063003e01dc6f283e500b6106c1e1804b0c5a3cc488785791821016e00f83e500b6018e049850900c6007c048840904b20a4461f86e1281e049c2599109061601dca2081110942126c4b185310f9205043068115034d04466f280770f9e11442e2801f09be0354798910f02220462217c42f087a1da4226825d1aa614546ae444d9a9614546a1443d84ea09a479a8f2f0a2a3cb2217cf43085e1f3412f8d70885f3e0c7be85151ef50a4636d842e822309a47ca81111b81024e00f809100c6102421e8657221219642e284512876113432980771bca0f940498de500ee02443e78063087a19642e284512876) (q (ReplayFast.packedGroup 6 0x12f2103c5b5040e13bc18c84b9a88e28a218cc5b5040e012c1008902840f081c405804b209e23ac36583250c61081e2da8a4e8237046c8c6804a823713bc33d856f001a046c56386a91365046e2b7800d0c8e16cc2ed88110ec20c642b7800d0c8e16cc2ed88110e8a1d8440687e1001a174418f807b11e2046c06a80ad06260f9c34f86a30cf2194c32a9085157e12b42cd858d08a212e41038c1508623a5c25346478b66191c2ed467b89de15bc33d85b50bb6203482a90dd001a16d42ed880b20a64384590467b8b6a176c40585d10ade199c00684bd8bee3bfa08bc0b3063a12f408b869f095a23d2333c2d70a09191e406905525d918c6827905318ee384c0c38dae8bff511c590457387da031419190710cda0fb414680c50c4903aea238abc81cb039407580228adf012c1fe83250bfe0f9c84d88a307361b9c37882ad05d617dc2b7886701e618c42b988e909fe10e2318cf5d206609cc7e4456f8b6a219c2778a4f1016414c8708f091dfe15cc2b784ff16f10ab619282ac8c5b0c6c76042ad851a0ab2308c67901e60f0a259c0c5096516ae405880d20a61dd487085aa8c1b19e44aa45ff8096379419285ff0c1a29c42d984ef28a2511c1bd820114c118362da860d1112414c870869114ed18362da8de507fa0a34100860d02162a62306c5b50fa622222ffcde5261216bc2ff8ac70b66123a2ffc5af1bca080424785b30d0a4f2457045af87c232b22cfc80b101a414c3ba90e117862d8a2c2c0ad0965160e277933281a304d409b803901a115fe19685812755113e1f88249089d15f63f787c125b90ece19380c50f0a513c57583b307360d6c40982390cda17fc1298579862a412a2a0c4ef17a91156056944e88531714228916d1b6217b42cd80d5192621ca1d9caf915c21ee457543b18b663be438742fd87be2ef405c87730ef247d43db879924990ad60c39166855b0f9c06284290766513a0d4c30d20d5033627d82b521b9012e27781a90d520334025800d1bca0ab20d4c0cd0096003429b89b5143e23ec31b8a731bca2c342d981a928a2042c405880d07422c0482990550d1613941cd939f0e061a9433d867f160e1ad435c85c50daa20c4368912d15720ffc9d393bb01250336025825505fa1d249908de5001a17dc56386370b922a0415880cd1e110bf612a800d1bca270c1d88541288e21242d7908f0fde0ac417e43c9a66626e21d8d0dd13850c4e059918481d34374563404b809603a418983b11bca13fc36b8efb1422191c2b7939f159d0ec618980e90dae284453183e100aa0f242d98ad486271b5c189804b1bca03a427f80dd1df603b43188255143a15bc57c43139bca03a402586d70626176c2ee857f0b6629c432b8a1d0fea211c424845109fe206c3f28747097214244138431228a0714a2084a28627202c406904f20aa195c2d983f907610b6e86e8b0c81d3012c6f280e90b6a176c405904f20a60b6c1898a2d146e0fcc1d8c4ff07610c4e2da90e10ade2d1c9a38b4085b7161402542d788a2032214fc5b5053e438494d8a8481d316d42ed880b20a6012c1fb85ef041e03540c380e389fe4f9a040cebb05b60b5a025c0e30096115402580e31bca177436b8ad50b66203c3b8880d20aa28445668647288e4a6c55c8a63018a2e94a278acb159e052c040404b81c63794025862d104628dc2b98b4e809708240718de50096143451b404b8b6a176c405820901c6379418980e900960e6c79480c908b215e45178a31145a10cc5f98eca8af316d4a2385db1016414c2c880d5101a1fac3f0820921c215f459f8b030b061ad43c843138b6a176c40690551016414c94d831288ab1b5c508857315990c4e542912d1401038e6f280e308aa095436b831288ab16d41fb85db101620348299055041e061c12a860d10ca115494d8a0c88ab16d42b98578862728742b98af281c737942ee880d062611541cd82550b3e038c7948ba515d628745798af908660e54765459fa0aa379436b865688ab0c4c6f286d70d0d0c4e2ee880d20aa37941fb85ef01aa1a4c1cd869d04aa4374189832716424fbc22a4313974a3ca41f1926b030e228c1e0831327de167c18a8eb886272c842e280c5233a0c4c098866700d2184234ec5dd101a415412a929b0cd51a4e12a85b512064fbc0858b628d0f1774406905504aa1a16a128ae08cd72a8c9f78a0c85af035416b8eba86f70f841bd4657a53629c21bdc3db14c90b5e16b837a8c5b1ff42b9856f169118364438a530ada29622d5caa3177a2c822cfca5308662962064d04f20a617149a58c7711d6166c064458781aa4e9a2c2c4ff1df515f6567912d1681157e65e89a10172270a2a0c9a105ba270a286cb4727de2b520efc6db03bd137618e8bda8143002c050417da2ae05f221ec3ed08790d861b0889489b300340bc44cf87c6161a259d0cd051a0ff4190802707ca12ca25fc5c51b65126e1fc928c815321443c088eb260a31dc2c886cb0cf2061c06a80a8886f0fec21b449182a2459a21bc4510b8a414c8278211041e03540c38db1235219e4909855e886b10dc21a856288ab09545144419827a005a1e4c70910921fbc2ee85730ade2b3472a8ace878713fc6d8437b826e3c0487f8ea6855b26d415689d086eb511c86e857f24710bf622a85dc855b16cca23429fa5362802132c4910431) (ReplayFast.packedGroup 6 0x2da218c72702d9100e36b8a1a82db2f7415d804f13160c9c0b683870da628d4223868314bd05b615d804f13161a2450d8a0b02da297c05bd3fb016d05b60b682bb85760bd62fb872b1e3d0aee2018033086a0aec914863b183e02b44bd8a1124ee287215dc40300660aec21882f50d061cac223cf1f28423c8a17ac97f0c6e280215dc7291e3e107c46a8661057619b417a8e9d0c32112a21ac72b080600cc21a8c1f245202b422385a903da3c7ca1087591e461a6434b86831e0a3c5c51684fd0c3245ec6ea8a2f0cda3bb40bc84330cb228c2223ca37131a0c5c37e4435886a111c500861712f1111e31b80b6886b10d45068a0112f2107c06b86790e6110d631b929b131a20fc8298de513062fbc1224431931a18dc50644038e56100a05bc5bb07c24a6c6788dbf107e212405b888d20a61d1c63b85910832209a201c32711ca3e5c7648f1f28423c8c34c86971e0a3c5c281863486db22041e3836c879306ac4854005827a00121d9d285089d0eae86e913108590e8634187ac870f0f9c92d42c3865a0732150c30d0541063635d852081df1e1c42b944a803303bc0c681010032012c0bc85690bee1c9c81d418d820213642b482c3003103be077818c85871c9c788418d803217dc3938f1e81df063407741fb874607361f881fa831b133c00c40ef81de147c00c417387ca49f2077c019009603bc0e682c3088215a42d885d91016414c20081ab1b560eac39389a923b606340b942c388020a7e193844681df012c00c81cd053e15a42d885d9101a41543ba880b0f5e0f9407785cf05862f0ca068993132e1b2c0c6838685874a6c4ca40ef880203bc1c78720853f012c00c81cd053e1b5c2b485b10bb2203482a8630853f15a42d885d9101a4154405905307560a7a0e6c401048a0c9c22381cd0dae29b456e93c90c6107362da867a81df16c42b485d9101e1dc4406877501de263c5e189a681df0eac22d859e81d7100c07740e997861df44259424803303a4025801902f215a407581178bee3c22075c04b01d605e416181cd0402045a116c703045a1ad44868366822f13c42d885690bb2203c3b888110ec2045c5a388f10756035409d8aea839b16c42b485d9101e1dc403d8117074207341cb8b62874301ec08b8aeb16c6062c2b842c3809605e42d885690bb2203482a880b0f5e073c4ee820113a21c244f383a1074606340fdc3951001073e2d8810a81d7012c07584f1039e157c0fd8ab5150216c4a2341fb82f2166462d41cf81d613c426c85b10ad2175c406880f0eea1dc49638aa3022f063408b40eb809626842a68244803303a40fd82c3003203ac10d83ff039e0e6c19488a2839f13c42d9944704ae042c58041cd839a073a075c019058613c402581790b6615a42ec880b209e206421880ea80330ecc10d83b3058613c402581790b6615a42ec880b209e2064406905504aa042c2e6870316664e9c35a839b233a006424e41cd839a052c0c384888767012c0bc85b30ad21764405904f103210c41d9820102162b5a1d9c2c309e2012c0bc85b30ad21764405904f103210c412a8aca858713bc02581790b6615a42ec880b209e206421889a904360eca0fdc0e903f60b0c2b485b30bb2203482a83c909e2488c203d0dd13210f2607482c30b6615a42ec880b209e20640fd83c90b3616cc2b485d9258a203216dc071218507ee27782c30b6615a42ea880b209e20640fd8407064216cc2ea880b209e0b6c40644078766147412a8a84876709544e342dba0aa16cc38483a10e2a19e420342c3809605e20fdc04b02f216cc2b485d91016413c40c84310ade18dc4d440e983f61614074413f827e10d2074c6d700964e2c27782c30ad21754406905505b60ab4074856927de17fa16dd38b09de0b0c2b485d5101a415428683ab07660b6a161cafd05862e1a2cfc56928350b6e16d80e8885b0c6c216458583f61b5c2d984ef149e09544059053209e1614218881915960ab4075458589de09542d9804b0b0a0ab42cf94471585167e27785b321c2511c58e42ad89660ab22c2cb4321c22b422a6c95118b507ee36b804b0c8e15342b4938b0bb2203482a86570ad21764406877518fa0eac33585ab0b3e0e84286858503f515369c58afd0a9a293a323c04b2716199c27786468ccf4e2c333867b8cf6062433fc4ef0e3119ee2478a9e8ccf123c53646478ad21754405904f101a415494d856e8c630dec38445fd8cf246ba077c0ef27a231ca16dc3ab05b5081e07682068b37511c53b456f88622064533443187f631f21d5c3f718f90c6627a85dc823713ec9a8411780f60e540e640f78636510a05cc5530de5012e025821b1bca045c08d8a1d0b6602e4006897b141e13c49a889fd07ce045c08d800d141e25ec18e84f10b664d444fe80b3266643741ef80f7102a2fac41f905b075611ec82786790e262854365829588a245142c9858b182d02e608b811b00960c941fe8319141e17dc05c89fd07ce228c1cd8a1305d612f205cd0dd10921d1c2778a1d0b664ccc1ef80b901ee07dc218814b0a2e285c14a853100db01b42fe43198632012a25ec31b04623cfa18cc02707fa0a3492c83e5219a080400f4207810e04da08bcde50b6a046c2e88207001a13bc2ed8319101a20444c68a290fc21d843a281168633046c103800d0b6a17442ed880b0cce)))) (q (q (ReplayFast.packedGroup 6 0x10c0c28767091e298a0c2c5b309b206142ed880b209e2064565421580862b542da8215091e2a3a10ac76709b20f545a340438a2216bc02140ab921e023c0a582b503c1010e2da804318f21a445834043808616d41ce80ab20da05ac10a843707f615ec274890f09764d3486880d50bf910de3488b0c815716d45398a8f05ee0f7ca2390dd150e00b4274883f086e158454540438b6a02ac021816b09de15ee2da85db1016414c63b81871869144655c8ad507be1e3a25dc5610ada2d2a055c0ab14e50f566ea81931a8e27421e5ca8f1baa2a121d8d0dd09ea4a0a055c24f132501662da80aa800b016400281f886a713a421b42e380120064508804b146616d452782559016414c5f78a2c830b13ec4d2404393a2093c58640098dae010c0048185138a2c1459c85b104aa0f941748b3d09f6176c405904f10322cca12ac009008606144e28b0104aa2f9c541425589ae010a0c2cb0502f24e740c2863713a2271ca198818830b09341d8939d160a05e41cc8a85151e206442890550e063cf43c440ab8e824a6a021c6d7001202ac004839b009600644bf863700862802004c6d7079606141f282e9001209540c2800d048a27741ea831510a621543d987a307fe173410c905f13a6061c06a86cd05c509560c283cb04aa0f94174c7271901095612a800904ae18dc54c4255879612dc0c2c00904aa26dc14484bb06a6173c41d89d301aa0fc486e883f0f3a0ba433c872703090d4e004825509760f2c58282450b620ffc4db828913ba1a0c41c835284ab09543a783ca84ab0f2c582800902f216c426b851109f60952288c257153109569a88255162d135e1cf832906650f2e00483cb003226021e5c0090796110400c8637140513561278a74879700241e544bb862e0c444db43d5906a27721e5c0191302095c5204365928230c432e433387fe228a004c4cf001106660668a7680131b5c004405785ce0ebc06a84bb25e100260cc824d07fe4c34582839907c607bc2e883b109261e242e68009001605bc65b823720be335c36086c70dbe1bac1b281e3079614442d69423066613545f184d70ca2015a1d8c3ff06521dea126c39920da05ac97d824d0b120e9c9d341998dae0662116c6cd076106660cc839b003208b41ea804b00870ffc45183e30b9a4e9c10c91bb01ea1814a27804321d90f5612b8978845b0e6c2e88a0d131a2e9427d822d07aa16c407885d4845b33541ff88a307c607bc406905521ba28a48ce822c87ab012c1ea41998dae06622b4c3e1033b16cc6df4199845200644c6804b14ba16c427885db10221d8405885cd0b0e18e2078c5690ac22962055c0191455028607885cd0e3631ec1da8199033a10ac05080ab0af5199e54a856115250c662b683188cc31b34345435f924e0d7a32fc9f5103227821d3c83303c50d7e2d8817886a317dc79f430186be0c0219ec3e705d50cee96586bb02ae0d4214ec32d04922fbc0c993da85030a2419e833b053a167a07cd3b7054500061d38001064e0c9458a8b0b16620f6c6df85bb0dae2b12000c3a7053217dc192866100022cec5bb83df01f24372000c325053217dc18582311ece197c2098397016e00043758f6504fe1aec86e828916a6211c5d08799275e2a32000c28104f2442400046619862489c10e922b082609b232fcf6708263d22318c1230c6109861308281850209dc12e8f9c85033d841358f3284c33f8c7a482611f0109b6136865f04d60a046ad465f9f3a09a46d242798cbe09e413a82771b4909e66bd82791fc5197e7a48f6105023522091c12311ee05b2091c4750902120c6c34001824604bc000426d9fc635ec1368f808caf386470381bd1a25191e6cc8db508de3632318d3cb1b2d18ae562823115bd17fe14580228bdb030c60045e99f4619da0bdc00702f5037627f80dc8baf481c121808b03c5158e03881e081b7023c9bd40d981b603642b145cba26e30c409845c391d6214c3d988da8b57172c428457585120c441a980d517aa15d427493308b3f0c4490a459b96b609245c44599a4e221522c9c5bb2831161604781e086472df40c98b9081d70c8c14680ea8ae303b4011456f89fe04da2a6c7f70b26171401a88708a4313fc457451f810a008a28ec0ad25f5081e27f82068a1b13b467e450382be05bc01144d189fe22c2147c77f17dd0a2e14792c0844b12bc33e828b0cbd088e11182250f6d112e27e844a893b16a498a445b89a217a2227d0791795112e22885ed2281111e1f083df13fd10d6280911e88630f6c1f08a02885b398486e440387c216dc6df42658b9209920b9c32702e50e862dd8dbe86b7170c928429387720a4c60c42bb87d62f640b1842b040903be5f7868301dd0ab6059927682db3fdc811847d1b3102de15d816d016e17dc51383df21ba211c3cc872714be0c6c76082ad13160094059842d147d0ab61928a3501f30fe41d040b7857602dc07c898b004a13cc51f83db0862297c156830b06424b2451a42ad804a28fca1288450f5220fc8278a491032296c1ad80ad018e02fc93b862b146a286c1fe82ac86b70cb41ed83e503fe507c0a58a570d764adc1a7838f045e314445142ad851a1f4a07cc0b707ca0aec19380c5055a07fc51a843114be1a0c07c9421062a3b0a07cc2c906b63c6402380f8816f0aec5058637131610c452f84030c6e) (ReplayFast.packedGroup 6 0x143426083a30d6e1544367805d027d016629b8352800b038c02c8339000a05bc0048043005a133c63c81d90ac22be415483110d060fe41ef841c81c7133c02c8339000a00245638059067200140b78009008600b463c8ac10ac208ea02cc339005a06640b583eb000a010c1fb81e9073a016414492fb015a038a0ecc5b10b05066601693a9067200140b781990ac20164016839d008631e41f181f90ca1066619c800502de16c42ec880d20aa437402cc059275200b202cc339000a05bc021802d18f20fdc29b805903b20e0202cc537033201621c0c23b16410c4e127898e8177263c1898380800b00b463c802d25b2086c05d802d000a0e740b583eb20da229ca27858b0b1202b467283532422078c61a88330072025401a87510cf20f1c08b8c5f06ea176c274811886eb174c1ba43c793462af456384fb125907666ea819300b20aaa05dc02d000a0e740b583eb03b24bec05d80c1080a25c404281e283b300b400288a703b2001410d802d06a705aca278ce526b606c429c41d99c1600b4002839d02d60fac836944f07fa14e42c585892422078c0c38035078e20cc184867919f6270c6a38b20833315846ea8b1a80b32cac2b08b2e800b001402c8199043600b496c89a283330164002802d0b5e4b644c84059800a086c02c9309131e4b64016405983b2001410d802d00b24c2496c898e80b300b496f9309000a4b642da899b05ee15842da81791342101c4cc944706a620fa002c51107aa16d400285d91016414c016839d00b2066454083fb0d7a31dc0c3885f14ed06662da85d91016414c080918d02f22fbc0cc405987aa0164002c3d50b6a00b41ce8511000a29ec2b0856d14fa29e425c8a8108a203248674005a5be0ce401681b30b6a0f8427d85db10162034829877520aa209c8e3851912022cac63b80050b21144627b83d489e316d408d43d584360f5431b8a6087ab00b4080839d07aa086c5f384f104ce12ea278ca6b0ac215b40bc8a69097330f436c84b918510f5610d83d50a2229821eacbe7005a0e7410d8ac109f61774406877520aa209c1ea814b0a361ad41b58b9f1dc512e665d8528888f31dc00b859087ab471c5d88a60870313c41ba40f1832619fa016c33901de0804267802d174a0f541c085b1088e00640788dd50b621a44511444780321a44507402d87aa0064267804b2716111c01684ef0971111e4fe83c5141d00b61ea84cf2716111c0168a251baa288a016c33901de0ff41ea90dd049e20fc0169053209e31dc47590eb0a7e0c949e98a468cd716d486e85fd8bfa511a328cab11baa2a721c0c01900960e047058a248c73336c40644b9803212e22ffc46d202d161e6d08d230a86363a2b4cfc9206e1a5c819451da002150c73843d58672086c07743198c0a07fa14fc5f90bea1b72077c009056a05bc00c84cf01dd03c62d880f10b0628a2077c5b1053e0c6424780ee863308a450e429f974a0a7c6be856110160c64827916514390a7e14f8a1686330fdc2d885d90556202c0c9904f22ca292a16ec8971a450aa686e8ac081df28340778a04853f29146ea8a5882df0ad4004808102de0aa414f84d9064e1dec20083d50b6a293c114880d24462ad214fc4d902de16d400c84ef0452297402a8401053e2822154c2b5001202040b785b5055217dc0bc84ef0452293c40690550d222cbc94d84011dfe29f43bd812d25f50aa62da80190d2228920fcc3dd05120fdc0f4907b107e211c42487b70f321d1c1958ce3217607e20ecc5b50b0505be0bc838102de2b0c19387670ef629b4200856915f905be28e82dd14d9038e86e83df0551020615a831900960e640048de501c60034193804b001a0fdc2da90e309de293c2f7880b0102414c1078187186a07840b78085025617fa071c04b0732161c0ec80e28bfb13a482a80a881c70fdc2da84ef0452293c2f7880b101a03548299055041e061c071929b0bf9161e2fb85f10b6a012c1cc85d10b0e41b45d0816b25f6163470d8c7f210a19e48948c351e12078c0c3810719f63b9c28b89f48b0f00347588437a0aa4a6c203431980960e641f182b50012161c31c8de5086e0c9c3bd83bf18ea08a45388af9119220346788319015a036c5794437845210da31cc00d0ca218dc31c4651931e4c84530463985ba268a2c3c04b07320ad400483d525f6076405685870c7212944d14639a642095c5634587873207642c3451d8a3a12922feca8105ee2aaa0ecd0e302d64bec05d80c108561fa404281d88b9f1a0c412458787320f8c20093928af7415c86e451f8116147a291c70b03c11446066898e897726cc5388be7158d129614483110a464372154c83f108e1edc3cc832b195e0aa221bcac7261229c21eac76709b10f2e144830d25c90ec6560856d157d0e0600c8a1885c7022c01142b580860ad40048ac90b6a293c405905317de2cca15ac2e300860e7c0048ac91672379459e83811665085667586f1094906162b683b080870b8c00484cf00860e7410a85b3030a0fec15a8767064e0f2c9118781101a31dc2c885db030e035427481dd03c204d40558085017a182a1e5c3cb150a2a2c1c0c4ef0b66176ca18871910160de41c080c9213a3a8215ac185042a010c26c82b51baa18dc4e342b589b2375415a83cb17422d0215acdd507f6158415581870a722a120c2c2150b66)) (q (ReplayFast.packedGroup 6 0x912071c5b50ac2160a066c12101520284071823b049e033405983748477229c1cf83e7211e26cc35d92cb107e211482787a9179626941f5814b08aa0eaa071c8a7073e0f9c0508005134e2b8412b84fb063a16cc15a80e30af608ec1fe86790ca6158445182eb15ba17dc13082f30a99048618980a904ea048417e82a19bca0a8217ec0a9062609d4090907f0152066c1898275024216d417e92cb06a620fc16b8178824316d4002811b024109d60cd83130152001419e84051bca1c9c0bc85610d7609d2202c0050152066c189833d07ae2384202833f84ce4fcc2b0833f0ee51016203883f06a60cfe16b8244867b437441f88490fde35f41228de505ae2772189c0a901420014202833f062637940bc85b10ac208ea189d07f067a0c4a202c98f20fe269a1f5c3fd07be10541858231267203e219fca65023616cc2d88ae11bca2b72133c1570971066e05480a1033615b419f856102f2229c00283eb09ee099c57943eb8ada22d44ea908f13de17f4965433f8142066c05480050ada158419f8179080a37941f5433f952227542788ad8867b16cc2da84ba855301fc32a848c84eb40fc99e903a833700141cf81831da23a4413a825d04ee34d475491791e0d060e9168c3103c5048626a8994822f148c0f140dd811e148c48740a9814202a445380dd10360e7c090808f03c2061c487815d07ce4bf40cd83d70552045c86e8df1107e19e4829821309fe035426884e108a610aa08bc1e907ae17dc0c18b5481bb045c05481210ac2229c1f3839f25fa243c0ae816901ba023c2fb86bb09de13fc81790310dd64c5c255418389de0c441fb828109fe3f7a06ec39f011e07840c380a1000a0ad40c18ead16ea1f6c07380dc83070ad41888ae107be1f62090c0a10152229c002811707ce0e7c97e8121103617dc0cd83d703060aa419f842307ce0e7c97e833d168208c41c88f48867f07a427a83d716aa4374144831107ee212c3df857b050209fc19f847b1fce2f447ec42a990362be46df8ace833700145b88541056904862b6812103070eb40a7caf304522b32090c2b504522daa054c1830552048405483d702020e7c6f2819b029e243c0a592f726dd053e1eb841d171e437444f8423029e33c220ec5b505ed066e5588423151237c40c2c32525fa19e41dc84a48307045c1548121015200141cf8de5083a243c2c2814b030e066c0c1804120fe130486e883f20a60612260c753154510762b683eb8cd619d2154c12101520f5c05083eb03ce1074154883f209e379457c8ae5106a0cb41fa8acf0f6e22e4257c325095d1076054924707d70284054811714d615b41cf8a69121e299c0a587528243048405481170142001420e907f0b6a0fac26082f7171513062b390dd107e414c5f78b78883b0d7c556856707d62a921afc56d0ac20fac55341858426035426841218152045c05080ab02421c9c949830b064a06142b0933b159d061699d8ad082430284054811721ba20fc827839f000a061457a8af90ace45942028acf011e243c192922d0bee04820c2d247015729b42b08a6a8153045c0508005083a02ac6f281851bca0e7c2da90dd288e0bdc424905509d21d1c9b7814b121e02a433a418587be16d454c8185084637c430882b4815700140508117083a199c2da839f06be1c9c9498325056a0fdc0558513267a3c7a1afc4c116da2dc486e835f107d13062da856d0ac22d9c5ba83fb015510765328adb07ba0e7c2b6856115b22b74047890f0b0a37940cd8ae1030616cc020841d056a0c9406d44b98b6a18e42ec44b1873e0782257c679050e12960799256888f0e7c97e443b864a45a220ec6830ae906165498185152110163098a6887d70e7c487808f0e0a07840a081b086970f5c118834a87ab1164093434b87220d2a1e3d2d30f010f1602484a687532b8441a82b4868b21443c0880d068a17620a7c02f029e20fc82981e9073b0fec111844687130684053438195b2159c56e435fa0a6413c1a2cb7b18ed0ab655d930914c9028610d80a10dae1d3a026c43b0a62483c02640a18dae02845828178814302845d083450b62086c00482ad09f60ea42ed42ad86be0d1410d82ad04ae29ca156c2ad085a2a121afc21b068a2a049908a8e868b16c436b821b068a0d7c10d800907b216c436b83811b7e26d21c0c5b107890d7e4e1855f094a27421a2c9a1132215044c942fd849e2a020ecc28903ce0bf2069c3911bb9028610d80a109ae034a050c0a101a7076436b835f03b20e0410d80d3160e1c9c1a292f91635034e36b81d90702086c00480d3023607641c0821b15121c9c1a292f91539034e4de899b07ae079c06989e087030e0449381d88703086c00486d705430d4c0bc41d9960a0e040ec821b00120a844348b99165616c408d42a1843600241c081e703b21b5c4e58245054226f21c0cb0503b22ac42d9800515262ab41ff821b1512173410c8a9d030e0cb43668249071907660ec821b20fe00220eccb050436002436b838103b2312a1c0cab506a7446c6be40d3865a278441d80d50e4e4a4c069830b282e19e488b89ca854327d44f085ab0cbd08ee27d933283f308c415041d98ac205e20ccc5610c0504fe1c4881881c70f7c82d405d8326141c2da81e909de17542be91fb1016203442484b1095e414c3f887e10e121c0c60685490a8e) (q (ReplayFast.packedGroup 6 0x38c08589dc824304842ed418580aa00340e78178801b012c006804c81c74b7c071416f809a0014510898109ee284a071c01901c61b5c0b7800d02f216c4071810b0011038e0b7818500aa00340bc85b101c628444bf84fb04aa176a071c16f00aa00340bc85b1030a038c0cc85f10ff1066602a800d02f216c40858980830b4a8c0b7417188021c9c950416f82de11040b7804d02e2280450f8be70dae25fa0b8c16f0dae01340b889ff0c6e25f20b8c16f00120134002843121ba0a2441f817117ce093c2c0924f140905c64bc81e7249e260a0b7cde5009a00140b88a21142628f40b78a3882e301341d681cf143105be14790dc829f145476c40fb87660e441c240f187da07b415c80fb048607fc2fc835481bb0e441fb829c80bb1624102405580ba16d402a804b003200b406e810b1479037602a802d0032017406e80f1147103761d6805d80aa00b40258019029e086c17d80550032017402581cf01ba29720a7ca19039e284a06ec04b003208a4519405d81c60024509405589de01742da8054815707740f0808502e10176026832701b60f942128447255a01740a780ab02de061206dc39f0a42037406d4185809a0c9c1f28425088e4ab405584ef00ba061494d883f1092413c3f78bcb21b22b3a0c2c18515f102ae1cf804d064e0f949498447082a0f0405e82c7077e02ac0cc8085180a05c429886c30bae371a0ccc04d064e02f41cf805d03c6183c0a580ed026202b41f0946903ed04fe124813e830b2544275405580aa01720b7c5b10b66206c066907f15c102ae1f48c7480bb01341f2832700ba056c06281ff0e7e02a6098815d01010286193909b07823c32040c0bd0ae1017602e8339009a0f9419392ad084a020405085b50152359c55140a980ba0ce402683e5064e4ab42128081014216d41cf84ef03320f6ca128dbf107e211c3a2816f156a442418a839118cd0286538837b03390206026832707ca0e7c20a83ef084a13bc02e8199150a2a3ca1285b3107e212482787ef10321c4c2ea80bd15161b2c2e28bc7030a02a447982e30c1d01762778199056a01340508327084a017453285b5033501760268327084a13bc0cc82b5019a16c402e849b154501760268327073e0f9420a83bf18ea066404080cd084a13bc15a80a1015616c4277849b0b6213bc026832711a22ac418a85610baa017440880ad0e8a036c3518655155502ae53880ab0d0608b20cdc49b1531066602683e5088d061606d820708bd05be82983f703d20cb460687b705aa0b7c34f40d3865a034a09fc6cd027d05961ec833a824313bc05b411b87e20f2a07dd201056d03be1f392fc810314dc04040eb8b6a164a072c2b51675038e19c80ee819b0ce40b740438672010a05ec0bd051500660d9801881930f6c13d40bb87da1ef2054ca890ada2a1a050c0eb00110136050804d01522e8405d8005019a16d4527880d0eea10dc96380c8819b298431b89a28193042c53a40bb81520324002804d014202a45d080cd0b6a038c1fd8a4f045213bc40684e50bde415433c80d501764a6c53940e382162c5a066cabb14c22b1c1ec878e809b382c02640bb87fa0c9485c8446809b4c2402680a91742028405d404d819a02a4050800501c6023c0268ba10e4e4c6c15640e3819a0284002839f1bca1c9c788818326360e02026c23d226e48b402640cd81522e840508005073e060c066808f0c2a243c0f0816101c608d416d913881c70c94072856e819b038c07b8325019a16cc17b8a691eae2b32071cae115b216cc17b40cd94e22b54188933a819310041cf872702c902a606480a901422b042da800502162c42064c0a9019a16d4071810b114e0e7c2da8005162e046c4db84fb0bb650c4405881120a61f7463b8187019203ec0908b0f0ac20b5c58940c9a0a631dc224854301922c4a090c4fb01f62c3c77d81e1092e3bc208dc005114e2c5c1f3839f0b6a4bf415a84ef0935038e06680a90236048415085b50ede038a090c0a9019a046c83f81211bca02a4066811b073e16d4050800506be29f40f2819909ea052c4878a78824302a4066811b073e16d483f8a81259620fc8278bcb260a0614539411b8b6a00142478a7481f713ec2b682a881c726444e180e307b20cfa071c99113760f642b68266819b02a405080e3134613ec06683e7000a2aec2e8839f114e2b1c2d992cb03ca20fc42383b10ac2413c3a28ac317961f8c55c83fd0bee1054175830b0d461a7c329867904f2098435f82f30475038e05480cd01420f9c0028abb073e229c97e8ac7157216cc6b340cd814202a40028abb14c203344d184fb27e61dd44068d7d0bb62b0c2d98de5158d033605480a1000a2aec530815707b2079c9658199107e2b0c8278de5157a2b1c19683f50b662f2c3db88b9095e2ae2054c0a90142033407188a71036093a054c0a1019a038c0548005135a275c45389f507ae0f9c1cf90dd084637c442389cb0cf21e641fe88a3061608c41d582a3015a0a1c84481ff0b1216340ae816901f63362071c0cd01520284002811b09ee038a08dc9ad0b6a0bdc86e89e9107e046c0bc8de505ae238208dd05317de2782071ca6b023616c440d8de515e9033606685b50242066c054824f01c508ee25a908481c716d408583df114e0f9c00289dd21ba37c441f8679209e23ac36580e3052a) (ReplayFast.packedGroup 6 0x2a40ff414985e21a6434d904281574a6c19d4037817a022c3f4815b015616b401b80bd0a3e143c04587e9182a130c46983bd079e05b44594037817a022c3f4851f0a1e30543fb80bd01161fa4055851f0a1e30540ee815b0b5a06140428027128248042d2803709a60c0c25780bd0a3e06140a48161128106161488bc682c302f428f850f01161fa4013815b24025004a038e5305820b2498e81610b5a30542d284d305e2061425b83b682cb0e440b244b78ad21a6423a9008876f0c5411442c9877e10520a4c0bd0a3e143c04587e9010a009c0ad813505924804a038037263a0524a1740378a1e00da164c0bd0a3e143c04587e9010a009c0ad82c9076e4c74304803782c200dc2d6854f18290ede1db8e04896b0a5419e8825049912be04290b0888b127c01f84448857071421544a588f6421c3e1445b8b4e116a24dc5b903161c7a24bc3c12812073a002c005284d0c8e0028322891f00142cd4001800a000205bc005016d1236002886a88ab00143e8444f800a313a027c005009d111e002928e88830014a1b4437800a4e52218c005274110ae0028842884300145c2441d800a289a203c00513c9101600289ce87d7001458543cb800a2b4a1d9c00514690ec60028972875f00145a243ad800a2a821d5c00516c10ea60028b7c874f00145c4439d800a2e321c5c00513e50e160028af68703001452b437b800a2e021bac00516a50d7e0028b9a86ab00145964353800a2e421a7c00515f50d160028ab2867f00145ce433d800a2bc219dc00514dd0c4e0028ae885fb001456f42fb800a26c217bc00516290bce00289da85c7001451f42df800a2dba16dc00516e50b5e0028b7685ab001452442cd800a297a15cc00514150ade0028a50856b00144e042ad800a2c7a155c00515890aa60028b288543001453f429d800a2ada14ac00515510a3e0028a9685170014557427b800a267a13cc005131509d60028a8c84cf00145ab4261800a2bfa12bc00513f509560028b5a849f0014598424d800a2e5211dc00513d908b60028b68845300145a6421d800a2c8a036c06d20b900560038013002a1f120fbcd3d0e6a3c420f2c0cb22a5073e1da8e38833b01a422e419b800a18dc546416d82565022091c005024501b632c806c82472c549658b2881e318c409180f102da11e47fe40f1890a300a02dc0a300b50156002862a8023012c0bc849d000a08740258179073e1f8c39f83ed03da067420680f100220d0c28281cf2112162c2c48055034222942584055905e1ac41e982cd0aaa1aac29986f68023012c0bc839f0fc61cfc3f98011017e015484491450b1e066a0cec04b02f20e7c39f83ed11460f040ce85050332073e3f180bf0eae1fa44268874833b0e7c3f1873f0fe6067405f929d1ca106be1f6882f0eae0b120cec73f07da1f8c45187db07821f9a0cdc3ed03da1f8c3ed80110d6106669548e50830b3adc74f826b1d7d05be00289db13ca4b544f94121800a3ea47128fa510863e9a02ac3ed0b16143c45f861e8097012c02a816b07fa41b42bb8399289e162402c83a720bd016602580550aee016202ac04b2626001402a804b16c217cc4538b15085a2dda085cbeb04ee3b5202ac04b07fa2e84085839f114e228c1858055009a0c2c11893ac809b00141ed8b1f16522cc435d804c821717cc02540cd8bee3a5202ac00507ce27cc4e0823107ae1aec96580f9108a211c1d787a90f320d3c96d82a480974a2c002804b00aa03944e78025800a009202ac0050096229c02a824d16c22ddc25b881908422c5202ac005114e01540128005136227946ea89fa80ab00144ed8b6115be2ddc06b868325dd013673087068097012c31d800500aa0f6c02588a702162e8406681210b6e2064428905525960132090c005096e4c8459840cd800a2e240668b80821700144fd91651742214488889f280870014021404ba516012a071c2892771012e002804b15a62e844538af715fe033696585b7089d012e002804b00ab2e844538b5316b64b2c41f904f10322d12025cba1000a012c06b85b907b6229c02692cb107e414c6068dbf171101360028dbf1735012e00283db139e26c45d085b9114e27cc4fd86bb24c22f2a021c231163d00b6002821c8033414c1ce400580320012006c3971d1100160068101000a00b402a804c805b010c025802d001a040426c84fb00aa28e41fa866080ab1f5c021404d843605ba021c0e30096010c50e821b0009010e2da80e3009600b4481400d80aa012c021804b000a0334025804d12fa038c4c692d3001901360258005009a033610d897a809b012c0028321051a0ff4071898d0b661f4c4058120809700142f9804c8087012c122400989263282002c005030a0022002c055000900362da8344800b038c006938b033213ec06685d1149e202c4068811209e41543a2810b000a00b41f48043062e095c31b88b714e219e4381816b0e7e41b41cc92fb0d6a16242c680ad017e0da41c581af12e2114c282410b81c6042c1d44199819a038c4d98229134903360cc80430be2010c114802d019a16d4071945107c22e844d040cd819a010c01685b503362f2c341885110ae33ec3f781871afa488c29c899a8337038c4fa80e3019a010c1fb85610556064c4f341998b6a06642f8819a833316d40cc819b82160ad20ccc5b50452))))) (q (q (q (ReplayFast.packedGroup 6 0x61c74b8531091a33ec33c910080cf06cc10481d500ce213c29a914d22690486012820900f605e40c581b302420d7433b8f39024904860d98d1b024244d209dc1b303da04a47e9806700d201940ea86e50ab6113c7188178825306cc5d582351a5a0bb40a28bb51a35036e00a832501b60c8415a83df07fa101c1c8839505e609e4267825707ea1c2441f9053209e2064122819f05f607a46f888eb0cf20de41b982130f6e0354143854d0611036e013832105dd03061ee879b054d009e209839b0059002e192832106160304209840f009e0ff41cd82b507be009c900822f047a08fc17582f3001617e413d839f066e101c13c83d30f56036a060c0c1064230c491592e7279a09b2060c22f064a0c841fe830b0182009415a83df18c204a413d8709108e1e6415282a3015a0a1c1b0944e82530c940128321056a08bc18593c081830c842fb4015802a030436b83ca8183030413a8015064e0fac000907b107e413c0948679260a133c12a4129802a030413a832707d641ec41f904f20a604a400084cf004e0c2c12a83fb0b761c4c365815b027613a41d7881904ce1d740a3415b8caa08a427f85bb07f61c4c36583af220a2064a2b842904cd051e21484ed045104a600a839b0001030600a80010736005400083270bee056c1d9800f07960f8c06081ff02ea058c1d78395031239b440281468183005400083270bee056c1d9800f079604a406083af072a06247368147903a051a0adc32725f60e640b5812901824a540a3d41522b609b200ac405002a013a09dd0572535011e0238235218644e200ac01504ea18dc2024121a7324e4200ac12107d6104420980150e7e004402592fb02d6099c05fc0bf0fd230d200ac405076601ec01280e5072e3b5469682bf002a3f4a090c299065103f6025849d02f103d669c8db90206378a035c06b05ba071c0e28d1080d7347473581c31c11017620382f307ce017413c801104060ad41c586bb259621143d4834a80bb003c17d840705e61ee41c5802104ae170c7bf86cb10ce05e2010c7270059003e1ff871b001e00841f38cdf182e162c2e48b0507fe46ec7e9917100d50086010800f160a02dc1ff85c904320ac431d83e710f207fc0a586d7080e0e543cb816e8043003c66f802101921912010c021001e2c1405b85c907fe46ec66f863b00ba04ec0a381210bee057c07a860501fa05561d787b901c9051e209804e82770f9c007810119be017460b858b00d5048600785c9056218ec10d837480d750d4199800f07fe172410c83e70bee0e6c37882eb006a089a02ec101001e0ffc2e4821903460ac48dd863b07ce21e40ff805d066630447bb8505035e1eec22883c480bb00840078b05016e1724158863b06420ebc1ba87b90f2e0392010c00f19be2c1405b83ff0b920864158863b05a2024c064805d00420124023806b009e2074209807b1a7e494c375842f06f501ae1ff800f0b92086443c8cdf01260324080863b07ce304426687bb094e141202ec00f07fe337c04980c900d618ec09081770b920ac415482ad05a22c1405b821900ba207417b807b0492055468a41218c76003c2e482b105520ab41ff8219030e2c1405b83e703fe05d40a582f707260cb41ed86bb069a1e943d782c2819300ec01c944e80d70c3c9df81010ed501760078cdf07fe024c0ba8833118e01741cd833280bb003c66f80f507fe17248dd8605160a02dc2098124801f1b5c0bc804b289a1ec402e816107ce17345d7800f03fd017636b817900960ffc1f3806b1f46031c02e821880d71b5c0bc804b016e086c31d806b092651343d880c9080e32cc20240c987ce00840a0800f02420172010c021289d01ae1ff878d07ce0ffc0ad80bf0dae05e402580b7043618ec09d870b00d600843ab843d080e10140a3838b07e20a1c2b280c907360bca0b0c6d702f2012c1ff83e71f4647643a1821882b708140ad85892375057e76a8d390382386a0adc1ff040a42fc1ac400f87fe4e9c00782188043040405f83ff018e09940bc804b13d612242c491bb035a051c1579435066604040bc804b0de209449cc8020828f0ffc1f381ed02b64e9c10c8147001e0f4c2c789ea82b70ffc1f385890b2e07c44f5412187fe46f43ab4117a56248eca1240db865a05449ec40a98bee3f1203bc04917fd00be1f0929b113e33c441f802f20a6088c10784190421018e08b8138806f018c2e2832707ca0e7c20a83c1017a036c03b81dd03c2222c042860b006d01de3f4808b018650f40f14063864e0f941cf8415080202a497e86d700c60cec1e5834f08060982031c32707ca0e7c20a840101524bf40758063074e0eb410b83ae80c70f94193839f082a10041df809b25fa02f40ad802900c60954366826680c70e7c19383e525fa02a420a840101b60f0416380eb07de018c94a909d180a094c0a5864300ee0a54191916680ef0c546b5406387ca0c9c1cf841501b6100497e80630cba1a3431a81e303c2394438582d880c70c9c06d83e5073e10541e083bf013602f428f80770dd618d49ea806280ef02f428f808b010a0e7c19383e525fa105420080db07820b1c4a080770332090c08e812b0bea44a41ab40778366057c03b8315024101de124831500ee388c7b9842b1ed9056e8cc829f0dca19744a080850116090c281889881531cfc0ad80c507da) (ReplayFast.packedGroup 6 0xce14a80cd14d202fc14a80cd14d200cc55380bb1556029440c885120aa4b2c1ad8aa481770a540668a69174600cc553841f0176281c5df845b154903360198aa7052a02946ea8bef15561e0482a80cd264e509454840cd852a08240198aa7014a37545558729079100ce0668de51556035c4cc8a690c2e2a1c14a80330163033c2fb80b11b71035e21a8294819b0a540528b05140e2e8c0f785bd0686033455285a70a12131c8a140cd852a1ee405fc027152102ee14a85c1019a2a9405d88450f5202949938401261e2a441f286bb0696005205dd2cb264e2a42052c0a507521cac05d8b7f183e133c11580d7153502ee1d480a5047a2cfc36b8ae325d6173c54d40a5814a0ea405d8a9b183e2dfc0078ae313be185c0198b3e814b0ea405d8a9b183e2dfc0078ae307ce16a491489df16320f7c30b831d167e0ff42df80bf0b22035460c8293250e029433c8cd8817f0f1c58c40bb93be02ec59f80bf27362c6205fc0bb167e277c05f816b0e762b8a0b5c3a9004e0d6c06bcb5d20fe2de205fc3e503ea277c1d48b7f1bca10049878099148601ec05f9445004e0d6c2f4874d1a2502fe52183a912ca37941b781971a3502ee1d4872b0176496458c40bb97ce277a050cbef0679017602e8056808f028405d803700ae080c02380bf02d6002c209832100ff01fc1898617074d01fe03f82fd04c20e446508683268101fe12480d70c2e01fc652416b817600dc05f80470406015c0b583fd027d05ae05d8037017e011c02b816b06260e9c30b83ae82d702ec01b8057033602ec01b80570406011c05f831f073e09240b58261048a1a0c9598ec282d7092418f80d70c2e32d403fc39105ad011e48983210142104c3c4807f03c6001c023407f814200dc10189130e4e002c1858b0502f202ec02b8789011a01fc22a82d702d60eaa09fc28d0c6e0cec147829d0fa6034e41f942480ff0ffc2e68219030e086c01b8b0502f202ec02b83e502e24ab4185800b00fe0e441d483a70caa034a03fc07f0caa0ea409f824c80ff10c406983a7091e0934196838300fe0a0c3da40d38d06034c8b292370751080e05d8037004a015a0b5c4f90caa080a05fc727014102ee01b873f0022012c0b592fb017e05e2050c04f04e60284008823f02d60e6498683bf017509ce027803700ad091617e8391073e3daa11fc0571272004202bc27304f6101c11f83e5160a0ba4956824504ae0c2c00586cd10320924132868310aa09f43d18056847f09e4203827b04e60a641798201080a133c12b826517960e5412488530f6643ec11f429986720084139840704f2095c7bf823e84f70ad4984827a84fb0fe42cc871684e70bec119825707f606e413d4233899e008207cc2330d7203e2136c4050016142a021c043075509962db823e848703fc0bc423f81fe09120d7c2fd001e0a3a0d6c3f303d21edc143862e833f1cac11e417782ee06b40cf81af1b1d08f61fe832508360ee41fe832501e614048df843a846f03cc2808134846b0b8c25e841c8447088c11a8f3f04fa3d8211ac27704de3f32111cfab1fc609cc7a442178b8e01249f640b18162309a10ac5a7224508468d185e682df05bc73a8fdb0376363a0b7c16f1cce06f46b9416f837e071c68f40ff801e024e0b7809301fe08446f2829c84235094423874503b2086c13a41d989e61a0c45b41a3a0fe0ae43dc83ac82ab0ecc0aa83748127024c147816f8c6e03fa0a9c15305bd02c605880b3002903fe36b800f04f62c1413c809305e605440f383ff07b617240f78407065a0e4c95b816f0d6a14246f2825707ea337c10d8219080a068c295858f03b20ad41f286830e1203fc1e6883e81ff0cdc35785f90c0e50ec8a284cd09b608ec33684ed2059024e6f286d7004a0ffc58285c904f2095c66f821b04320354049840501fe061c203800f04f6095c1ff813b06160f8c1ca82490d060b9c1cd879f0f4241543d991c707061ad419590ca840b145c252420390321a0c83e41ff86fa4f920f8c3e9064e17b411b836d05890706193907683730f841d0802f8b7600ba0dace691aea06f47ee41af835a11ac6ce41ad82ee067c24084691b21067e24284830bfd06660a9889e82ef191c6da848708e240420bace4b1e1606fc76b41638b163d62099c3b51d1501de3118076810346741f480c503fe058c040813307d202f45d681ff0c0a01a48d5416d838e39120b0c2150469057e32b815f036a070c722415f9a6a06e468d415b8dca45120a3c58d23c9051645590e682770f8c6aa41298dd64db2091c1231ac635a2091c8ef08fa11c47d94121a87204847dd84871f79048623884731f8d042e3d187fe81b7140433940cd8e4a490a017c1e7005d019e2dc8bf90e5e1e0403c87751ea2078a013c72b118d005617a82a0801b469c2b18526801700541fe8321064a009c06d804f001a002c20e8067019a1c9c0278ba1024620fc82782f705521aec00782ab03d2012c0bc83db0822093c1fd88eb0d960ab41c8832d256e1edc0a58287289e078c30f8ce50192451404a40cd8642002c31b82a080cf009406d400b804e002c190830b07be17dc08580cc801b0c84192800b004e013c208872700ce009410d82fd00aa0032033c07b0412019c5d4812880cf013c0d9807b041204ec09080250132019c37286eb0932128424f855b2302)) (q (ReplayFast.packedGroup 6 0x4c1c1d0810b10a900c61ef828907ee07a408d842321ba09fc40483b1074e03e441f87ad00621e7411287b70d02036208dc79910d9036608d832f06620362117c22b0d4505c6000832702e237941cd800b04da31e40008ba500161b5c21b8325064e44241398265045d09ce16683a7091e498a132c3e107be0052117c6830dae37c438487ad055505c600084cf001600041cd83e30dae0c9c21b826d174a1b1c63c844704ca08bc1b3832b04e6093c0b8829c84e7113c75682ab1eae0cea136c6d705520e14211835e84cb099400a833b053a338c3ca930684cb1e2c12785cf0555097e455924a847f08fc7798f07036a3b9212bc2570412087477d42579dc6062c770424d82ee3bf2122cf111dda087478b423f847e07bc10e8ede847f3bc40db8ee282334f8c27e8118817f163405f423b8a3a3fba086cb510a610246048810d031605dc7c48fb704b63d4a116c31b1d0d006e23e801a8457195400d422988fe006a10ec47b0035086627c801a842311e400d420988ee006a101c483003507fe2b5801a83f711cc00d41f988e2006a0f7c46f0035076e236801a839311ac00d41c788d2006a0dfc467003506de232801a836b118c00d419b88c2006a0cbc48700350636242801a8317120400d4067801e019a0bdc61d0889048e1ef82808027004c0bd41218036048c864812082ef11d400d417187c2210483d40e381c606d20b5c04f00b9055e012805c82a7359429e853b1cc5052672d8d650a7e3f0203ec07d003504be0a48fcd05e21a547e7412d8e160492076c1e3024a02da035c3bb01da01aa066c1db0199038e07181c7089903c607884ab00350456276801a81db06dc0df81bb1a2d038e6cb81bf1a41035e03484c3042a1172067c1ab089e39fa060c1ab089e397a058c4cf000102be14f8cb8814b12a40bb801a8143235c00d40938866006a02ec05d099e095c049840700ba015c00782fb0736029421180a1056a214c02387b304f206240fd8dbe814b09b402e40938b76024a050cbcb260e024e13282fa80ab0aac1ef83e70622024c02a82eb00020d42049c28906220bec059804f10121c9c189879306fa0982033c0330796002c1fe82b280670aac189831107be07fc267826080370294049806700661cac00d92c70142024c94889d48037006c0528067178600ca050c0a1015e02940338033003620b496389e8815f024c39584cf01264b8404985a707c61b1c1cd86fb0dea18fc36e83350d5a3d041b340a580ce51a401940a1886a024a00dc01b016d024e050809304761b5c19e80a507e6019c019872703720932050c09304761b5c19e80a507e6006c15b818900ce00cc050824d0b9e16ec114800b09220ff4a35822c8143024c11d86d7067a02941f9801b056e0624033803308020c1c1a993eb014216e424d822d0f06459c1ce83e328d60e6c3d9814b0d8e002c1b4832b0399024e00d82b700ce00cc080804f08aa054441387730e4e414c827824d00ce029440c912d06a6024c19e401b819e0e7c289801b015e033c058861b0cb618049448589190502c60679293073e019c0608417064a02c2060c0cf073e02bc353801b223e4a4c03385bf0a0249442f38c83065248d42c5858d0b1e17d431483e502e24c3c8d98133071250b490d93f08037033c1cf8513073e033c94980af223e4c9c36080d700360294013930d07fa038c36680290c9a0302071c06700662bbc2e78b4a81af1b14067930d07fa02bc88f9293073e16f4925858b022a030410891f10df1030637081d5270e0d8c097803d198d02be033803301ae08ec06080cf26861de43cc80af08aa0f7494981f90015035e071833d0182033c949800b01ae0002071c0cf00ce013c36b8056819f033c395806700662c1405280c106a641ec41f904f10321c9c12640cf8e4e1cac0338033018241ec41f8cf1067a0f8405284b5049a0e7c341837f17e6002c14d8eb68183011c10e4067a516003c19e8067067211540608229019e0c9c10e80d78846133c12640cfa516003c19e80c10452019c19c845507ce02940678047018a02f415b944f0632062407681310f8e0edc71e40cf843a17dc1888ec081834a2c033833908aa12cc192821d0bee18b2033d28b001e0cf411680670476013c393824d07b6509430b883f108e08a4005879907fa1f4c143828d09ba0872033c22d001e0cf400083db00ce08a41d080210499019e05283db001e0cf41c383fd0e4e50949ef824c80b338d47bc401b80b200cc033801b174a2daa00dc24d00ce006c1ad8af28037006c5298b93031616e4126805900660f6c2d489eb029602941f98393065a2fbc0e487810f061e9c3d9834904be0e0a033cb8f1726006c52980590066159412685a9001e27ac579814b014a065c2dc83f3072a239a02cc01b14a62e4c126805916d60e6c0138af3031602940d5829680b309345e187730eee414c3f6818d171e0d6c5798bef0149006e5c9824d00362bcc88f90d30e560e7c2748059006603044f7830b00ce2d3c1fe90cd261a2c948ca8b6a81831404126405980b204b4914401b849a0ffc00d86d713de02940078033164a02bc18e80c104362d3a060c3e103ce0fc414480e30b3e030435a83410656052c5b583e307320da2066c15f016d02fe2ca85e6800b001415c82e302ae0e02002c00502a60a3a05dd24b02f1) (q (ReplayFast.packedGroup 6 0xf9c0908ba1063e011c0ad8219049a02a20add429211a18745ff816918850486080801102d601e400780b700fa50a4846861d02422ffc8a6804902bd0486284815a80b701e49c081bd033d0106209816a8023040492a81af016e02ec020840b03a6012c2d490e70176177c92a815d2656004491483e703da4f8c60c834300b501060d780b7020201e402585a921ce02ec18f85df24524954020801121aa2e8499583e703da07843f480a327c60d0c0e584c90c3e103409041afa23e13f403e419f9ba2042471e416da8b631120a5c079033e06ec0b640b3835e052c05941078c46041a140c1970036401a13fc2811b45095e10181c702ee3602126c22f0ed6002a0d6ce770a7e4082022c045027105660d687728127024c1ba4011a6560042017c3fb005d054e1fd849a823304640ac844a8293054c0a44231849e08c416b415182a202c403484db049a00e412b839f012d095e0a880b100c23c2413f828b22f2095a145cfdf02ee3f6213fcf5502ee3a3a12bc25d1f2605dc7c5424d845e04d2058c24d016205dc0e38ff0849b40947ff819b203106de131826f1e6505460a8822f094218f486384cb22f209fc126825682a313fc2658150833308bc09c4151836e05440cc81ef1fe106de7ff9033036e406213fcee7036a3bd213cc4c91a1509d66fa825d1bd909961da926884af3ee47df81b51f9109367ae825b1f3109161228d351dc606fc778424584f2006c0fc8ede84873b44696801b1d9508f611e81f900363fca11ecd95036a362a10dc1bf203507c60f88ff51b0607e47f641f183e2006c0df900e83e336340da8d96839717845b2418d831a068c8649032837302848e681b883933164624801b024506e60dc81c903de07ec6cf41c99b26065c80c40358b7a1fdc01a8cec8373369481981f9203906a637880f0834708441018ffe815f30c490f80af243906660a89004830f34d40f78d30827f40d40c69026825b04b480190270422368a096c12d1ff6080c6c5412d82ee006c6cd41239a6e09fc69a40dda40617ec09c4057823a04b2027c2450bc2095c11e4021852a0084772819b1de5008610481c91dbd005631b800080130b4400581ca8003002402e804f04ea086c19d83fd0042099400a8001075a4b7c091404f8012017401080150002013c1868ec8809f013c1478021002a002402e83ad0e4e0a7436b87370675013e004805d00020f8c1cd841508020a74027833b004200541448265075a0dfc9f2404f85a2008400a800900ba00041d684930351008602382b907ca002402e80010dae0cec0d1802104020e6c13a8ead263e0a72010c0470572002402e86d7051e008413a804f053a0eb419d81a3225a4ad4161404f804209d4147800900ba0eb43938de50d120d1406e833a804300841d6800900ba086c19d83f3008e0ae40d183fd051e0e4c1968001225a1e0c3d98383048e4622004c02500120b441fe800b00ae013c1f2927d027d013e00a8025051e0f5c02b833b00120b4400583fd075a013c3938123853a4f4c9f24057843600260c3833b04ea00941478101075a015c09184130011048e13a8317030e0cec1d683f1004a0a3c0808199053a06e415c8047073e005461d81231d6d06e67bf8242833304040c3833b0e4e015a0c3c275009e185c393829c8043008414e4151843a06d480e414b8556002c0a5805580ce01520a5c00b27360cea059c2ab063a052c0598dc282970aac19c913701ed029e053863700b9029e0fa80238dae068c0dc8023033200ca011c6d70372068c0d9844f030e1424984889f19e20aac0a58151015a02f417e81f102ce029c01141b98dae068c0808189049a11040dc83a6849b06cc36b8de5089d068e1d681890675001600282b9070241fc1714005800a0a2c0d183ab051e18dc416805d0ee61b5c82982fd049a44b416d8de50919068e00281a30517227c14541438c0e050c67742959dde3b840db8efc80af003c027805685270ed48bf4283a89e507c0c042819b4e08746c5427f843a34ba13ec635047d09ee6d18da703de365213ccd31036a34ba139c09b02521dea126c2fd17de0eaa025c04b02f1092611f80490a89035e01f84430bf617d406b423d9dca0934783422f886a000207dc5bd0b4e179c28493ed0a5a189c37686df01da332407d422583fe161a0cfcd2d1da206f471f4171980a158c128410b8c6e06ba07dc44320d2102407640bb8b52012c05d40f987c60e64437403395ca03e457c8385183e29ac1f0841f0cf200cc4d6831f250d03e61c2872b006603ec1f1839b01f22b3c100886e81f300cc4d6831f07ea0e14341824901f20e941f082e514d61e8c24e885522ca2bd207dcadb07b600cc4d6831f01f608ac5f540fb9a520e1207cc033250e26b2019c38500662b6c07c8ac107ae03ec57c831b02161cac11e8acf0d06122a085c3851a0608aa07dc38515ca1c9407c8ac100662b6c20f8965047a19e436580fb159d03e61c292af14d60c9c0198adb033e2b3c18a872b21a6285c0bf81511c4d00ce267803314d60e1457c80f915823d5c5678325250100ce1c280f915820c6c91485a9057602b41ef90dd108e1e643a292d700662b3c192820681f30c9c940838481b3045496440b1a02606d47fc4033822a08ba000c17100020c9c185800b0dae00cc1fb80b100620ab412782490d06) (ReplayFast.packedGroup 6 0x62472f914d006e2e94018826c806f0c44144800f0366016c056880880270fac005805d045e17dc18a8ec0801f003c05b839f07ce002c02e92fd008e010a007c013016e0004005805d045e00dc1cf8425008e0ff496c92fd0772017c007800d0016017411782ad07560d949e680f6801f002c02e822f009a020c0078231045a093a007c0110016017411788190b6e214442b90550f0e41ec155804505ee003c606404d809a016202fc00d00160174117805f279a0d92026c9050099016611882d702ca0d7a026c04d05ed00de1cf800b00ba00dc006800b00ba08bc2128171128202bc32e4043801a002c02e822f0086094c12885f52152001c120822280870034005805d045e010a009c00d0016017411780b7073e011c00991090087250432e808f21d208ac7ce8fcd04c63f8a009c39f0016017402392d90306003411785f704450036021800b00ba08bc8f493f707fa0164431801302760032009c00b00ba08bc30c83050cdd003602186430a4e001c02c915b00e245e4006800b00ba08bc009823500d6008c727406b8de201aa02cc04327ee47a4005805d045e0f9410090db013e5012006c0430c860e7c006404580220aac156819306a9010e022807b1eb6133c022807b1eb6002c02e822f02760ff40218047007a00441cd805900fa025c86391510d1a077c05b844f00fe04ac31a8e5080fb0164022807b1eb60e6c005805d045e04ec1df804307d2026c37583690dca0ff41e0804700c200442508087215a156c05b844f00fe1924165807d08be00040b3831504ce0f2c12a815306e901fe0ba86991c850166022807b1eb60e6c005805d045e04ec1df804307d2026c37583690dca011c030801100fe021c856855b00b101fe005805d045e011403d8f5b0736026c3728043008e018401e8097218e45440ef805880fb011403d8f5b0086002c02e822f018a020472884ff0c6901ee03e807b0de200b203dc07d00f6010c1f280450016017411790cd0382125c132812b023a192431a849909c101f6005805d045e04ec1cd8129013501ee021800b02e6017202fc00b00ba08bc1aa80f705b50166005805d045e0be40a484208087011490f800b00ba08bc03e807f2882017c74380590de21bac7d38fad00f609cc02182f903a238941a38519021a0b7a03dc045243e0114005805d045e01ec72c82f900460b5203dc01100ca42b41b5810d00090166022921f00160174117805f1d0e01fca20807d1f624a4c377839b000a010c08688f900b1017e005805d045e01ec949807f288201f4008805f1bca1c7422781ab107a3a0a02fc3150022002c02e831b049e0aac1f5841d0046017a03dc31500fe011490f800b00ba08bc378807b1e92186441e866f0636199499283ea80f70c54005805d045e0c6c12d83eb1f020ff430c807a80ff01f4022807f01661c9c13783150002011490f80110016017411781b70c3242a441e866f0cb6199425093251d1e0f2c12a8699104902ce1c7921f00160174a05826f1d1e1a647b3883d1ed101fe2fb8045243e002c02e822f1d0e09747ba407d808a487c005805d045e17dc03e838f0136228c37586e526da3c740db8e871eea0ddc021407d8bee011490f807d00fe1bc47d0825b1ecd01fe7a4825b1f0101f6005805d045e3f443788faa80f742a441e854b0601019e1f08393065a05645e1405f80160174117860d19f5012e05680c519e20002022c16100160174117805f034a011418a831b00ce14bc37580ef00960fac5d28767016e19a41d78375072a053c40340678dd60044005805d045e0004393804b0a160ebc1e583eb04aa488c02385bb0f0243841d9404b9ca648ac3e490cd008e14c40aa40459d3e3adc1348d2a808308bc09b403f845e116426d81370192025a012c829000e47aa00fd3691f250056117803f0089004600586d700b9003e06a83d903ce0cb488c86cd10320e34428824706e2415417f907b07d5002e005815d016d002e00a800b0366003c020844f03560c7c71e400b81fe00540fa800b0022019c2fb80b2802306cc0058de5004a042c1309425108e1d140ec83cb051a04040b583fd004a0f9c0f6801f2199002e01280111bca0b5c1d3832d0726062422081e907b6034c10687b704aa002c14383fd0c5d004600a810102d6185c005802503660f9c008804b10ce05541fe88a3063e34ac7e9891707a9012e005870d0d961b9c02585c3082a0ff41d7404b87560a1416b404180f60104025810100221c8a03dccf30081012e020810101f90106080816b00160104393810102ae0b44007807e80230404008804b00f602da02dd44f283e449a008c10107ce003c0b480b700fa05b400885f700b6305c2c58c3f229a22f49da405b816e01e4080805b01ea33949ad81a6802305b40808011024205a405b807d02d6114403c81170212031c0824109801e22f408441178202004405b816b024e052a084c0b707ce003c0f680ed209a057c205858f0aba477a063c0b70b8a004403c938100b6070c01288fd018e38440848dce818f009406380ad07ce07b40a0824b03fa449c03891910ec622cc2d284ad098a0b6408b80e482db04040088169016e05ac2e28079001e07b4020840d01da052c0a0914d034e05b40128181050623cc6729219057905a6008815d863e011c0adc5f7049a3b02090c01100f2)))) (q (q (ReplayFast.packedGroup 6 0xca01ecce7006703e4099930c805b07c40ed82111fdd00360f982ce80030134019808b00b600dc0438001001a12643728554800300cc045804d005a025401e808700020e7c08a81ea8067016c026806500d2022460a858b006621fc11f408b80b60e7c0d9808b011a00ec05f80c91c5638a471680c5043a38ba064c53701923b2c1028ed081933b4c0628ecc817f0e7c045808d007a02fc3fb80c503a9031e01f86f8818b190432d80c3807e00d205fc03d1d1a02fc8bc825d1d4902fe1cf808d0491022e02d804d005a0254250800c80b70134016808b00b609646eb408b8cd2013401690511d1a022c026802d20a20e7c766408b82f60134016905104ee3bca03bc291006a23b2008c05b002201dc043804d011603c401681d10aae01a40069318811700dc372808b0022074402d8077211a18d2008c03700221bac02d80bf020e0164006804e8023004405f839f03ba016c083804d005a021c430803706d6030c01e86f70aa62f7a061c04d0dca01842aa4011817e013401b808700221b942aa84990c69004602d8059017e041c02780bf073e077402d81070946154c37b801123e502fe02d80bf0e7a50a40f180c18de200da05fc1e3035200da05ec04b005902ee7718ef103363bea01ac61b281e1bd2000c0350001013e0278000816b03ec00040b381760002057c25f000102b606b80008157241c00040a99a520002053c0bf0001028e11b8000814344740004093842e0002047c2150001022e0a28000804f009c000408782c60002042d24b0001020e73280008103257c000407f8bc6000203ecd03000101ee641800080e34944000406fa23e0002035d2e10001019e921800080bf434c000405da292000202dd14300010166873800080ab19cc000404d8b7a0002025c5bf0001011e2d38000808b13f400040438e4a000201fc72b000100de2f580008067179c00040318bc20002016c001005a023c11780311de200643398efb01ba066c7714031800200b40478501000208bc33980dd005f00bc77781b51dc100be0e381771dbd00b6000802d0a02051c8e7808f0c82022c8f58085030a474c28f80e702a24712016c001011e08bc00c86730bca03740274023840640ca00fc0db0001004e000859d0b1e165c1e885a10025006628080008027179c9f181ca8023186431086f6801f154c002400d82320002004c8290011002e492800b1a323492005c1c3037a3832004c55b02de05e40ff8225037e08ea002c4a701410006005805d002600241f2800507fa00040f680c50032513a000c0010012003c008800d05fa4f24055400d8016017400283fd04660024009800f045e4fec16b8067074d00161198011001600141e58255001a00bc000400d800a0024009800f0366002c02e878502a900161198013001e002c02e8005001a00043c2801f07b60e841d387b906bd007e119800f001200141d582d703124c1c1d0885307461ecc0e6400d800a08cc004800d0b9e0b5a006c0e9001d00161198011086e0034004800f0366098417e868307b61c246df883f209e1ebc38886cb003e000418980a7000a0cb41c9857f12520e0c16980d8803f002400882fd001a003c43383130f7200ca006c233001a03ac009800f03660044005805d089e110410787810f0e415442b801f00464c1c67d8dd50cf249fc133402384660024a1282d6803f0024a1283aa8033050c2b9400d84660024007801104c20d3c17e8f7f062500261cd8009001601741178013027600dc0e7819504a600b41df8239231e00c400c800f0366004400f8427175a162c2c4800d089e06242ab83af00de0b62006c00d001601741178e3d1c8e1a5c725401f8012003c005805d045e08cc009813b006e073c0ca8253005a0efc11c866d0cc6463c1f78031001a0004011801f041608ac72340378016017400980c5045e04ec1df82390062003c0068037004638fc71d826b1c8d00de005805d002608bc061813b0012003460282511af2081c22180a080630e6c009800b00ba08bc09d8031039e0f041f486250cda198c8c7800f0366004401b8131117a03b201bc00f036600448a681ab0016017410591508063002c02e804b002500b600780110016017411783cb0af20c4a00fc0eb0012003c91188510f021d5419f8bcb04cd0066009800b017a0172009c0130016017411783fd0276004c006800b00ba08bc2fb802d025e1a3c1fe801901e6003c0d98011006200dc37385cb026e04d48df91a70146034400f8043019e171421c86ff007e137a00fc00b00ba08bc2fb801f0151010e00781b30022002c02e822f0d3603047e48439031500de009800b25fa0172018c013001601741178293234e04da016c00b00ba13fc2fb800d04563c4a00cc00b00ba08bca35802c8027004c00880370796010c12a80190062000200cc3df03d2003c005907b19e2227c41f80b5029a0062021c00b001e017411784010e4e426ca35800101d2039201bc0130622056a018c0130016017411785f7006200dc3388254806f002c86e883f209e414c007801107960ebc0c483df0366003402e822f1be210b410988eb0cf2099c06a86cb0786219c04981551e523ee434b9004806300dc005805d045e17dc00983111fa21c9c0188423074d00de00880548063002c02e822f0bee004c1888fd10e4e003c0d980110236) (ReplayFast.packedGroup 6 0x1fc86440018002001401480070016368c81a8013206a07ec80d8cf7068600ec37940139b4607ec80d8cf700220d0c266864b0072380405b90bd0c9e11742658f5f1f3640f4015863305c2005a005c0050016004c13d819703f2407a009c01300520d0c01c90bd0c9e09c2009cbcd032e33fa005c00500520044000800b0a7e05e402691550e7a008a005cda9032e4122003c005005200441a18001001641a4024800703fe06f40bc827b179a00e437940078052368c81a81fb2036063c0114005800a112400a8011000e00640bc801324ea410200cc61d009a00c2003c00508920044000853d003205e2002c011000e00640bc92750009006e00180b680330a442ad400783ee006c00380192181006e00d802c802f088402980b302f2032c6e48103013a037c00b875b03220382016c0551b45006e8f581f70066006c00c8001005a14fc93a8da880670044000803302f214fc93a900c806700046c581bd0033010405b4001806639ec0228e7d00023a040198e7b185a30bc10e81ef032e39cc73b80ad1a4900060198e7b006a12845a88e731cfa06d473b80190002473a01ac0331cf601146928c2d185e39f400d81f91ce639dc8648025008e12fa019c4e9006d006600c80991cfa349400d81971ce63a0440f800b016d004e2a1853b1cf9003e8fe9069009d003689d87fa800b06b480d400380de0114002805f00060e7c00691cf018600cc7074005800600341cf8005047e453c06340058096000c03885fa8007017c006800f0006011405580f1014a104c22981e303c2050402487890361000e007803f073e031c37d81e303c2000c8c58004801f003c01f839f00be00d405480330cb5003e007849500dd003e320800d1a1612c2006c00d015200fc1cf803523e2003401f80850b1602a41488820801b02a4006800f073e00fc37d81130002112411f400f8002112402680470a1201ac8e088a903a20442006c39f03c2078c00680a9018e1ccc007400d83c20684009804d008e1424006860e8027163c0098058803b007469b8f0703f23bca02ac07900a318d4011404f82fe440c1f190c4807b026c11780988047008c784403180ce10fa011cd3903f23bd469c802300363c22011c22b004633e466e861d023d008e01e822b18c2008c2618ee70076014422b808f009e432401c827900621bca028d0bd0c9e0094113404f98c200ec85e84cd0986023c9018733219240cc6e58e371ec2380c8228e7f027a070c10f8051068e168a020c1e10dd21bc40574023804600f40d18ff8804700f41158c610082008c04790c92052080c0c64041807a08ac0208023804a008a020c58d007a08ac63080410047008c8144041a192207c036403d845631846c48da5178a187421f8443008e001c41491230986016201dcbd10096130c29240398986462c0478733019900be0088098805b05e4008c04b00220064117805501b90086010802d1b2a071c6cd402d840607e480a4021a04e368c0ed901a80230064117803b006e021c008802d026e0664032804d0dca1bc42ac870b01d9004600880bd003200dc017803b004208bc02d813500c200e46f591a10de237bc12e8df6805f00ec0178641007900be00c8037005e00ec01086f10082431c747801100ea09d201ec0190079010600c8037009e02dc01780410332015c071404f8076006411780bd00821bc4031402f82ee080c0178d2e8023006401b811d0022075a01dc04f00b90086039803b003201ec0108069017a48f2039c01900e6091c03d822f012101ee01d80d50106027c0a8403b81aa0102017c07b00760064017403b807602f48db407b831605dc77280bd016e01ec0bb81c51c2901ee0bb8ecb00320302039c0d500e601d403d81771d4501ee00c8ea680eb010405e8019045e3cac8d0407380e6006477d407380ea0824783807b01aa010400c8641017a01cc75440418032010203ac07b01aa00641178f87026e01d41178fb501121a6c7fe4089817a08bc8d090c30072028a03dc019004201ec7c3864323a602c203dc089003200b405e8021033601ec7c64089803200b405e80211f1e01ee3218073a342474c01c810e80b737ec6fe819b1bfd00a613f8281206a08a48014015847a400c10d8da28023005400888e304f900460088015032a11240ce801f8002026200ac01501da48bc00f863501e1007e00a80ed245e06541a180310486091400f827903c202dc0a58cca803f31245d4801b18b10056378801501e2016c39e40158dce00a437686f1002206541a18031003e005491780438246010c0cb82291dc5010e783801b1dc9007e00281b90e7a024c0bc801d1e0e14ec779401d830e065c0fd8ef0802b033413c8d0b039202d439e401180320224008804b002a017402780870dca156403240118086065404480151a16017402786f10c320044079807a80230654117805d02fa46bc2fb804b003e342c00880b70aa601cc02b8139003a485c31a86f6811300540448020802b00548e64089813e028200ec01d012d01ee336918f09c500b60f8825703e200b46c2819b1b1d019611791cf106e04da02dc04700b100f601780ba806718f42fa8601045e01bc01f839f014e02cc28980330096139c03d863503ca00f2019c39f007e144c31e85f50c0208bc1cf81e3240e078401f80a70096139c03d86350e16)) (q (ReplayFast.packedGroup 2 0x72000c0070002000c0028179016e07fc1158f0680170e7c0174001807e001c026800b0002019c5e8400181720002005c0050892007c0214007873e00bc028400580fa0042000c0110002000c04c4001800200840968005000e002c81582031b4d002e0cb818b1b35001e010812d000a04fc6d14005804a) (q (ReplayFast.packedGroup 1 0xc003800b001a05fc89d800f004e42b403b92750011002e01f801b024a000c01e4007800a000c04c803f008600048648bd10df5000600380010016) (ReplayFast.packedGroup 0 0x602a40004003809600fc03380a90096001400d803f0102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33372 : (runProg 6 (evenMask 217) (s33372,get4 s33372 0) p33372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h38 h56 h62 h64 h80 h84 h91 h96 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33372 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7752 u108 108),(R u1 Z4 1)⟩,⟨(R Z719 u80 80),Z4907,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6158,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2512 113),(R (R Z7157 u64 64) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u20 Z161 20),Z4048,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1009 20),Z5101,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1835,(R Z6374 u108 108),Z1835,Z1835⟩,⟨(R u56 Z2794 56),(R Z7387 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z353,Z4341,Z353,Z353⟩,⟨Z1196,Z5418,Z1196,Z1196⟩,⟨(R u103 Z2065 103),(R Z6676 u54 54),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7464 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z509,Z4738,Z509,Z509⟩,⟨Z1380,(R Z5688 u91 91),Z1380,Z1380⟩,⟨(R u45 Z2305 45),Z6839,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3462,(R Z7583 u54 54),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7796 u64 64),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4953,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6254,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4099,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1116,(R Z5133 u91 91),Z1116,Z1116⟩,⟨Z1863,(R Z6422 u108 108),Z1863,Z1863⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7412 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z383,Z4431,Z383,Z383⟩,⟨(R u96 Z1229 96),(R Z5453 u91 91),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2159 u46 46),Z6771,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3261,(R (R Z7484 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z547,Z4767,Z547,Z547⟩,⟨(R u29 Z1468 29),Z5958,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),(R Z6867 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3539,(R (R Z7626 u54 54) u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R Z7832 u64 64) u108 108),(R u65 Z66 65)⟩,⟨(R Z932 u84 84),Z4990,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1760 u102 102),(R (R Z6305 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2604 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z284,Z4152,Z284,Z284⟩,⟨Z1138,Z5215,Z1138,Z1138⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R Z6492 u64 64),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u124 Z2976 124),(R (R (R Z7429 u16 16) u54 54) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4492 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,(R Z5525 u91 91),Z1317,Z1317⟩,⟨Z2208,Z6795,Z2208,Z2208⟩,⟨Z3331,(R Z7511 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z579,Z4808,Z579,Z579⟩,⟨(R u93 Z1490 93),(R Z6002 u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),(R Z6970 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3613,Z7658,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z993 20),Z5058,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1819,(R (R (R Z6330 u16 16) u54 54) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2708 113),Z7339,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4208 u91 91),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1167,Z5246,Z1167,Z1167⟩,⟨(R u103 Z2026 103),Z6558,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3080 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z489,Z4655,Z489,Z489⟩,⟨Z1350,(R Z5593 u91 91),Z1350,Z1350⟩,⟨Z2243,Z6818,Z2243,Z2243⟩,⟨Z3395,(R Z7552 u54 54),Z3395,Z3395⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4842 u91 91),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6074 u108 108),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2475,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2475,Z2475⟩,⟨Z3672,(R (R Z7713 u54 54) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7759 u54 54),(R u65 Z20 65)⟩,⟨Z724,Z4915,Z724,Z724⟩,⟨(R u96 Z1637 96),Z6182,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u113 Z2516 113),Z7177,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z176,Z4056,Z176,Z176⟩,⟨(R u29 Z1044 29),Z5108,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1839,Z6386,Z1839,Z1839⟩,⟨(R u103 Z2829 103),(R (R Z7400 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z359,Z4347,Z359,Z359⟩,⟨Z1200,Z5425,Z1200,Z1200⟩,⟨(R u109 Z2110 109),Z6732,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R (R (R Z7469 u16 16) u54 54) u80 80) u108 108),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z518,Z4745,Z518,Z518⟩,⟨Z1384,(R Z5701 u91 91),Z1384,Z1384⟩,⟨(R u109 Z2313 109),(R Z6843 u54 54),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3467,Z7591,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R Z7803 u54 54),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4965,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6282,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z7238,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4119,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1120 u54 54),Z5152,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R Z1869 u108 108),Z6434,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2927 113),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z391,Z4446,Z391,Z391⟩,⟨(R (R Z1250 u84 84) u120 120),Z5489,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2182,(R (R Z6780 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u96 Z3300 96),Z7489,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z560,(R Z4772 u91 91),Z560,Z560⟩,⟨(R u29 Z1473 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R Z6883 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3566,Z7637,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R Z7842 u64 64),(R u65 Z70 65)⟩,⟨(R u20 Z941 20),(R Z4997 u91 91),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1765,(R (R Z6310 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z294,Z4165,Z294,Z294⟩,⟨Z1144,Z5222,Z1144,Z1144⟩,⟨(R u103 Z2008 103),(R Z6508 u108 108),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2997 u126 126),(R (R (R Z7433 u16 16) u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z455,(R Z4512 u91 91),Z455,Z455⟩,⟨Z1328,Z5544,Z1328,Z1328⟩,⟨Z2212,(R Z6801 u54 54),Z2212,Z2212⟩,⟨Z3339,(R Z7517 u54 54),Z3339,Z3339⟩⟩,⟨⟨(R Z586 u16 16),Z4816,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1494 93),Z6018,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),(R (R Z7021 u64 64) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3637,(R (R Z7668 u54 54) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z997 20),Z5063,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1823,(R (R Z6340 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u113 Z2720 113),Z7345,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z331,Z4227,Z331,Z331⟩,⟨Z1172,(R Z5253 u91 91),Z1172,Z1172⟩,⟨Z2030,(R Z6597 u64 64),Z2030,Z2030⟩,⟨(R u124 Z3087 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z496,Z4672,Z496,Z496⟩,⟨Z1356,Z5612,Z1356,Z1356⟩,⟨Z2249,(R Z6822 u108 108),Z2249,Z2249⟩,⟨Z3417,(R Z7563 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4861,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),Z6094,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2485 u80 80),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3707,(R (R Z7726 u54 54) u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,Z7770,(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z4923,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u96 Z1647 96),Z6198,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2521 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4070,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1077 93),Z5117,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R Z6400 u64 64),Z1847,Z1847⟩,⟨(R u103 Z2833 103),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z366,Z4372,Z366,Z366⟩,⟨(R u56 Z1205 56),Z5436,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2133,Z6748,Z2133,Z2133⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z528,Z4753,Z528,Z528⟩,⟨(R u20 Z1415 20),Z5774,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2317 109),Z6850,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3512,Z7606,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3852,(R (R Z7811 u54 54) u64 64),(R u1 Z41 1)⟩,⟨(R u20 Z894 20),Z4972,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1712,(R (R Z6293 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R Z7265 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4130,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1125,Z5177,Z1125,Z1125⟩,⟨(R u45 (R u38 Z1880 38) 45),(R Z6448 u64 64),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u113 Z2939 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4452,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1267 29),Z5502,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2186 u108 108),(R (R Z6784 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,Z7495,Z3319,Z3319⟩⟩,⟨⟨(R Z564 u91 91),Z4779,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1478 29),Z5978,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2383 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3574,(R Z7642 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z983 u84 84) u91 91),Z5016,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u103 Z1796 103),(R (R Z6316 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,Z7310,Z2626,Z2626⟩⟩,⟨⟨(R Z298 u102 102),Z4185,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1148,Z5229,Z1148,Z1148⟩,⟨(R u103 Z2013 103),Z6520,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z3023 u60 60),(R (R (R Z7437 u16 16) u80 80) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z471,Z4568,Z471,Z471⟩,⟨Z1333,Z5566,Z1333,Z1333⟩,⟨Z2230,Z6807,Z2230,Z2230⟩,⟨Z3355,(R Z7524 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z593,Z4825,Z593,Z593⟩,⟨(R u93 Z1498 93),Z6034,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,(R (R Z7053 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3644,(R (R Z7681 u54 54) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4023,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1001 20),Z5072,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1827,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1827,Z1827⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7355 u108 108),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u103 Z335 103),Z4234,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1179,Z5272,Z1179,Z1179⟩,⟨(R u38 Z2045 38),(R Z6638 u108 108),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u124 Z3096 124),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z500,Z4692,Z500,Z500⟩,⟨Z1362,Z5637,Z1362,Z1362⟩,⟨Z2257,Z6829,Z2257,Z2257⟩,⟨Z3434,(R Z7571 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4883,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z6122,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2498 49),Z7107,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3716,(R Z7736 u54 54),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R (R Z7777 u54 54) u108 108),(R u65 Z28 65)⟩,⟨(R Z773 u80 80),Z4931,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u96 (R Z1655 u80 80) 96),Z6226,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2549 113),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4083,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1095,Z5126,Z1095,Z1095⟩,⟨Z1854,Z6410,Z1854,Z1854⟩,⟨(R u56 Z2850 56),(R (R Z7408 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4402,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u20 Z1213 20),(R Z5444 u91 91),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2152,(R Z6763 u64 64),Z2152,Z2152⟩,⟨Z3242,(R (R (R Z7479 u16 16) u54 54) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z539,Z4758,Z539,Z539⟩,⟨(R u96 Z1451 96),Z5842,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2321 109),Z6857,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3531,(R (R Z7613 u54 54) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R (R Z7824 u54 54) u108 108),(R u65 Z62 65)⟩,⟨Z927,(R Z4979 u91 91),Z927,Z927⟩,⟨Z1736,(R (R Z6300 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u49 Z2590 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u38 Z267 38),Z4138,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1133,Z5208,Z1133,Z1133⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z6466 u108 108),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u62 Z2963 62),(R (R Z7424 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4476 u91 91),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1307,Z5515,Z1307,Z1307⟩,⟨Z2193,(R (R (R Z6788 u16 16) u54 54) u80 80),Z2193,Z2193⟩,⟨Z3324,Z7501,Z3324,Z3324⟩⟩,⟨⟨Z569,(R Z4801 u91 91),Z569,Z569⟩,⟨(R u93 Z1486 93),Z5988,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3591,(R Z7647 u54 54),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z988 u91 91),Z5041,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u103 Z1809 103),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 Z2668 124),Z7332,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z314,Z4199,Z314,Z314⟩,⟨Z1155,Z5237,Z1155,Z1155⟩,⟨(R u103 Z2021 103),(R Z6542 u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3031 124),(R (R Z7441 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z481,Z4588,Z481,Z481⟩,⟨Z1344,Z5576,Z1344,Z1344⟩,⟨(R Z2238 u108 108),Z6812,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3385,Z7533,Z3385,Z3385⟩⟩,⟨⟨(R Z612 u80 80),Z4832,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z6054,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7069 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3652,(R Z7692 u54 54),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z141,Z4031,Z141,Z141⟩,⟨(R u20 Z1005 20),Z5092,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1831,Z6358,Z1831,Z1831⟩,⟨Z2787,(R Z7370 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z344 103),Z4252,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1184,Z5297,Z1184,Z1184⟩,⟨(R u56 Z2049 56),(R Z6656 u54 54),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z504,Z4733,Z504,Z504⟩,⟨Z1370,(R Z5665 u91 91),Z1370,Z1370⟩,⟨(R Z2267 u60 60),Z6833,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3455,(R Z7577 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4893,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1568 29),(R Z6142 u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),(R Z7127 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3729,(R Z7743 u54 54),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R (R Z7753 u64 64) u108 108),(R u1 Z12 1)⟩,⟨(R Z720 u80 80),Z4908,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1593 93),Z6170,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R Z7158 u54 54),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z163,Z4050,Z163,Z163⟩,⟨(R u20 Z1014 20),Z5102,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1836,(R Z6376 u108 108),Z1836,Z1836⟩,⟨(R u56 Z2796 56),(R (R Z7391 u54 54) u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z354,Z4343,Z354,Z354⟩,⟨Z1197,(R Z5419 u91 91),Z1197,Z1197⟩,⟨Z2074,(R (R Z6688 u54 54) u64 64),Z2074,Z2074⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7466 u16 16) u80 80),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z510,(R Z4739 u91 91),Z510,Z510⟩,⟨Z1381,(R Z5692 u91 91),Z1381,Z1381⟩,⟨(R u45 Z2306 45),Z6840,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3463,Z7585,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R Z7797 u108 108),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4954 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6266 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z7215,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4100,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1117 u54 54),(R Z5137 u91 91),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R Z1865 u108 108),(R Z6424 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R Z7413 u16 16) u80 80),(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨Z385,Z4432,Z385,Z385⟩,⟨Z1230,Z5468,Z1230,Z1230⟩,⟨(R Z2161 u46 46),(R Z6772 u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3263,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z551,Z4769,Z551,Z551⟩,⟨(R u29 Z1469 29),Z5962,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),(R (R Z6868 u64 64) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3540,(R Z7629 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7833 u54 54),(R u65 Z67 65)⟩,⟨(R Z933 u84 84),(R Z4992 u91 91),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1761 u102 102),(R (R Z6306 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2605 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z4162,Z285,Z285⟩,⟨Z1140,Z5216,Z1140,Z1140⟩,⟨(R u103 Z2004 103),Z6494,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 Z2986 124),(R (R Z7430 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4495 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R Z5526 u91 91),Z1322,Z1322⟩,⟨Z2209,Z6796,Z2209,Z2209⟩,⟨Z3333,Z7512,Z3333,Z3333⟩⟩,⟨⟨Z580,Z4812,Z580,Z580⟩,⟨(R u93 Z1491 93),Z6006,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),(R Z6977 u54 54),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3620,Z7661,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z994 20),Z5059,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1820,(R (R (R Z6332 u16 16) u54 54) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2713 113),Z7341,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z4215,Z328,Z328⟩,⟨Z1169,(R Z5248 u91 91),Z1169,Z1169⟩,⟨(R u103 Z2027 103),Z6562,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z3082 124),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z491,Z4656,Z491,Z491⟩,⟨Z1353,(R Z5597 u91 91),Z1353,Z1353⟩,⟨Z2244,Z6819,Z2244,Z2244⟩,⟨Z3399,(R Z7556 u64 64),Z3399,Z3399⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4843 u91 91),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6078,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R Z2482 u108 108),(R (R (R Z7077 u16 16) u54 54) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3674,(R Z7718 u54 54),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R (R Z7762 u54 54) u64 64),(R u65 Z21 65)⟩,⟨Z741,Z4916,Z741,Z741⟩,⟨(R u96 Z1639 96),Z6186,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u113 Z2517 113),(R Z7181 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z178,Z4063,Z178,Z178⟩,⟨(R u29 Z1057 29),Z5109,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1840,Z6388,Z1840,Z1840⟩,⟨(R u103 Z2830 103),(R (R Z7401 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z360,Z4350,Z360,Z360⟩,⟨Z1201,Z5426,Z1201,Z1201⟩,⟨(R u109 Z2116 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨Z519,Z4746,Z519,Z519⟩,⟨Z1385,Z5768,Z1385,Z1385⟩,⟨(R u109 Z2314 109),(R Z6847 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3488,(R Z7592 u54 54),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,(R Z7807 u64 64),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4966,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6286,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z7239,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z4120,Z244,Z244⟩,⟨(R Z1121 u54 54),Z5156,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1870 u108 108),Z6436,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z392,Z4447,Z392,Z392⟩,⟨Z1254,Z5493,Z1254,Z1254⟩,⟨(R Z2183 u108 108),(R (R Z6781 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R u96 Z3309 96) 124),Z7490,(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4774,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1474 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2362 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3568,(R Z7638 u54 54),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R Z7851 u64 64),(R u65 Z71 65)⟩,⟨(R u20 Z944 20),(R Z5001 u91 91),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R Z1787 u39 39),(R (R Z6312 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4167,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1145,(R Z5223 u91 91),Z1145,Z1145⟩,⟨(R u103 Z2009 103),Z6510,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2999,(R (R Z7434 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z459,Z4563,Z459,Z459⟩,⟨Z1329,Z5545,Z1329,Z1329⟩,⟨Z2213,Z6803,Z2213,Z2213⟩,⟨Z3351,Z7519,Z3351,Z3351⟩⟩,⟨⟨(R Z588 u16 16),Z4819,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1495 93),Z6022,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7022 u54 54),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3639,(R Z7671 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4002 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z998 20),Z5066,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1824,(R (R Z6342 u16 16) u80 80),Z1824,Z1824⟩,⟨Z2731,(R Z7346 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z332,Z4229,Z332,Z332⟩,⟨Z1173,(R Z5257 u91 91),Z1173,Z1173⟩,⟨(R u38 Z2041 38),Z6606,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u124 Z3089 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z497,Z4675,Z497,Z497⟩,⟨Z1357,Z5616,Z1357,Z1357⟩,⟨Z2251,Z6823,Z2251,Z2251⟩,⟨Z3427,Z7567,Z3427,Z3427⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4862,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1532 93),Z6102,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7088 u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3708,(R Z7729 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R Z7771 u54 54),(R u65 Z25 65)⟩,⟨Z750,Z4924,Z750,Z750⟩,⟨(R u96 Z1650 96),(R Z6206 u108 108),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 Z2525 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,Z4071,Z189,Z189⟩,⟨(R u93 Z1082 93),Z5120,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z6401,Z1848,Z1848⟩,⟨(R Z2835 u120 120),(R (R Z7405 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z369,(R Z4376 u91 91),Z369,Z369⟩,⟨(R u20 Z1207 20),Z5437,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2136,(R (R Z6749 u16 16) u80 80),Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7474 u16 16) u54 54) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z531,Z4754,Z531,Z531⟩,⟨Z1416,Z5778,Z1416,Z1416⟩,⟨(R u109 Z2318 109),(R Z6851 u54 54),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3527,(R Z7607 u54 54),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R (R Z7818 u54 54) u108 108),(R u1 Z42 1)⟩,⟨(R u20 Z896 20),Z4973,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u38 Z1723 38),(R (R Z6294 u16 16) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2579 49),(R (R Z7273 u54 54) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u38 Z263 38),Z4132,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1127,Z5178,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6450,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2942,(R (R Z7421 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z401 u80 80),Z4467,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1286 93),(R Z5509 u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,(R (R Z6785 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3320,(R Z7496 u54 54),Z3320,Z3320⟩⟩,⟨⟨Z565,Z4783,Z565,Z565⟩,⟨(R (R u29 Z1483 29) u61 61),Z5980,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2385 45),(R (R Z6934 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3575,Z7643,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z984 u84 84) u91 91),Z5020,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u103 Z1798 103),(R (R Z6317 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,Z7316,Z2628,Z2628⟩⟩,⟨⟨(R Z299 u102 102),Z4187,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1149,Z5230,Z1149,Z1149⟩,⟨(R u103 Z2015 103),Z6524,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z3026 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z472,Z4571,Z472,Z472⟩,⟨Z1335,Z5567,Z1335,Z1335⟩,⟨Z2235,Z6808,Z2235,Z2235⟩,⟨Z3359,Z7525,Z3359,Z3359⟩⟩,⟨⟨Z594,(R Z4826 u91 91),Z594,Z594⟩,⟨(R u93 Z1499 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2440,Z7057,Z2440,Z2440⟩,⟨Z3645,Z7683,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4024,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1002 20),Z5088,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1828,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1828,Z1828⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7361 u64 64),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z336 103),Z4235,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1180,Z5276,Z1180,Z1180⟩,⟨(R u56 (R u38 Z2046 38) 56),(R Z6642 u108 108),(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7455 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z501,Z4705,Z501,Z501⟩,⟨Z1364,Z5638,Z1364,Z1364⟩,⟨Z2260,Z6830,Z2260,Z2260⟩,⟨Z3451,Z7572,Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4884,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z6126,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z7112,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3718,(R Z7740 u64 64),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3767,(R (R Z7781 u64 64) u108 108),(R u65 Z29 65)⟩,⟨(R Z774 u80 80),Z4932,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 (R Z1656 u80 80) 96),(R (R Z6234 u16 16) u80 80),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u113 Z2550 113),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4094,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1098,(R Z5128 u91 91),Z1098,Z1098⟩,⟨Z1856,Z6412,Z1856,Z1856⟩,⟨(R u56 Z2859 56),(R (R Z7409 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z379 u16 16),Z4403,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5447 u91 91),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2156,(R (R Z6764 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3258,(R (R (R Z7480 u16 16) u54 54) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z542,Z4761,Z542,Z542⟩,⟨(R u124 (R u96 Z1452 96) 124),Z5846,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u109 Z2322 109),(R Z6862 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3533,(R (R Z7617 u64 64) u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R (R (R Z7826 u54 54) u64 64) u108 108),(R u65 Z63 65)⟩,⟨Z928,Z4981,Z928,Z928⟩,⟨Z1753,(R (R Z6301 u16 16) u80 80),Z1753,Z1753⟩,⟨(R u49 Z2591 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z4140,Z275,Z275⟩,⟨Z1134,Z5209,Z1134,Z1134⟩,⟨(R (R u38 Z1946 38) u46 46),Z6470,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u62 Z2965 62),(R (R Z7426 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z406,(R Z4487 u91 91),Z406,Z406⟩,⟨Z1309,Z5516,Z1309,Z1309⟩,⟨Z2197,(R (R Z6791 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3325,(R Z7505 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z573,Z4803,Z573,Z573⟩,⟨(R u93 Z1487 93),Z5990,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3593,(R Z7653 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3975,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z990 20),Z5042,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1811,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1811,Z1811⟩,⟨(R (R Z2677 u84 84) u120 120),Z7334,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z317,Z4200,Z317,Z317⟩,⟨Z1158,Z5240,Z1158,Z1158⟩,⟨(R u103 Z2022 103),Z6546,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3033 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z483,Z4649,Z483,Z483⟩,⟨Z1347,Z5580,Z1347,Z1347⟩,⟨(R Z2239 u108 108),(R Z6813 u54 54),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3388,(R Z7546 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4833,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6058,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7070 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3653,(R Z7698 u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4032,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1006 20),Z5095,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1832,Z6362,Z1832,Z1832⟩,⟨(R u56 Z2789 56),(R Z7376 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u103 Z345 103),Z4313,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1190,Z5298,Z1190,Z1190⟩,⟨(R u56 Z2050 56),Z6658,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z506,Z4734,Z506,Z506⟩,⟨Z1374,(R Z5666 u91 91),Z1374,Z1374⟩,⟨(R Z2268 u60 60),(R Z6834 u54 54),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3456,Z7578,Z3456,Z3456⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4897,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1569 29),Z6146,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),(R Z7130 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3730,(R Z7747 u64 64),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7754 u54 54),(R u1 Z18 1)⟩,⟨(R Z721 u80 80),(R Z4909 u91 91),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),(R Z7162 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z172,Z4051,Z172,Z172⟩,⟨(R u20 Z1015 20),(R Z5103 u91 91),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1837,Z6378,Z1837,Z1837⟩,⟨(R u103 Z2827 103),(R (R Z7398 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z356,Z4345,Z356,Z356⟩,⟨Z1198,Z5421,Z1198,Z1198⟩,⟨(R (R Z2082 u102 102) u120 120),Z6694,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z511,Z4741,Z511,Z511⟩,⟨Z1382,(R Z5693 u91 91),Z1382,Z1382⟩,⟨(R u45 Z2308 45),(R Z6841 u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3464,(R Z7587 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3827,(R (R Z7798 u54 54) u108 108),Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z4960,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6270,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z7227,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4103,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1118 u54 54),Z5150,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R Z1866 u108 108),Z6426,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2895 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z386,Z4442,Z386,Z386⟩,⟨(R u96 Z1235 96),Z5472,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2170,(R Z6778 u64 64),Z2170,Z2170⟩,⟨(R u124 Z3296 124),(R (R Z7486 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z556,Z4770,Z556,Z556⟩,⟨(R u29 Z1470 29),Z5966,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),(R Z6869 u54 54),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3563,Z7633,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R Z7834 u54 54),(R u65 Z68 65)⟩,⟨Z934,(R Z4995 u91 91),Z934,Z934⟩,⟨Z1762,(R (R Z6308 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u113 Z2612 113),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,Z4163,Z287,Z287⟩,⟨Z1142,Z5217,Z1142,Z1142⟩,⟨(R u103 Z2006 103),Z6496,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u124 Z2987 124),(R (R Z7431 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4496 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,(R Z5527 u91 91),Z1323,Z1323⟩,⟨Z2210,(R Z6799 u108 108),Z2210,Z2210⟩,⟨Z3335,(R Z7515 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z581,Z4813,Z581,Z581⟩,⟨(R u93 Z1492 93),(R Z6012 u54 54),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7011 u54 54),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3632,(R Z7662 u54 54),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z995 20),Z5060,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1821,(R (R Z6334 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R Z7342 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z329,Z4216,Z329,Z329⟩,⟨Z1170,(R Z5251 u91 91),Z1170,Z1170⟩,⟨(R u103 Z2028 103),Z6578,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3083 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z492,Z4670,Z492,Z492⟩,⟨Z1354,Z5610,Z1354,Z1354⟩,⟨Z2246,Z6820,Z2246,Z2246⟩,⟨Z3403,(R Z7558 u54 54),Z3403,Z3403⟩⟩,⟨⟨Z618,(R Z4844 u91 91),Z618,Z618⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6086,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7078 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3675,(R Z7722 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R Z7768 u64 64),(R u65 Z22 65)⟩,⟨(R Z745 u16 16),Z4920,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 Z1641 96),Z6190,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u113 Z2518 113),(R Z7187 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z182,Z4065,Z182,Z182⟩,⟨(R u93 Z1070 93),Z5110,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1843,Z6392,Z1843,Z1843⟩,⟨Z2831,(R (R Z7402 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z363,Z4351,Z363,Z363⟩,⟨(R u20 Z1202 20),Z5430,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2121 109),Z6736,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3211,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z522,Z4750,Z522,Z522⟩,⟨Z1386,Z5769,Z1386,Z1386⟩,⟨(R u109 Z2315 109),Z6848,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3505,(R Z7598 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R Z7808 u54 54),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4967 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6290 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,(R Z7241 u108 108),Z2574,Z2574⟩⟩,⟨⟨Z247,Z4123,Z247,Z247⟩,⟨Z1122,Z5172,Z1122,Z1122⟩,⟨Z1871,Z6440,Z1871,Z1871⟩,⟨(R u113 Z2933 113),(R (R (R Z7418 u16 16) u54 54) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z395,Z4448,Z395,Z395⟩,⟨(R u29 Z1255 29),Z5494,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2184 u108 108),(R (R Z6782 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3317,Z7491,Z3317,Z3317⟩⟩,⟨⟨(R Z562 u91 91),Z4777,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1475 29),Z5974,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6902 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3569,Z7640,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨(R u20 Z945 20),Z5014,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R Z1788 u39 39),(R (R Z6313 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4171,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1146,Z5225,Z1146,Z1146⟩,⟨(R u103 Z2010 103),(R Z6516 u54 54),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z3018,(R (R Z7435 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z460,Z4564,Z460,Z460⟩,⟨Z1330,Z5546,Z1330,Z1330⟩,⟨Z2215,(R Z6805 u64 64),Z2215,Z2215⟩,⟨Z3352,(R Z7521 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z590 u16 16),Z4820,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1496 93),(R Z6026 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7030 u54 54) u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3641,(R Z7673 u54 54),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4003 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z999 20),Z5067,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1825,(R (R Z6344 u16 16) u80 80),Z1825,Z1825⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7348 u54 54),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z333 103),Z4231,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1175,Z5270,Z1175,Z1175⟩,⟨(R u56 (R u38 Z2042 38) 56),Z6614,(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R u124 Z3091 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z498,Z4676,Z498,Z498⟩,⟨Z1358,Z5632,Z1358,Z1358⟩,⟨Z2253,(R Z6824 u54 54),Z2253,Z2253⟩,⟨Z3432,Z7568,Z3432,Z3432⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4863,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7099,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3710,Z7733,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R Z7775 u64 64),(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z4927,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z6210,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u49 Z2530 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4075 u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1083 93),Z5121,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z6402,Z1850,Z1850⟩,⟨(R u56 Z2846 56),(R (R (R Z7406 u16 16) u54 54) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z372,Z4384,Z372,Z372⟩,⟨(R u56 (R u20 Z1208 20) 56),Z5438,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z2150,Z6751,Z2150,Z2150⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7477 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z536,Z4755,Z536,Z536⟩,⟨(R u20 Z1421 20),Z5782,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2319 109),(R Z6855 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3528,(R Z7611 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3855,(R (R Z7822 u64 64) u108 108),(R u1 Z43 1)⟩,⟨Z908,Z4974,Z908,Z908⟩,⟨(R u38 Z1729 38),(R (R Z6296 u16 16) u80 80),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2587 49),(R (R Z7277 u64 64) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z264,Z4135,Z264,Z264⟩,⟨Z1131,Z5182,Z1131,Z1131⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6454,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2946,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z403 u80 80),Z4468,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1287 93),Z5511,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u108 108),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3321,Z7498,Z3321,Z3321⟩⟩,⟨⟨Z567,Z4799,Z567,Z567⟩,⟨(R u93 Z1484 93),Z5982,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3577,(R Z7645 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u84 84),Z5036,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1800,(R (R Z6318 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u56 (R u20 Z2647 20) 56),Z7320,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z300,Z4188,Z300,Z300⟩,⟨Z1151,Z5234,Z1151,Z1151⟩,⟨(R u103 Z2016 103),Z6534,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3028 124),(R (R (R Z7439 u16 16) u54 54) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z475,Z4572,Z475,Z475⟩,⟨Z1341,Z5571,Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z6810,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3382,(R Z7526 u54 54),Z3382,Z3382⟩⟩,⟨⟨Z599,Z4828,Z599,Z599⟩,⟨Z1500,Z6046,Z1500,Z1500⟩,⟨(R (R Z2456 u46 46) u64 64),Z7062,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3647,(R Z7684 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1003 20),Z5089,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1829,Z6350,Z1829,Z1829⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7363 u108 108),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z341 103),Z4236,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1181,Z5292,Z1181,Z1181⟩,⟨(R u56 Z2047 56),(R Z6645 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R (R Z7456 u16 16) u54 54) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z502,Z4707,Z502,Z502⟩,⟨Z1368,Z5642,Z1368,Z1368⟩,⟨(R Z2263 u60 60),Z6831,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3452,(R Z7573 u54 54),Z3452,Z3452⟩⟩,⟨⟨Z671,Z4888,Z671,Z671⟩,⟨(R u29 Z1566 29),Z6130,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z7120,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3719,(R Z7741 u108 108),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R Z7782 u54 54),(R u65 Z30 65)⟩,⟨Z776,Z4936,Z776,Z776⟩,⟨(R u96 (R Z1657 u80 80) 96),Z6238,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u113 Z2551 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4095,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,(R Z5131 u91 91),Z1101,Z1101⟩,⟨Z1857,Z6414,Z1857,Z1857⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨Z380,Z4404,Z380,Z380⟩,⟨(R u56 Z1217 56),(R Z5448 u91 91),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2157 u46 46),Z6768,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3259,(R (R (R Z7481 u16 16) u54 54) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z543,Z4762,Z543,Z543⟩,⟨(R u124 Z1455 124),Z5856,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2323 109),(R Z6863 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3536,(R Z7618 u54 54),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R (R Z7829 u64 64) u108 108),(R u65 Z64 65)⟩,⟨(R Z930 u84 84),Z4985,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1754,(R (R Z6302 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,(R Z4143 u91 91),Z276,Z276⟩,⟨Z1135,(R Z5210 u91 91),Z1135,Z1135⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R Z6476 u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R Z2970 u60 60),(R (R (R Z7427 u16 16) u80 80) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4490 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,Z5520,Z1311,Z1311⟩,⟨Z2198,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2198,Z2198⟩,⟨Z3326,Z7506,Z3326,Z3326⟩⟩,⟨⟨Z574,Z4806,Z574,Z574⟩,⟨(R u93 Z1488 93),Z5994,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3594,Z7654,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3979,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z991 20),Z5046,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1815,(R (R Z6326 u16 16) u80 80),Z1815,Z1815⟩,⟨Z2681,(R Z7336 u108 108),Z2681,Z2681⟩⟩,⟨⟨(R Z322 u39 39),Z4203,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1160,Z5241,Z1160,Z1160⟩,⟨(R u103 Z2024 103),(R Z6552 u54 54),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z3051 u91 91),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z486,Z4651,Z486,Z486⟩,⟨Z1348,(R Z5588 u91 91),Z1348,Z1348⟩,⟨(R Z2240 u108 108),Z6815,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3392,(R (R Z7547 u54 54) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4837,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1508 29),Z6062,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7071 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3656,(R Z7705 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z159,Z4046,Z159,Z159⟩,⟨(R u20 Z1007 20),Z5096,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1833,Z6364,Z1833,Z1833⟩,⟨(R u56 Z2791 56),(R (R Z7382 u64 64) u108 108),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u103 Z346 103),Z4319,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1193,Z5302,Z1193,Z1193⟩,⟨(R u103 Z2061 103),Z6666,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7462 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z507,Z4736,Z507,Z507⟩,⟨Z1375,(R Z5667 u91 91),Z1375,Z1375⟩,⟨(R u45 Z2302 45),Z6836,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3458,(R Z7581 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z715,Z4904,Z715,Z715⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6154,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2510 113),(R Z7138 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3733,(R Z7748 u108 108),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z7758 u64 64),(R u65 Z19 65)⟩,⟨Z722,Z4911,Z722,Z722⟩,⟨(R u93 Z1595 93),Z6178,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z174,Z4055,Z174,Z174⟩,⟨Z1042,Z5105,Z1042,Z1042⟩,⟨Z1838,(R Z6384 u54 54),Z1838,Z1838⟩,⟨Z2828,(R (R Z7399 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z357,Z4346,Z357,Z357⟩,⟨Z1199,Z5424,Z1199,Z1199⟩,⟨(R u45 Z2084 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R (R Z7468 u16 16) u80 80) u108 108),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,Z4744,Z512,Z512⟩,⟨Z1383,(R Z5697 u91 91),Z1383,Z1383⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6842,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3465,(R Z7590 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R (R Z7802 u64 64) u108 108),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4961,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6278,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7237 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1119 u54 54),Z5151,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1868 u108 108),(R Z6432 u54 54),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z389,Z4444,Z389,Z389⟩,⟨(R u96 Z1241 96),Z5488,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2179,(R (R Z6779 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u124 (R u96 Z3297 96) 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4771,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1471 29),(R (R Z5969 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),(R Z6873 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3564,(R Z7636 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R (R Z7836 u54 54) u64 64),(R u65 Z69 65)⟩,⟨Z936,(R Z4996 u91 91),Z936,Z936⟩,⟨(R Z1763 u102 102),(R (R Z6309 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2613 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z4164,Z290,Z290⟩,⟨Z1143,Z5221,Z1143,Z1143⟩,⟨(R u103 Z2007 103),(R Z6506 u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 Z2988 124),(R (R Z7432 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4511 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R Z5531 u91 91),Z1327,Z1327⟩,⟨Z2211,Z6800,Z2211,Z2211⟩,⟨Z3337,Z7516,Z3337,Z3337⟩⟩,⟨⟨Z585,(R Z4814 u91 91),Z585,Z585⟩,⟨(R u93 Z1493 93),Z6014,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R (R Z7017 u54 54) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3633,(R Z7667 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3994,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z996 20),(R Z5061 u91 91),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1822,(R (R Z6338 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2719 113),Z7344,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4226,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1171,(R Z5252 u91 91),Z1171,Z1171⟩,⟨(R u103 Z2029 103),Z6586,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3085 124),(R (R (R Z7448 u16 16) u54 54) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z495,Z4671,Z495,Z495⟩,⟨Z1355,Z5611,Z1355,Z1355⟩,⟨Z2247,Z6821,Z2247,Z2247⟩,⟨Z3412,(R (R Z7560 u54 54) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4848 u91 91),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z6090,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7080 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3677,(R Z7724 u54 54),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R Z7769 u108 108),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),Z4922,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 Z1643 96),Z6194,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2520 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z185,Z4068,Z185,Z185⟩,⟨(R u93 Z1076 93),Z5114,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,(R Z6398 u64 64),Z1845,Z1845⟩,⟨(R u103 Z2832 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z365,Z4352,Z365,Z365⟩,⟨Z1204,Z5433,Z1204,Z1204⟩,⟨(R u109 Z2122 109),(R Z6747 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7472 u16 16) u80 80) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z524,Z4751,Z524,Z524⟩,⟨Z1413,Z5773,Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R Z6849 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3506,(R Z7605 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,(R Z7809 u54 54),(R u1 Z40 1)⟩,⟨Z883,Z4969,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6292 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z7242,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z261,Z4124,Z261,Z261⟩,⟨Z1124,Z5173,Z1124,Z1124⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z6446 u64 64),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u113 Z2934 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z398,Z4451,Z398,Z398⟩,⟨(R u29 Z1266 29),Z5498,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2185 u108 108),(R (R Z6783 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,(R Z7494 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z563 u91 91),Z4778,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1477 29),Z5976,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z6918,Z2382,Z2382⟩,⟨Z3572,Z7641,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z962,Z5015,Z962,Z962⟩,⟨Z1789,(R (R Z6314 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4172,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1147,Z5228,Z1147,Z1147⟩,⟨(R u103 Z2011 103),Z6518,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z3019,(R (R Z7436 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z465,Z4567,Z465,Z465⟩,⟨Z1332,Z5550,Z1332,Z1332⟩,⟨Z2229,Z6806,Z2229,Z2229⟩,⟨Z3353,Z7522,Z3353,Z3353⟩⟩,⟨⟨(R Z591 u16 16),Z4821,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1497 93),(R Z6028 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3642,(R Z7678 u54 54),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4012,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1000 20),Z5068,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1826,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1826,Z1826⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7352 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z334,Z4232,Z334,Z334⟩,⟨Z1177,Z5271,Z1177,Z1177⟩,⟨(R u56 (R u38 Z2044 38) 56),(R Z6630 u108 108),(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u124 Z3093 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z499,Z4691,Z499,Z499⟩,⟨Z1359,Z5633,Z1359,Z1359⟩,⟨Z2255,(R Z6828 u64 64),Z2255,Z2255⟩,⟨Z3433,Z7570,Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4867,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z6114,Z1553,Z1553⟩,⟨(R u49 Z2492 49),(R Z7100 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3713,(R Z7734 u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R Z7776 u108 108),(R u65 Z27 65)⟩,⟨(R Z772 u80 80),Z4930,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 Z1654 96),Z6222,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2532 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4076 u91 91),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1091,Z5122,Z1091,Z1091⟩,⟨Z1851,Z6406,Z1851,Z1851⟩,⟨(R u56 Z2847 56),(R (R Z7407 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z377 u16 16),Z4400,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1211 56),Z5442,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2151,(R Z6757 u108 108),Z2151,Z2151⟩,⟨(R Z3237 u61 61),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z538,(R Z4756 u91 91),Z538,Z538⟩,⟨(R u20 Z1427 20),Z5838,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2320 109),(R Z6856 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3530,(R Z7612 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3856,(R (R Z7823 u54 54) u108 108),(R u1 Z44 1)⟩,⟨Z926,Z4978,Z926,Z926⟩,⟨(R u38 Z1730 38),(R (R Z6298 u16 16) u80 80),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2589 49),(R Z7278 u54 54),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u38 Z265 38),Z4136,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1132,Z5186,Z1132,Z1132⟩,⟨(R u38 Z1937 38),Z6458,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 Z2952 62),(R (R Z7423 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4475 u91 91),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1304 u91 91),Z5514,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2189,(R (R Z6787 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3323,(R Z7500 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z568,Z4800,Z568,Z568⟩,⟨(R u93 Z1485 93),Z5986,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3589,Z7646,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z986 u84 84) u91 91),Z5037,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u103 Z1808 103),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2662 124),(R Z7331 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z308,Z4195,Z308,Z308⟩,⟨Z1154,(R Z5235 u91 91),Z1154,Z1154⟩,⟨(R u103 Z2019 103),Z6538,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z3030 124),(R (R Z7440 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z478,Z4587,Z478,Z478⟩,⟨Z1342,Z5572,Z1342,Z1342⟩,⟨(R Z2237 u108 108),(R Z6811 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3384,(R Z7532 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z605,Z4831,Z605,Z605⟩,⟨(R u29 Z1505 29),Z6050,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7068 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3651,(R Z7687 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,⟨(R u20 Z1004 20),(R Z5090 u91 91),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1830,Z6354,Z1830,Z1830⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7369 u64 64),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z342 103),Z4251,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1183,Z5293,Z1183,Z1183⟩,⟨Z2048,(R (R Z6650 u64 64) u108 108),Z2048,Z2048⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z503,Z4708,Z503,Z503⟩,⟨Z1369,Z5646,Z1369,Z1369⟩,⟨(R Z2266 u60 60),(R Z6832 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3454,Z7576,Z3454,Z3454⟩⟩,⟨⟨(R Z692 u16 16),Z4889,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1567 29),Z6134,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R Z7121 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3726,Z7742,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R Z7786 u64 64),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4952,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z6246,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u113 Z2552 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4096,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1107,(R Z5132 u91 91),Z1107,Z1107⟩,⟨Z1860,Z6418,Z1860,Z1860⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R Z7411 u16 16) u80 80),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z382,Z4420,Z382,Z382⟩,⟨(R u56 (R u20 Z1220 20) 56),(R Z5449 u91 91),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R Z2158 u46 46),Z6770,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3260,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z545,Z4763,Z545,Z545⟩,⟨(R u124 (R u96 Z1458 96) 124),Z5954,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R u109 Z2324 109),(R (R Z6864 u54 54) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3538,(R Z7622 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R (R Z7831 u64 64) u108 108),(R u65 Z65 65)⟩,⟨(R Z931 u84 84),Z4986,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1759 u102 102),(R (R Z6304 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,Z4151,Z281,Z281⟩,⟨Z1137,Z5212,Z1137,Z1137⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R Z6490 u64 64),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u124 Z2975 124),(R (R Z7428 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z429,(R Z4491 u91 91),Z429,Z429⟩,⟨Z1316,(R Z5522 u91 91),Z1316,Z1316⟩,⟨Z2199,Z6793,Z2199,Z2199⟩,⟨Z3327,(R Z7507 u54 54),Z3327,Z3327⟩⟩,⟨⟨Z575,Z4807,Z575,Z575⟩,⟨(R u93 Z1489 93),Z5998,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6952 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3596,(R Z7655 u54 54),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3980,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z992 20),Z5050,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1818,(R (R Z6328 u16 16) u80 80),Z1818,Z1818⟩,⟨(R (R Z2705 u54 54) u61 61),(R Z7338 u54 54),(R (R Z2705 u54 54) u61 61),(R (R Z2705 u54 54) u61 61)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4207 u91 91),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1164,Z5242,Z1164,Z1164⟩,⟨(R u103 Z2025 103),Z6554,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3079 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z488,Z4652,Z488,Z488⟩,⟨Z1349,(R Z5591 u91 91),Z1349,Z1349⟩,⟨Z2241,(R Z6817 u64 64),Z2241,Z2241⟩,⟨Z3393,(R (R Z7551 u64 64) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R Z615 u108 108),(R Z4839 u91 91),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6066,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2469,(R (R Z7074 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3671,(R Z7707 u54 54),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4047,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1008 20),Z5097,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1834,Z6366,Z1834,Z1834⟩,⟨(R u56 Z2792 56),(R Z7383 u54 54),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z347,Z4332,Z347,Z347⟩,⟨Z1195,Z5306,Z1195,Z1195⟩,⟨(R u103 Z2063 103),(R Z6670 u64 64),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7463 u16 16) u54 54) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z508,Z4737,Z508,Z508⟩,⟨Z1376,(R Z5671 u91 91),Z1376,Z1376⟩,⟨(R u45 Z2303 45),(R Z6838 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3460,Z7582,Z3460,Z3460⟩⟩,⟨⟨(R Z718 u80 80),Z4906,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6156,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2511 113),(R Z7145 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3735,(R (R Z7749 u54 54) u108 108),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33372 ok33372)
