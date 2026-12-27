import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753462083774) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 6420151563962208682000) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 963886874261880872) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 140751448162318) (lf 5973286937) (lf 5973286937))) (node (node (lf 40134925950983) (lf 3359031) (lf 40134925950983) (lf 40134925950983)) (node (lf 11745468587) (lf 6420178589958019465240) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 963875879145553984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348696) (lf 129754720993336) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 87420906365063) (lf 3539297) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766673) (lf 117658348077086) (lf 106114751766673) (lf 106114751766673)) (node (lf 1053954476615417994) (lf 747687708499165220) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577798375) (lf 1044942877501489220) (lf 16577798375) (lf 16577798375))) (node (node (lf 47830836387863) (lf 12214362166) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 15033172046) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 8560036922513145774088) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 1153049061244076102) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 116557896908816) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 7896017207143898185774) (lf 1581247) (lf 1581247)) (node (lf 1008925627905540248) (lf 91269531746326) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110511187435657) (lf 3522881) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577771) (lf 83568118530072) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035937878814244998) (lf 96767426232328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214564909264) (lf 135253218738246) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 79724190736521) (lf 3277173) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579237) (lf 105564659515436) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 101166881374235) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638249700) (lf 1071975470382039128) (lf 15638249700) (lf 15638249700))) (node (node (lf 100615985488019) (lf 14228676692) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772715033) (lf 8264925058224903012382) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834291348) (lf 1153029265873731592) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16443416757))) (node (node (node (lf 10000375941) (lf 3195157) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682161262724) (lf 7084324422609508073488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744817) (lf 8265096203806836424750) (lf 141300197744817) (lf 141300197744817)) (node (lf 1827027) (lf 13959987236) (lf 1827027) (lf 1827027))) (node (node (lf 24740152582155) (lf 3539273) (lf 24740152582155) (lf 24740152582155)) (node (lf 8707709976289488437388) (lf 810731501045317656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614661) (lf 10403086356) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990851) (lf 130857453863016) (lf 1990851) (lf 1990851))) (node (node (lf 82814444134824463330082835) (lf 13087408144) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 100067638165556) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724066449) (lf 1044953871208480856) (lf 114912724066449) (lf 114912724066449)) (node (lf 59930564993069) (lf 9076770962947600744504) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 48929945346069) (lf 963877533244899358) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703129) (lf 7822338308443889827870) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441649815) (lf 11812306956) (lf 119311441649815) (lf 119311441649815)) (lf 7986913385))) (node (node (node (lf 4765048839) (lf 3309861) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 954842291477528592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 864791189248278582) (lf 1728707) (lf 1728707)) (node (lf 1810637) (lf 12349472824) (lf 1810637) (lf 1810637))) (node (node (lf 918813498284261508) (lf 3539287) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155279) (lf 954846689524039704) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107668971721) (lf 12349300792) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 1153022670682914852) (lf 16443613413) (lf 16443613413))) (node (node (lf 10182981059645284720644) (lf 13087522846) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 65424767508503) (lf 112163071557696) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 108860778528776) (lf 16309215443) (lf 16309215443)) (node (lf 7449731119) (lf 8707836088069808390212) (lf 7449731119) (lf 7449731119))) (node (node (lf 119309428007063) (lf 864791188510081078) (lf 119309428007063) (lf 119309428007063)) (node (lf 417819) (lf 1008905279020367912) (lf 417819) (lf 417819)) (node (lf 48934106603545) (lf 82472901722126) (lf 48934106603545) (lf 48934106603545)) (lf 17248985309)))) (node (node (node (node (lf 1138821) (lf 17248821441) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 7822104113566684741648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 119311441764505) (lf 101165002326036) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 79790579942186610048679940) (lf 3522871) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15772016811) (lf 7379409281792660979736) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 8265105220901695832128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 193520556802136) (lf 17181376568) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 96217938911367) (lf 3309923) (lf 96217938911367) (lf 96217938911367)) (node (lf 864788446912544912) (lf 12080021544) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12249124504285601153092) (lf 972867689868099620) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911047) (lf 972886382975057990) (lf 16040911047) (lf 16040911047))) (node (node (lf 84022336846697872777953286) (lf 12885450816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 810734797835272222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771141) (lf 114361021562888) (lf 134704738771141) (lf 134704738771141)) (node (lf 1108019665060905138) (lf 1062977069367787624) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2483101701) (lf 3260681) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 6715326490739862650896) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 7896026214343152943150) (lf 12819226783) (lf 12819226783)) (node (lf 761931) (lf 13959872534) (lf 761931) (lf 761931))) (node (node (lf 900803497552822404) (lf 3260741) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390243469) (lf 6715389545532692463640) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964805) (lf 114359612276744) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 15839395948) (lf 1892581) (lf 1892581))) (node (node (lf 114908697059465) (lf 3375481) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 116559775957036) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 127555161251944) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638233288) (lf 140753059053672) (lf 15638233288) (lf 15638233288))) (node (node (lf 118208171532423) (lf 15033172003) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542169) (lf 7896017198347805163550) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254295) (lf 1153030365385375752) (lf 65426915254295) (lf 65426915254295)) (lf 7986896951))) (node (node (node (lf 13221666949) (lf 3277079) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 7379481334988652527632) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 9445602264933595545776) (lf 7527091336166825705524) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1728667) (lf 135250937036836) (lf 1728667) (lf 1728667))) (node (node (lf 42334217707533) (lf 3359055) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049777679) (lf 8264961083723387158552) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013063) (lf 1044920335634071572) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852597349) (lf 130857722298476) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 12080234548) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229187940496) (lf 140753058881640) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13429720636300764741676) (lf 9076897063737167347768) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31337759285257) (lf 109955995164712) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532897432) (lf 1008893184392675358) (lf 105565532897432) (lf 105565532897432)) (node (lf 135804653068487) (lf 127552744914956) (lf 135804653068487) (lf 135804653068487)) (lf 7986815033))) (node (node (node (lf 13355786375) (lf 3309863) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 95667712540696) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412128261) (lf 7822338321638029361206) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510338079) (lf 14496956504) (lf 6510338079) (lf 6510338079))) (node (node (lf 918828891648401540) (lf 3391835) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403384971431) (lf 8265096191712208519192) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769540) (lf 1704091) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547813) (lf 1153049058962374692) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190661) (lf 1597480) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 123158187999296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158341) (lf 130851011411976) (lf 64327135158341) (lf 64327135158341)) (node (lf 131407344877742) (lf 1153055658179723332) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 119309428007049) (lf 105558351306816) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 918839882200645672) (lf 1548459) (lf 1548459)) (node (lf 5973401673) (lf 101164599672846) (lf 5973401673) (lf 5973401673)) (lf 140753864851676)))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 1138823) (lf 1138823)) (node (lf 855771350710796430) (lf 94567664025616) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 7527091331768779194412) (lf 4362592303) (lf 4362592303)) (node (lf 123709622493385) (lf 135249863294996) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 79791760605869320014209030) (lf 3506491) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403964965) (lf 7895918115857467949080) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217785703672605851654) (lf 1008918473160114252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961617) (lf 127556503011396) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 783713206245908618) (lf 3285391) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3691421747) (lf 13690830888) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323595) (lf 140748495216676) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503777959) (lf 127557308907624) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615582834835) (lf 13691543628) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 918821190502776862) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 7305739390291907379208) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 9003056061838852423768) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 774698303698042896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 7822284274044454305838) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1007711) (lf 17181098006) (lf 1007711) (lf 1007711))) (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 6715398552731947221016) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166964745) (lf 140747891343368) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876131) (lf 2097360) (lf 1876131) (lf 1876131))) (node (node (lf 114910844559501) (lf 3506553) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593337364) (lf 100067235512366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 891820488761327684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 8560172056890246201400) (lf 15906726059) (lf 15906726059))) (node (node (lf 7895918115861830975622) (lf 89620801191966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 8264961087021922041886) (lf 3825639449) (lf 3825639449)) (node (lf 103366625961301253300994070) (lf 8560262102494514708488) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 13798700558169410289718))) (node (node (node (lf 1006706695) (lf 3440927) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 7822239221555506102288) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620096901296) (lf 8265006135112823734324) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510321749) (lf 107763280150566) (lf 6510321749) (lf 6510321749))) (node (node (lf 95117487743115) (lf 3539279) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567594852366) (lf 7896071238244798824472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502125705) (lf 738675561106538518) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693605) (lf 17181868148) (lf 7315693605) (lf 7315693605))) (node (node (lf 29138736029715) (lf 810737553325326360) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002839869819446395028) (lf 105565330604086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229187940496) (lf 1153002877594271752) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15906676941) (lf 8707755023276515573828) (lf 15906676941) (lf 15906676941))) (node (node (lf 10330428896601853558792) (lf 878307491996762156) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499755) (lf 783720896249823272) (lf 499755) (lf 499755)) (node (lf 9076798002144061571222) (lf 17181016076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7852466233))) (node (node (node (lf 11208417415) (lf 3457325) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999397) (lf 109961363914776) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 8265105215404137693238) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321431) (lf 16376004724) (lf 15101321431) (lf 15101321431))) (node (node (lf 43433863553039) (lf 3539291) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 95668115193886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769480) (lf 15838961772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986815079) (lf 8560118003799113007142) (lf 7986815079) (lf 7986815079))) (node (node (lf 810731505810817156) (lf 11677319203) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 117661166649416) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 6125057697579801018376) (lf 64327135043605) (lf 64327135043605)) (node (lf 24696963180) (lf 140751448621126) (lf 24696963180) (lf 24696963180))) (node (node (lf 7969822186296669536392) (lf 109962102161480) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564827) (lf 918844280247222312) (lf 1564827) (lf 1564827)) (node (lf 6510288981) (lf 118756785979406) (lf 6510288981) (lf 6510288981)) (lf 134156258083004)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 8191210140077751713934) (lf 105562780467216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 7896107278036934131756) (lf 4228243487) (lf 4228243487)) (node (lf 1008925627905638600) (lf 1153022669609173012) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 110511187370119) (lf 3408193) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068532865973856059428) (lf 810731499300388888) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 118210990497927) (lf 8265105231896812109908) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445746397716005191888) (lf 13960265798) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9346855575561) (lf 3482023) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 15033172008) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871693) (lf 114360350629926) (lf 130305886871693) (lf 130305886871693)) (node (lf 860261) (lf 135253890302070) (lf 860261) (lf 860261))) (node (node (lf 118208171548823) (lf 639043) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655861) (lf 6641611579735509680158) (lf 3825655861) (lf 3825655861)) (node (lf 8117540287063797563540) (lf 936856483759947784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662517) (lf 1153051262549065832) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 9463472261) (lf 3490065) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 900799095143464976) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028280) (lf 7822338317239982850094) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827037) (lf 91270471270436) (lf 1827037) (lf 1827037))) (node (node (lf 13624270987) (lf 3342663) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 7895990173451506008088) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 10403037198) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 134154915053656) (lf 1892515) (lf 1892515))) (node (node (lf 936845489248256140) (lf 3416479) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 99517816152213) (lf 11677581358) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920480632667160590) (lf 140750642700356) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1071986469458493610) (lf 1153030368606601272) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7896026205551422750854) (lf 864777994370547742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825541145) (lf 7896071241543333707806) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 1153049057083326472) (lf 119311441748119) (lf 119311441748119)) (lf 16577781943))) (node (node (node (lf 2617368583) (lf 3178789) (lf 2617368583) (lf 2617368583)) (node (lf 819750800901554310) (lf 7822284257551779889168) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 680003) (lf 1008905279020580916) (lf 680003) (lf 680003)) (node (lf 15101305037) (lf 127554489745446) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787525) (lf 3408215) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403519221931) (lf 8265042148516679974936) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455598217) (lf 140747555692566) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 8560036937906308562980) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801122309) (lf 107212584894488) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339772796967) (lf 116560447045686) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151123) (lf 91268592222216) (lf 5839151123) (lf 5839151123)) (node (lf 1067481769849749676) (lf 1062963874422947908) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84122774184073) (lf 107214061289518) (lf 84122774184073) (lf 84122774184073)) (node (lf 516139) (lf 1008901980485435432) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 1153030365653811212) (lf 1777753) (lf 1777753)) (lf 1693418338057388088))) (node (node (node (lf 1122313) (lf 3506479) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378440712) (lf 117657945423896) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038111) (lf 108863999754296) (lf 14967038111) (lf 14967038111))) (node (node (lf 43433863536647) (lf 3440993) (lf 43433863536647) (lf 43433863536647)) (node (lf 8781505959233624260750) (lf 109961766567966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7181295691) (lf 16510050422) (lf 7181295691) (lf 7181295691)) (node (lf 7449927719) (lf 1044936280431722552) (lf 7449927719) (lf 7449927719))) (node (node (lf 954862087049461892) (lf 12080930868) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617327796375) (lf 117661435084876) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530437) (lf 1153011673687425032) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852679219) (lf 9002983994349209714758) (lf 7852679219) (lf 7852679219))) (node (node (lf 221203) (lf 123158389325902) (lf 221203) (lf 221203)) (node (lf 855787295240175770) (lf 1008916274136809512) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5973385241) (lf 17181032462) (lf 5973385241) (lf 5973385241)) (lf 17248936127))))) (node (node (node (node (node (lf 155653) (lf 135255903944894) (lf 155653) (lf 155653)) (node (lf 10551816850382935736334) (lf 6641512492847125954576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 1008922871206674472) (lf 12953559221) (lf 12953559221)) (node (lf 103971162662587912732344344) (lf 82473304375316) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 22541666230281) (lf 3408183) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234443) (lf 6641539518842936737816) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 1008911876090347584) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348696) (lf 130854232637496) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 96216999387271) (lf 3162467) (lf 96216999387271) (lf 96216999387271)) (node (lf 864788446912544912) (lf 123155906297886) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1679437) (lf 828752501791981604) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 1062957276011003972) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447000599) (lf 13087719478) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 117661971955796) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237829) (lf 828759097586679816) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880275) (lf 1044953874765250648) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 117657408552976) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 1008925627771322520) (lf 11812388886) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 684626317392527492) (lf 3547567) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739125925) (lf 963853888912687128) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466154191170060422) (lf 828747552714588168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214430691536) (lf 17181491270) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 97316511015053) (lf 3162487) (lf 97316511015053) (lf 97316511015053)) (node (lf 29140480991253) (lf 109962706092076) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306960629957) (lf 101166881923128) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541542600) (lf 140751985311832) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118208171532435) (lf 14362001443) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655849) (lf 7527082316872943042590) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 936857583271591944) (lf 1761367) (lf 1761367)) (lf 134705544077493))) (node (node (node (lf 11074117765) (lf 3277077) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 774698305979777040) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 8265105211006091182126) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827019) (lf 118758262374436) (lf 1827019) (lf 1827019))) (node (node (lf 42332338626571) (lf 3391821) (lf 42332338626571) (lf 42332338626571)) (node (lf 1433647) (lf 7896017195049270280216) (lf 1433647) (lf 1433647)) (node (lf 119310502125765) (lf 738675560972320788) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990819) (lf 134155988795496) (lf 1990819) (lf 1990819))) (node (node (lf 10134659219) (lf 107212047712272) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 105565196386356) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556881) (lf 140751984877656) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315693645) (lf 9003056044246666379320) (lf 7315693645) (lf 7315693645))) (node (node (lf 31337759301641) (lf 1008913529518686238) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532897460) (lf 7896125284738862252062) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804250415255) (lf 101164465455116) (lf 135804250415255) (lf 135804250415255)) (lf 7986913369))) (node (node (node (lf 9597689991) (lf 3326245) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 86871619387416) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 7822284278442500816950) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 13154779204) (lf 1826911) (lf 1826911))) (node (node (lf 7527046280383705464964) (lf 3211609) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458762415) (lf 963853888912998424) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311039013001) (lf 13154607172) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676933) (lf 7969885242734605287460) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516071190675) (lf 327715) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 12885540928) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 13959757832) (lf 14430134419) (lf 14430134419)) (node (lf 13503516619794991923246) (lf 1153040265016705092) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101715094446217) (lf 1008913531129298998) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 864791188308672552) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348809) (lf 90169483231246) (lf 53332287348809) (lf 53332287348809)) (lf 17248985277)))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 1204357) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 7895891089861657165840) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548469) (lf 7822230229749414133804) (lf 1548469) (lf 1548469)) (node (lf 123709622509769) (lf 13959856148) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 79791760533807327459983364) (lf 3359035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15771984011) (lf 7526983234382605828120) (lf 15771984011) (lf 15771984011)) (node (lf 1630279) (lf 918844280381472840) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 108864805060676) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 6420178585566483398790) (lf 3342691) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105564995960976) (lf 12214255656) (lf 105564995960976) (lf 105564995960976)) (node (lf 12249052438445024641036) (lf 1044925283906158628) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911015) (lf 1044943977013116998) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517438318590189256710) (lf 13087801408) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 819741997224230942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 972874285662797832) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 140753059315816) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 7084261372214724771856) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564847) (lf 8264961095818015064110) (lf 1564847) (lf 1564847)) (node (lf 1007709) (lf 118757322850326) (lf 1007709) (lf 1007709))) (node (node (lf 900803498022609030) (lf 3293509) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130304007577765) (lf 7084324427007554584600) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 972862740790706184) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 15973613678) (lf 1925349) (lf 1925349))) (node (node (lf 114910844559503) (lf 3424633) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987297813) (lf 117659287601196) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707800064226900869260) (lf 114361558589496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 140753327489132) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782210711) (lf 15033720928) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 8264952079822667284510) (lf 4362543157) (lf 4362543157)) (node (lf 47834326425623) (lf 972891877848842248) (lf 47834326425623) (lf 47834326425623)) (lf 7986798679))) (node (node (node (lf 13221798021) (lf 3424537) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 7822230214356251344912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231151800) (lf 8264961099116549947444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1663131) (lf 17181212708) (lf 1663131) (lf 1663131))) (node (node (lf 9887652990688889487364) (lf 3440975) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142112669538808283150) (lf 7527136356769936703512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035271) (lf 140747420688404) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258181) (lf 135255768875116) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161436819) (lf 10939990040) (lf 14161436819) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 116560312827956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912656949392) (lf 140753058619496) (lf 114912656949392) (lf 114912656949392)) (node (lf 15906726093) (lf 936857587298123844) (lf 15906726093) (lf 15906726093))) (node (node (lf 48929945329673) (lf 13086867496) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565532881048) (lf 7896161313535881281566) (lf 105565532881048) (lf 105565532881048)) (node (lf 135804116066455) (lf 129751768203276) (lf 135804116066455) (lf 135804116066455)) (lf 7986683961))) (node (node (node (lf 10134610055) (lf 3326247) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999399) (lf 98966247473176) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376054863) (lf 15570698344) (lf 6376054863) (lf 6376054863))) (node (node (lf 1171471) (lf 3440987) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 8265105198911463276568) (lf 131403384971407) (lf 131403384971407)) (node (lf 7969930299079227113608) (lf 1704059) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369543845) (lf 828759099599945766) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235077) (lf 11544059948) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 112163608428616) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610181) (lf 134149546344456) (lf 64327403610181) (lf 64327403610181)) (node (lf 7449976937) (lf 972891882009591878) (lf 7449976937) (lf 7449976937))) (node (node (lf 828746454143238280) (lf 954868679756505152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 105558351282216) (lf 1548443) (lf 1548443)) (node (lf 48934106505241) (lf 107761669537806) (lf 48934106505241) (lf 48934106505241)) (lf 140753864851644)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 999886538786652302) (lf 95667175669776) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 864785691690139692) (lf 4362592287) (lf 4362592287)) (node (lf 123709622493337) (lf 17181081620) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 79791760605869320014209028) (lf 3522875) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926403964941) (lf 8264852997332330070040) (lf 59926403964941) (lf 59926403964941)) (node (lf 98531217821732469624815622) (lf 7896161338824648720460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345474265) (lf 130855037943876) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 783713206245908614) (lf 3375473) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282405043) (lf 639016) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082829) (lf 828753601303609382) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 129756332163180) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118207768879251) (lf 13690830915) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 1008893184392364062) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206549) (lf 8560117987306438590472) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 9076843038133824847960) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 810727101253877776) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 7896071250339426730030) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 680011) (lf 1153022669743390742) (lf 680011) (lf 680011))) (node (node (lf 9597722763) (lf 3227975) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 7084333434206809341976) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 10403020812) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 127557845188696) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559497) (lf 3539321) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593222676) (lf 105564793733166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028197523471) (lf 114362363895876) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 1153029269094957112) (lf 16040943819) (lf 16040943819))) (node (node (lf 7896026205551489900690) (lf 107212987236382) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953443865) (lf 7527136360068471586846) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038939215151126) (lf 8707836055084459556872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577880279))) (node (node (node (lf 1543577607) (lf 3473695) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 7379562399781945344016) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 7896107282434980642868) (lf 565315) (lf 565315)) (node (lf 6510321741) (lf 108862791794726) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787531) (lf 3391829) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567594819598) (lf 8265006119719660945432) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147913) (lf 96767089795094) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 17181884534) (lf 7852564549) (lf 7852564549))) (node (node (lf 46732801122323) (lf 819744752580083736) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 109963377180726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 82472499068936) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 1153030369411907652) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330573028832560988180) (lf 918841537910636588) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499739) (lf 918828887084204072) (lf 499739) (lf 499739)) (node (lf 9076770979996205891734) (lf 1044931879969292300) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7047159865))) (node (node (node (lf 13355901063) (lf 3522861) (lf 13355901063) (lf 13355901063)) (node (lf 57727112224777) (lf 112160387203096) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 7896107289032050409536) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 16510222454) (lf 1843423) (lf 1843423))) (node (node (lf 43432789794827) (lf 3318163) (lf 43432789794827) (lf 43432789794827)) (node (lf 8781442908838841073806) (lf 98966650126366) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443753096) (lf 15973179502) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274567) (lf 7969885243834116915238) (lf 7047274567) (lf 7047274567))) (node (node (lf 954846693886673028) (lf 11678277678) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107859607) (lf 123158724870216) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 6789140484234552836104) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 24696963176) (lf 8560262136579375169606) (lf 24696963176) (lf 24696963176))) (node (node (lf 972878684850667656) (lf 109964249645128) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466539) (lf 109956397858856) (lf 1466539) (lf 1466539)) (node (lf 53332287332377) (lf 127552879132686) (lf 53332287332377) (lf 53332287332377)) (lf 17249001711)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 109960827043856) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 6715425586424339398702) (lf 12953575607) (lf 12953575607)) (node (lf 8265118743802991411352) (lf 7969885233938512265236) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 84122371432581) (lf 3440961) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532865973856059404) (lf 819738698689347608) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127008023044231) (lf 10402988040) (lf 127008023044231) (lf 127008023044231)) (node (lf 1013431976714764496) (lf 118760544075846) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 149534722342924) (lf 3506545) (lf 149534722342924) (lf 149534722342924)) (node (lf 16308953267) (lf 95669054717996) (lf 16308953267) (lf 16308953267)) (node (lf 121510062301381) (lf 972868789379727398) (lf 121510062301381) (lf 121510062301381)) (node (lf 860233) (lf 17181573296) (lf 860233) (lf 860233))) (node (node (lf 100615582834823) (lf 1597518) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558569) (lf 7084333437505344225310) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 7969876220142187741192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706483601589) (lf 9076897090125446414440) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 10000343173) (lf 10000343173)) (node (lf 810742502000967812) (lf 963849490866176016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223011896) (lf 8265060175009817395246) (lf 175926223011896) (lf 175926223011896)) (node (lf 1810643) (lf 11812503588) (lf 1810643) (lf 1810643))) (node (node (lf 13624500363) (lf 3375433) (lf 13624500363) (lf 13624500363)) (node (lf 8707655931444491223180) (lf 8264925054926368129048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745161) (lf 738675560569667598) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990891) (lf 135254426697816) (lf 1990891) (lf 1990891))) (node (node (lf 936845489248256136) (lf 3383707) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702322573477) (lf 116559910174766) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879339945998) (lf 1044943975603830854) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1941613) (lf 140751448506424) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 900827138461597726) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 8265006123018195828766) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 78074720927756) (lf 122610110881991) (lf 122610110881991)) (lf 16577650871))) (node (node (node (lf 4764852231) (lf 3195173) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981531652258) (lf 900799095546380304) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1614019) (lf 8265105214304626065460) (lf 1614019) (lf 1614019)) (node (lf 1843421) (lf 130853024677926) (lf 1843421) (lf 1843421))) (node (node (lf 112711552868493) (lf 3424599) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155303) (lf 918817892102406168) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906181) (lf 11007123492) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 1044931881579905060) (lf 16443580645) (lf 16443580645))) (node (node (lf 10182836929063844724740) (lf 963877532842246168) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 117659958689846) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430150867) (lf 11812274184) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 1098992671441977412) (lf 1957999) (lf 1957999))) (node (node (lf 101715094462613) (lf 819754099167117364) (lf 101715094462613) (lf 101715094462613)) (node (lf 516123) (lf 864790088797028392) (lf 516123) (lf 516123)) (node (lf 53332287348821) (lf 972891878117277708) (lf 53332287348821) (lf 53332287348821)) (lf 1693417238545760312))) (node (node (node (lf 13745036271623) (lf 3522863) (lf 13745036271623) (lf 13745036271623)) (node (lf 10920940896786378424328) (lf 123155503644696) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 117111747289221) (lf 7896125303430559924288) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826975) (lf 13960151096) (lf 1826975) (lf 1826975))) (node (node (lf 43433863667727) (lf 3473761) (lf 43433863667727) (lf 43433863667727)) (node (lf 106114751783085) (lf 112160789856286) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772262603) (lf 16509788278) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 140749837828152) (lf 7986798663) (lf 7986798663))) (node (node (lf 954862087250813060) (lf 12080144436) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135801968418983) (lf 123158993305676) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771155) (lf 792724803009429512) (lf 134704738771155) (lf 134704738771155)) (node (lf 111830139851395719213236274) (lf 9076770970644182138950) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1302683) (lf 83572547584016) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 954875276826345512) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 6789140487533087719438) (lf 6510288969) (lf 6510288969)) (lf 140753999085790))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2105569) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 7084234350616960499728) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 1008923970718318632) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509781) (lf 1153003977911222292) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 40133852274697) (lf 3424567) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772000427) (lf 6715326495137909162008) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 7896161332227578953792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520556818524) (lf 134152767569976) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 96217938927759) (lf 3195235) (lf 96217938927759) (lf 96217938927759)) (node (lf 105564995961004) (lf 11543085096) (lf 105564995961004) (lf 105564995961004)) (node (lf 42336231399437) (lf 882795697320525860) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 1071964475265761348) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650327059) (lf 12885426211) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 123159530176596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007239381) (lf 882802293115224072) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880243) (lf 1062968273274765400) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 872488965) (lf 3178761) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 123154966773776) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 7084369475098456277038) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 101165136543766) (lf 778333) (lf 778333))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 1008889885857480728) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575395639430) (lf 882790748243132424) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 876647) (lf 14497218648) (lf 876647) (lf 876647))) (node (node (lf 114908697059469) (lf 3252619) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538930286629) (lf 112161729380396) (lf 33538930286629) (lf 33538930286629)) (node (lf 130305886822541) (lf 108863463579718) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108541542600) (lf 1062977067220303976) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655833) (lf 810734799580200990) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254343) (lf 7969885227341442498568) (lf 65426915254343) (lf 65426915254343)) (lf 1103514964915290292))) (node (node (node (lf 13221601413) (lf 3162391) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 6715398548333900709904) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197695665) (lf 7084369478396991160372) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826971) (lf 127554355527716) (lf 1826971) (lf 1826971))) (node (node (lf 24740152582149) (lf 3440973) (lf 24740152582149) (lf 24740152582149)) (node (lf 34637770711055) (lf 8264952076524132401176) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147973) (lf 747682760227078164) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 135255500439656) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161191059) (lf 900827137522073616) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 109963242962996) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085524113) (lf 1071984265065775208) (lf 123709085524113) (lf 123709085524113)) (node (lf 7315693613) (lf 9076843020541638803512) (lf 7315693613) (lf 7315693613))) (node (node (lf 48929945346057) (lf 95668450738216) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992472) (lf 8265060166213724373022) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116164807) (lf 13959790604) (lf 135804116164807) (lf 135804116164807)) (lf 7986913337))) (node (node (node (lf 10134560903) (lf 3162407) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 10200875032) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 7896071254737473241142) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338135) (lf 13288996934) (lf 6510338135) (lf 6510338135))) (node (node (lf 918828891648401546) (lf 3277145) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131403519221903) (lf 1008889885857792024) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 13288824902) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676901) (lf 8560262117887677497380) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108257235091) (lf 1335336) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 116561118134336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929188018558074372242) (lf 118756383326216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040943791) (lf 8707908145663846449220) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280490633) (lf 900825483422752832) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 900819985864507432) (lf 1564861) (lf 1564861)) (node (lf 6510288983) (lf 91268994875406) (lf 6510288983) (lf 6510288983)) (lf 17248919773)))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1335429) (lf 1335429)) (node (lf 105014031999119) (lf 86871082516496) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548461) (lf 7896017206044386557996) (lf 1548461) (lf 1548461)) (node (lf 123709622509721) (lf 118757188632596) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 711652309242986520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47834058006599) (lf 8265096218100487585864) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345490649) (lf 13960249412) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 711647915559436422) (lf 3244397) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105564995944592) (lf 12885426216) (lf 105564995944592) (lf 105564995944592)) (node (lf 12249124504285601153036) (lf 1071946881670430756) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577781959) (lf 140750777352262) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517546404981246148614) (lf 13422362691) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 864777994169024542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771093) (lf 1044931879700856840) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679253) (lf 140753461969006) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1409392645) (lf 3326217) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 7379409277394614468624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564831) (lf 7527136368864564609070) (lf 1564831) (lf 1564831)) (node (lf 761883) (lf 127553416003606) (lf 761883) (lf 761883))) (node (node (lf 900803498022609028) (lf 3342661) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915728511117) (lf 7527046284777389129752) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 1044920334828765192) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 16376266868) (lf 1990885) (lf 1990885))) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (node (lf 93089501971846011145191444) (lf 123156845821996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132620) (lf 1044936279022436408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 140753461706862) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782145159) (lf 15033172035) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339638497305) (lf 7084369466302363254814) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426780905495) (lf 1044949471886901256) (lf 65426780905495) (lf 65426780905495)) (lf 7986798647))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 7084369458605781860368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151792) (lf 7379562419573154644020) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 999920077649821850) (lf 11812519974) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 9887797105876965343236) (lf 3457359) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11142328850567594852390) (lf 864774696573861912) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912455614601) (lf 140747421474836) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258149) (lf 135255903092846) (lf 7047258149) (lf 7047258149))) (node (node (lf 7748434236364146507923) (lf 10201096216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 117659824472116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734800) (lf 78074452492296) (lf 123159329734800) (lf 123159329734800)) (node (lf 15906726061) (lf 7969885260326791331908) (lf 15906726061) (lf 15906726061))) (node (node (lf 48932092846101) (lf 123156241842216) (lf 48932092846101) (lf 48932092846101)) (node (lf 516157) (lf 8265096195010743402526) (lf 516157) (lf 516157)) (node (lf 9076798002144061571270) (lf 130851279847436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7852597337))) (node (node (node (lf 11208351879) (lf 3457321) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 100065759117336) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 963870381587415094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054815) (lf 15839133804) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603766799) (lf 3473755) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 10603528222) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 14496784472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9003074085041038983332) (lf 114361021808678) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117110136316053) (lf 11543273516) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957911) (lf 13422411848) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 135249057988616) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317522370664) (lf 1044949476047650886) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 972861642219094152) (lf 963875879145463872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 963875879145439272) (lf 1564851) (lf 1564851)) (node (lf 5973401625) (lf 108861181181966) (lf 5973401625) (lf 5973401625)) (lf 140753864720572)))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1335431) (lf 1335431)) (node (lf 999903581552459926) (lf 98965710602256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 7896071249239915102252) (lf 4228309039) (lf 4228309039)) (node (lf 119311307448473) (lf 140749300727828) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 774702701744554008) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821735768159698950) (lf 1008922871206674510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345474257) (lf 135253084520516) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 783713206178758790) (lf 3441009) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 14227767336) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871749) (lf 882796796832153638) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 130855843790958) (lf 1908841) (lf 1908841))) (node (node (lf 87421443301511) (lf 13691805772) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813353) (lf 7084324430306089467934) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 1153022668803866632) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 1153049062452035672) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630683653) (lf 3408145) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 819734300642836496) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 8265006131814288850990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1007699) (lf 140751448227862) (lf 1007699) (lf 1007699))) (node (node (lf 13624254603) (lf 3260743) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 7527055291976643887128) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745221) (lf 96767426265100) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990887) (lf 129756868477016) (lf 1990887) (lf 1990887))) (node (node (lf 792713258540826760) (lf 3187075) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101716973740197) (lf 109962840309806) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920488879339946054) (lf 972885282054144068) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943787) (lf 7969885253729721565240) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026202252887867526) (lf 878296495940796446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543145) (lf 864777995108745246) (lf 4362543145) (lf 4362543145)) (node (lf 119311441748167) (lf 1153040260990173192) (lf 119311441748167) (lf 119311441748167)) (lf 16577880247))) (node (node (node (lf 2617319431) (lf 3490079) (lf 2617319431) (lf 2617319431)) (node (lf 127005338427527) (lf 7527136352371890192400) (lf 127005338427527) (lf 127005338427527)) (node (lf 581699) (lf 8265060178308352278580) (lf 581699) (lf 581699)) (node (lf 6241820749) (lf 13960003622) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552835723) (lf 3424597) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510375) (lf 7822320290746845429784) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013061) (lf 96767090581526) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564517) (lf 6789149506826970382372) (lf 7852564517) (lf 7852564517))) (node (node (lf 29138736029701) (lf 864780748853870616) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857885867424645268) (lf 112162400469046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 1153003977105915912) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 972891881875374148) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573028832560988168) (lf 864786790262095907) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1007677) (lf 864786790262095912) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061472918) (lf 140749300662284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1693418338862825528))) (node (node (node (lf 13356032135) (lf 3359023) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 10201186328) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 8265042170506912530496) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321375) (lf 2097328) (lf 15101321375) (lf 15101321375))) (node (node (lf 43433863536651) (lf 3375457) (lf 43433863536651) (lf 43433863536651)) (node (lf 8781505959783715651726) (lf 100066161770526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663051) (lf 16375832692) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 140751448358950) (lf 7047274535) (lf 7047274535))) (node (node (lf 954862087250813074) (lf 11677491246) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802102669479) (lf 13690847308) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 7969732104954111623176) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 24696946792) (lf 8707836089169320017990) (lf 24696946792) (lf 24696946792))) (node (node (lf 972878684850651272) (lf 963880284506996808) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466523) (lf 954873077803057192) (lf 1466523) (lf 1466523)) (node (lf 5973385289) (lf 130851414065166) (lf 5973385289) (lf 5973385289)) (lf 17249001695)))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 112159850332176) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 7084360467899201519662) (lf 12953575599) (lf 12953575599)) (node (lf 1008925627905638552) (lf 140751448211476) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 110510650499205) (lf 3473729) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390292645) (lf 864774695634141208) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575462789314) (lf 738675560167014408) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1153045214564942040) (lf 127556637229126) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 149534722342920) (lf 3539313) (lf 149534722342920) (lf 149534722342920)) (node (lf 8929043885775664726162) (lf 98967589650476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 1044926383417786406) (lf 130306155323589) (lf 130306155323589)) (node (lf 860201) (lf 1044953872617767000) (lf 860201) (lf 860201))) (node (node (lf 118207768879239) (lf 14228414548) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558553) (lf 7527055295275178770462) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 8560172030501967134728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443547861))) (node (node (node (lf 11074084997) (lf 3522835) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682631049378) (lf 1008885487810969616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691389105) (lf 963865983540903982) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810635) (lf 101166076067876) (lf 1810635) (lf 1810635))) (node (node (lf 7453250302387237781643) (lf 3424585) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 6715425574329711493144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101532535098123534404) (lf 96767426281486) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1925315) (lf 17181638744) (lf 1925315) (lf 1925315))) (node (node (lf 936845489248239752) (lf 10939924496) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702322573461) (lf 117659421818926) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879339913230) (lf 140750776918086) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7315742797) (lf 8560262128882793775160) (lf 7315742797) (lf 7315742797))) (node (node (lf 13745439023113) (lf 107212987547678) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 7527172388865490616350) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610110881943) (lf 1153002877862707212) (lf 122610110881943) (lf 122610110881943)) (lf 135805189939383))) (node (node (node (lf 2617434119) (lf 3227941) (lf 2617434119) (lf 2617434119)) (node (lf 1035923583015338118) (lf 7822320286348798918672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630403) (lf 7379562420672666271798) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 135251071254566) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552835717) (lf 3473751) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318524477583) (lf 7822338305145354944536) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502109321) (lf 11141341222) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 140749300858916) (lf 15638241477) (lf 15638241477))) (node (node (lf 10182981059645284720658) (lf 10940039198) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 31339772698647) (lf 123157516910646) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 101164197019656) (lf 16309199059) (lf 16309199059)) (node (lf 7449960527) (lf 140751448604740) (lf 7449960527) (lf 7449960527))) (node (node (lf 101715094462601) (lf 864790095440904244) (lf 101715094462601) (lf 101715094462601)) (node (lf 1007679) (lf 900818886352863272) (lf 1007679) (lf 1007679)) (node (lf 48934106603593) (lf 140751448145932) (lf 48934106603593) (lf 48934106603593)) (lf 1007731))) (node (node (node (lf 22541129293831) (lf 3391797) (lf 22541129293831) (lf 22541129293831)) (node (lf 1400875) (lf 711652306692849688) (lf 1400875) (lf 1400875)) (node (lf 125907840311429) (lf 8265060184905422045248) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 118759604551736) (lf 1843297) (lf 1843297))) (node (node (lf 87420906365067) (lf 3490145) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524526737) (lf 10603839518) (lf 97318524526737) (lf 97318524526737)) (node (lf 13758980235) (lf 2097307) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 891820490170613828) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 14227767374) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307530389) (lf 6789149491433807593480) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896691) (lf 1153040265150922822) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 5829855753602429288464) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 1008918473160097832) (lf 4362575925) (lf 4362575925)) (node (lf 53332287234073) (lf 882802293517877262) (lf 53332287234073) (lf 53332287234073)) (lf 140753999085758))))) (node (node (node (node (node (lf 1106053) (lf 2105537) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 684626313432203280) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581245) (lf 7379508371979579588652) (lf 1581245) (lf 1581245)) (node (lf 119311441764553) (lf 11812372500) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 40134926082057) (lf 3506487) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452171) (lf 7084261376612771282968) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 8265096213702441074752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 193520556818520) (lf 135252279214136) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 96217938911371) (lf 3260771) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318457409680) (lf 11677319208) (lf 97318457409680) (lf 97318457409680)) (node (lf 59928551661581) (lf 891802896575283236) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 140750643134532) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447049751) (lf 12886237248) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 123159664394326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510599237781) (lf 891809492369981448) (lf 121510599237781) (lf 121510599237781)) (node (lf 16309182643) (lf 140751985573976) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 711647908646338576) (lf 1351717) (lf 1351717)) (node (lf 1564855) (lf 7527091332868290822190) (lf 1564855) (lf 1564855)) (node (lf 761939) (lf 108861718052886) (lf 761939) (lf 761939))) (node (node (lf 900799099506311300) (lf 3195205) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511141) (lf 6641602569237720039448) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 891797947497889800) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 15570960488) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 97316511015049) (lf 3277175) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638464533) (lf 11543363628) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 118759068229720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638249672) (lf 1071984266475061352) (lf 15638249672) (lf 15638249672))) (node (node (lf 100615985488007) (lf 14362894422) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542185) (lf 7822230222052832739358) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106488855) (lf 8560181037701221892104) (lf 48934106488855) (lf 48934106488855)) (lf 2023543))) (node (node (node (lf 11074183301) (lf 3211543) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 7084333429808762830864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 869299194305118384) (lf 7379517383576880857140) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1728715) (lf 130852890460196) (lf 1728715) (lf 1728715))) (node (node (lf 42332338626565) (lf 3539277) (lf 42332338626565) (lf 42332338626565)) (node (lf 61027123585063) (lf 7084369463003828371480) (lf 61027123585063) (lf 61027123585063)) (node (lf 110514274869385) (lf 96767426330644) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 17181769832) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 107212048023568) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 112162266251316) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 1108013062084804712) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315497005) (lf 1153049060304551992) (lf 7315497005) (lf 7315497005))) (node (node (lf 48932092846103) (lf 107214061027368) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717040857240) (lf 963857187447881758) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804116164759) (lf 118756651761676) (lf 135804116164759) (lf 135804116164759)) (lf 7986815065))) (node (node (node (lf 11208302727) (lf 3211559) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 94568200896536) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042086981) (lf 8265006136212335362102) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338127) (lf 1704112) (lf 6510338127) (lf 6510338127))) (node (node (lf 918828891447050372) (lf 3359067) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96218744414351) (lf 7896161310237346398232) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 1703963) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547845) (lf 1153040262869221412) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136283283) (lf 548904) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 117660629778496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 1153049061109858372) (lf 16040911023) (lf 16040911023))) (node (node (lf 119309428007061) (lf 918841539252813888) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548467) (lf 1008906378532012072) (lf 1548467) (lf 1548467)) (node (lf 53332287348761) (lf 11812323342) (lf 53332287348761) (lf 53332287348761)) (lf 17248919741)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 122606218043535) (lf 9664004112) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592311) (lf 7084369473998944649260) (lf 4362592311) (lf 4362592311)) (node (lf 119311441666201) (lf 127553281785876) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 79791760605869319544422404) (lf 3473723) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 7822131139562495524888) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 8265105225299742343240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345490641) (lf 118760409858116) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 783705509597364358) (lf 3244399) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 13422362664) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 140748495478820) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 118761215885400) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301523) (lf 13423370312) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 900806791724859422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 7231952413996934955016) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679221) (lf 8707908156658962727000) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 711647911196475408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 864786791201767470) (lf 1581121) (lf 1581121)) (node (lf 778315) (lf 135249997512726) (lf 778315) (lf 778315))) (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 6641611576436974796824) (lf 130304812916909) (lf 130304812916909)) (node (lf 57730333745223) (lf 1098963530357309448) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876163) (lf 16510484598) (lf 1876163) (lf 1876163))) (node (node (lf 114908697043081) (lf 3473785) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337380) (lf 98967723868206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 140749837656120) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 7305793459875714990136) (lf 15906726091) (lf 15906726091))) (node (node (lf 6715326495144419672198) (lf 15033983072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639465) (lf 7527091324072197799966) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151174) (lf 140751448113160) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986667575))) (node (node (node (lf 1105927) (lf 3408159) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 819734302253563920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231119024) (lf 7896071253637961613364) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810525) (lf 101166210285606) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017446539126980612) (lf 3490127) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328842320922066958) (lf 7822284261949826400280) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107668906183) (lf 10403102742) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693637) (lf 135256305746036) (lf 7315693637) (lf 7315693637))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 123157382692916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329702032) (lf 81372987424776) (lf 123159329702032) (lf 123159329702032)) (node (lf 130307900154029) (lf 8560181070686570725444) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48932092846089) (lf 123158389325864) (lf 48932092846089) (lf 48932092846089)) (node (lf 499763) (lf 8265105202209998159902) (lf 499763) (lf 499763)) (node (lf 8191327264458147414166) (lf 135249326424076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7852597305))) (node (node (node (lf 13355835527) (lf 3391789) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 105563317338136) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 1008906378532208694) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 15973351534) (lf 6375989279) (lf 6375989279))) (node (node (lf 43432789811215) (lf 3490139) (lf 43432789811215) (lf 43432789811215)) (node (lf 7010555477762724118670) (lf 94568603549726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262138234951729288) (lf 15570526312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 1044931881714122790) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136283269) (lf 13087637548) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669491) (lf 116561655005256) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610133) (lf 17180983304) (lf 64327403610133) (lf 64327403610133)) (node (lf 202317522370664) (lf 1062963874557165638) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 972878684850667668) (lf 1008913531800387648) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 1008911876090232872) (lf 1564843) (lf 1564843)) (node (lf 53332287332425) (lf 13959806990) (lf 53332287332425) (lf 53332287332425)) (lf 140753327849660)))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 999903581552459918) (lf 100065222246416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 8265006130714777223212) (lf 4228309023) (lf 4228309023)) (node (lf 123709622395033) (lf 7305739396888977145876) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110510650499207) (lf 3375425) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068316684945203691532) (lf 783709901133512728) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127008023060679) (lf 1008923970718318670) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345441489) (lf 17181474884) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 14362001448) (lf 16308936883) (lf 16308936883)) (node (lf 112713566560397) (lf 891803996086911014) (lf 112713566560397) (lf 112713566560397)) (node (lf 860263) (lf 134154378674292) (lf 860263) (lf 860263))) (node (node (lf 100615985504407) (lf 1335374) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813337) (lf 7527046288075924013086) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406084) (lf 7305793433487435923464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662549) (lf 9076897081329353392216) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630814725) (lf 3457297) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 864770297587630096) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028284) (lf 7527172397661583638574) (lf 175926223028284) (lf 175926223028284)) (node (lf 104576584825608356753915930) (lf 1153040261929697302) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476787339) (lf 3293511) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 783709903281045528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166948361) (lf 1044920335097200652) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 130856380121176) (lf 1892547) (lf 1892547))) (node (node (lf 936828446616682632) (lf 3219847) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025331) (lf 112161863598126) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322848423038629232654) (lf 1044942876092203076) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15772246187) (lf 8560181064089500958776) (lf 15772246187) (lf 15772246187))) (node (node (lf 7896026205551489900678) (lf 878301993499017246) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543129) (lf 7822284265248361283614) (lf 4362543129) (lf 4362543129)) (node (lf 135804250415315) (lf 8707908112678497615880) (lf 135804250415315) (lf 135804250415315)) (lf 16577781975))) (node (node (node (lf 4764803079) (lf 3522847) (lf 4764803079) (lf 4764803079)) (node (lf 127005875298439) (lf 864770298527350800) (lf 127005875298439) (lf 127005875298439)) (node (lf 614467) (lf 963869282075787316) (lf 614467) (lf 614467)) (node (lf 15101305045) (lf 118758396592166) (lf 15101305045) (lf 15101305045))) (node (node (lf 95117487743109) (lf 3359063) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524510351) (lf 7896107267041817853976) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035269) (lf 1044920335768289302) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 7969741127546529169444) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801155093) (lf 864774695835664408) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 12214452278) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 90169080578056) (lf 5704933395) (lf 5704933395)) (node (lf 15906480301) (lf 1044949475913433156) (lf 15906480301) (lf 15906480301))) (node (node (lf 10330573028832560971784) (lf 864786790463569966) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516147) (lf 900815587817930792) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 1153029266142167052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1693418338862694456))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940896786378440740) (lf 116558433779736) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 125907571875973) (lf 918839882334961728) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827031) (lf 107764488110136) (lf 1827031) (lf 1827031))) (node (node (lf 43432789794823) (lf 3408225) (lf 43432789794823) (lf 43432789794823)) (node (lf 8781505959783715618958) (lf 105563719991326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302231115) (lf 16509747227) (lf 5302231115) (lf 5302231115)) (node (lf 7449927751) (lf 8560262118987189125158) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230218758660702340) (lf 13087653934) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669463) (lf 116561923440716) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 8560027915313891016712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 8781623065464292442182) (lf 7986913395) (lf 7986913395))) (node (node (lf 253979) (lf 117660831105102) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 963880277192015912) (lf 1400987) (lf 1400987)) (node (lf 48933972287513) (lf 135249460641806) (lf 48933972287513) (lf 48933972287513)) (lf 17248936159)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 9664315408) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 7527082325669036064814) (lf 12953575583) (lf 12953575583)) (node (lf 977398781112287384) (lf 1153040261795479572) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 110511187370117) (lf 3506497) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292621) (lf 900803493189976088) (lf 97318390292621) (lf 97318390292621)) (node (lf 963880284776317062) (lf 747682759421771784) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153045214564942032) (lf 134153707094086) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 149534722326536) (lf 3539315) (lf 149534722326536) (lf 149534722326536)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 140748629696550) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542600) (lf 1062968271127281752) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782161559) (lf 14227767363) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 7895990176750040891422) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 8707745983091911983112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443547829))) (node (node (node (lf 13221568645) (lf 3178773) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 6715389541134645952528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744825) (lf 1008901980485697582) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810587) (lf 107763145932836) (lf 1810587) (lf 1810587))) (node (node (lf 1155085) (lf 3457353) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 7084360455804573614104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101532535098123517960) (lf 1044920335231418382) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925283) (lf 129757942218856) (lf 1925283) (lf 1925283))) (node (node (lf 1543675923) (lf 9664225296) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 123156980039726) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 127557308735592) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315742765) (lf 9002983986652628320312) (lf 7315742765) (lf 7315742765))) (node (node (lf 31337759301653) (lf 954870333990141982) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719513) (lf 8265042151815214858270) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415303) (lf 90169349013516) (lf 135804250415303) (lf 135804250415303)) (lf 1112522164304265398))) (node (node (node (lf 4764917767) (lf 3260709) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981061849222) (lf 7822338300747308433424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 7527136373262611120182) (lf 1663171) (lf 1663171)) (node (lf 1810645) (lf 17181229094) (lf 1810645) (lf 1810645))) (node (node (lf 774698310208405636) (lf 3490135) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221927) (lf 7896125281440327368728) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595131529) (lf 1441947) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 8560118002699601379364) (lf 15638241445) (lf 15638241445))) (node (node (lf 83418980840614172431630340) (lf 10603749406) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 109964048269376) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 107761266884616) (lf 14295916691) (lf 14295916691)) (node (lf 7449927759) (lf 8560262135479863541828) (lf 7449927759) (lf 7449927759))) (node (node (lf 119307280507017) (lf 864791194952532022) (lf 119307280507017) (lf 119307280507017)) (node (lf 417835) (lf 918833285130780712) (lf 417835) (lf 417835)) (node (lf 5973401685) (lf 1153040261258608652) (lf 5973401685) (lf 5973401685)) (lf 17248985325))) (node (node (node (lf 40133315338247) (lf 3522869) (lf 40133315338247) (lf 40133315338247)) (node (lf 3154485291) (lf 6346391613663047041048) (lf 3154485291) (lf 3154485291)) (node (lf 125908377182341) (lf 954868679756595264) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348696) (lf 127555697705016) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 96216999387275) (lf 3514795) (lf 96216999387275) (lf 96216999387275)) (node (lf 106114751783057) (lf 116558836432926) (lf 106114751783057) (lf 106114751783057)) (node (lf 15772246155) (lf 2097275) (lf 15772246155) (lf 15772246155)) (node (lf 16040927463) (lf 972885283463430212) (lf 16040927463) (lf 16040927463))) (node (node (lf 30238650343447) (lf 12215148598) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 14362001486) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319301) (lf 7969741112153366380552) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 8707908146763358076998) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 684626310882066448) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 123151745400872) (lf 4362575917) (lf 4362575917)) (node (lf 6510288921) (lf 1044931880103510030) (lf 6510288921) (lf 6510288921)) (lf 140753998954686))))))
set_option maxRecDepth 524288 in
private def p32767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df63be87a49e273c4c78a876b1e213f660fd8fd90c9909863878260a0c7107483146a3821e0a0c05982be8d431a8c31c86a091270f8c4518892910b24b444250bb8cea1a6a85cc0b301c142de0ff80e0a16b15743c450b38166043278ccf191e2142c6111828300453e5e20e84469e931bf4248c45509213d067a487cf0f9a3d027a4cf490fa63e5a490c1e30795217e22a806109251e5636a82310f2a217c48889209e7b0c4c1fc47c58f8a1f0c79e50af809205ca856c2210e161b12855c865104942a60a485b90ac9429e046885b90b6429649b8826a14715e432648af915e24d441250a1802600640864d6b9ad61f046b6509f85021da246ac92d11a93c6678b87c11e31427622d84dd007e121a84dc6c50f06193284cc4db0e3d425e37f8720a12b001442c89351019424e333867e9257104421a481b903624aa848c45308d5423e49a88aea11b38ec73582671c99422e10d822ca1131bfc38f5087866e0fe2842ccf919da1f1c677508390622172840c2a107f11dfe3bf864ca0ff0c9c3668033045d41f63d087eca0f7050c0b95079833219e410c40e98cf610b440040e581ca00240744fbf884a3efa834d0690d0541de32e846f0a5141d633b87bb0ffd41ce3fe837505ed41c60fb841702fe081a837c1f7083203ec104506d8f3a1e5c362506b8d0a41a621b906791fa23fc44f421583f60852832c4210ce620243ff8707080e196c3f7872d08a141863399060a0c70a0417d82f4a0c3202482fc421100141762d99049a00e2142823c6610fdd11463f687ef0efa05ee37086c482eb05d4005817a889f087c01e86e906860902056c45107ca113a055c0ad000e02aa81ac0650155394e02484829027209c408c00510262042710c7330a01378605a851301c5129603984a4909724b442544a588ba172c38684a4893f10ac40141138dba120203fc6df0e4501ee029805500ae0144027807b1bda389c7328e5305ba088482d8e9d00fe1c3c75087c91cf20dcc12c407fa0b63a74110905304c239e41c187c91d4101f6366822c80f7045c029805500a2013c22e807b199e37847108e2305ba1c4408984a5202a19e4212821480f70154028804f00f6399c6f78e5505ba1c4482d901520a63a9c1c18e7b0f923aba03dc07d00f601fc08b805500a2013c823849f0e2240d4829904920be416c82e8df2a0931c44829903505ba412482ecdf10fa637a2829c22120b940d622e9034a08f11747268711208d4126110871105ba37cc265904920a5417e80a871108ba044c0d584a4a0bb0dcc12f5049a092097a2c7c4270ff915fe2bf858f0c99416e110870504b9416636d8720a0af0c6c1fc50558cba14b2829c45d09961c0c251505186260e1a827c04902ed41361478308a097050c0da5049833e2a7a24fc04f093e412472b449f88ba127a824c04f2072396422e904b094a1c34824504b809e40e472c85cb20931f1c72e5047a07240bc2528e6b0992172c73487c71ce5411622d821f0096008a821c55b0c9940de2629036a0830a0415b4841926e210281fc6eb00961212455c8f3115540f649b885aa0771df43df449f8b82132424f5039899640de381902ea06b170426484a290c7011c1a481769033206443140bd83fe02f2819c2db05aa0fe2472c91111c940c622e849ea05f117425050258e220bc280fc45d2049208642b868510422402426d01f109940b629b902b903a214a814c6e50eb1409e130870b0e1e200a812c7110941408e387825ea04314fc34d48c99192407e49d88f4a03b05940b58022a03719742cc501988ba129280bc45d0e22129280ac2210e220982809c6590a7e14a2808c55b0b3d20c64928830a01f1b2c3678774a01b24ec46448439222210a486c925121921fe410887ea01724dc45350098e22097a46bc8f5119b24ec46b481d903a2332437c93910dd237e47f88dea00f206c46d500591be23fc4435003915623cc43050018cc214ba471c8a7126e238a7ffc1fb03fe043276dc71d04523b6a7fec5110c993fee14082f09ff31c0438f4ff79fee1f343e78e7c9fef39fc3e88eb28e5339fc75987cb1d891c9e39386a90e513fd67428eb90fa63b0a7f9c16f08f6168248bc81d122d3fc61e08fa89fdf0fcc17c4fed844608941fc4feb85020af27f4c40d0eae1fc27f3c71d0ee53f963e187c11d653f8e1338e489fc3018c053800902193f7e035810c9073103c7e1481f913e046c40f88389fbb1e9c3ad88029fb7042410b4fd9829208527ebc89910fb24e443e4fd588be11843264fd38bbe15542bb4fd18f5e177c3358fcf8aaa16ca7e6c0dd04660afa7e5c3131f8d3f260778fb09f8f0a0420483f894b70ddc4014a2d94b603ec51648239046235c2d94fc588120c2c15e4fc386220da27e0c16d03e93efe0fd819704293ef636d871e9f771b9c2434fb990b2219649a8864920703ec3b08df482230444008811291432084450487b904221ea407c80f12061a9a43bc91910ed21d649d88749f6f050c0114fb583f6085a7d9c55b0b353ec60fb8413086e08247d7c8971f5b24ec426485591fe21527d5c6290a753ea620184469f4f102415c4fa58cce1a1221dc6bb0d6607ec10a8199032e1efa21cc43b079a10e27d1c1f70cd2104c1034fa18ec21dca344c4fb0a4d1a1e34486250d0d3e7e1ce840f08713e7639c83f70c99) (ReplayFast.packedGroup 6 0x86c1154231843608c2117c21b045d20e61c98838841707dc105420783ee081a102c1f70409093e10e824e848f0874123449388aa124a125c21d0495092610e824891e310a47ed448f88aa123a24ac4550929228e25a918c8283228c0a048899146222242bc8a310ad20ee451883a919f23fc47e489591fe233a40bc895102d20b644a882c916f23cc45b48bf923222fa436c91910d920de48c8836917b24b445e483d927220f240ac9391029230e49c88c2911b24ec446488192762202476c911124d203649a880c8ef7247c3bd46a792161a9a475c9090d4d23a648386a68c6f23c431b48e791d618da447c8ed0c6d22364738636907b23a431b43e3911e0f8a40ac88d07c5050641e8140800b2054002480d901a001240bc8170009456e384849c80b7016c8ad50eb8c0a43aa876c1e921d94476030911c926f12c449b435588ba0d52116c6d1045942a623090a89e9301847a450cd8ce6433283cc1fb20f1388622f8e20a0df19bc837507f84e241fa729c45b1ca5044e22d8112829b07f40a6428d84460a3212ec22104b9096e110825a8a03117c2804241843e090211ec21f047908fe10f823e84b3088412c448388b6120a244c45b0911128e22e84a2863b089418e456588c2159211dc21f0475084e0fd8212843307ec10c421183f60842242c45b0909120622d8480870701c41c1516b8e1a45aa829c07120a5444e1119112a27f01b489f5075884e41d280ac075202940fe22d903e9fd319847f451958a3e12128c9c3f307de0e1a8c8c2ed093d44262ad85cca06b049c81a48ef831e008a160c14322110aee15d83e90581224631b83e3112223ba87ec4b521f9463e0939110a31b00d487e518b80d24626384902e871b134422e85bf0719149637185249f97108c7e55187828e06d2448c8ff112121ae44a886aa30b13f4296436b86d60fe2235c031019211aa87bc03f09ba43da8c1c7070e5a1b12811c009021d0e0e11083832045460640888b0a2ff08841ba870f04b5097e110825f04ba0dac819512d844244b2873c70d21cd45f62b9917b91ee234e49c88d2a1fb114c36590fca2df11548b751798efe19340a48564a19301d480b45918b224322236c45308d9093610e824ca2271cc4889517786e60f2288ac21d22b60b2488a51758e0e44a28b9c11901190986038822107060982804c221201145c601381cb011d45be2d3849291b718dc46d892d11d540261b99008a25b1c3c896516d914e023a8b3c13f038206322e4c1e322cd17162e485c4899f01cc267457d8afa19328b5c45d00e6172c25149258cba166a250c45d00d21282487c925121d45a600c811483cb07948b3c03b015145962c4861e91171b744455117894e1c9a445c58b222d212649d888b07c520a642489111051426636e9098a2c70b641fc51618d661c82898c7012261457e2738726a29b169c8a6515d8ed21aec3df515b8dee14cc24851598d761da28a6c45504d21bf48a6915786ba44728aac1e5007602928a9c45d0e06134c2505151844240222d0c1d9015116762ce863b0b41453e36d9096890f116c243514da20e124a8a5c72122931aac3b451478c8e190c2e65131a2621efa871c70509be438a8a2c0350ada04fc236818d114a211649a88448a4b116c0228524a2871e141fc50f5827e0632267c70308ba133c87a51418abe193289fc2dd20b544f635b86b9004544ee161810ea20f441c45b45258a4a12122e2c5c50c9944e633b8800a2270b5c15080b7051924de02b911287030dec1c083f8920b24dc48286a6924724d449151378e061314871513589b61c9a899c0b30246043a898c6ad0e4144be36c872081271cb43ac409188560fe2000c0910002024a896c37504bd44ae229802b08d944a63968768a097076c825511788b6445a893c7010e41449636c911ea14b0a241fc48a7a14a229a891c02b2209445e0249116a2431b6c88fc7050e41447610e86fd0499414e3829052a237088412f5119885a19ec3ff511789b6121a88ac8b7220e092a889c4550df61694249511183d202aa887c42d221b19ec10a42ad800e005c3738589090d0a7e156829f07f1442e80588b0a2130d140bb510791e621a22dec5bd0b721932882c4530da615ac23651038fce0fe22eac7650d89174e2e986410ba9407e03a901ea203182487fc55b0ba143f62b6846ca1f71b9c2c4909c9f77116c7dd50f9811e20ae479882aa1ef077c03280a8871b1c3403484a287170e2c1f6838ca0ff086c83f50f58b82128a879c00b000e06ba878c0070361127622e849ca1df244442450ed89ce02aa1aac06f09410d461aa83e706a143ae32b86710d35402603a9008a1d3066433c85d0a1cf16fc24e50e589ae438e36e871ea1c318e486fc4270ffd06de0db8e09039639f20dbc1c9039e38320d9c1b7002606ca86ec3a721a9436e86d90dd1c8a09bc73f50dd84e609d471e50db9ace35741388d56a1b3087c021823aa1af104c3349068a1ab0ee41da8abea1a7434c7068e7d037e38aa869d0d31c12071c70150d3839a070471250d1828605c2867c69d09c61a7a866c3e5100a2002438c91910e121ce4518872a19709fc16850c98b021932863c0b301bd085e1f583e50cea085a862c6730d35430e2118384a183050c0d850bf8be229da85ec0c916f508b610d802f052a08b278ac0b301c5)) (q (ReplayFast.packedGroup 6 0x2024203865b0fda4b5c9638407101649d2997c4070fdd4cb620183c108954cae0368258a653067c1c45311875e4c42993c807208d4c9643f87daa6471084403844aa643201c3f6531f8cee417a199c40104520ebc199531d8dca08fa98dc0fb10f70b4443d853aa6031074980531990161fba98bc85505a14c560388258a6271b9411e485590aa21e2946c65725194c461148299261f0f7c197530d8f4e1f62985c87505a14c2632885f10cfd4c1e11e86e90dca1fc2982c5f90fad4c0e203880725354c0617f8ff0a5ff17c42bb52fd84fe0a6a97dc4f70a194be62aa85df0b6521fe43f8932a5ef05f42d950c384a2430a97ac9290fb14bce4678930a5e3019405352cf8cb610343398805084e1fbc3ff88010e9a4b3a977c5430cb21a6a974c0d725d14bb614082fd08560bd2975c3a708654ba60688022a5cf207429d52e58c8614b2971c6e3090d4b863d78838a5bf196c96b52dd8cb61fb296dc71d0fb14b6640287eca5af19cc402869ca5ab221442852d38e16096a968c8050fdd4b3e3838450a59b201435052cb8abe0532964c8a112654b1e3069061084219cc3ff870720754b1638e8774a533101417d9298a587156c2e752c18be24afe3c987d6a57b09141b352bb8ce2183434e52b989ee14ea8bcd1790a594ade0b6834ea56b01b401152b3919e19fa958c0db05794abe815853aa55b19d47df43e3862209141f1887705994aae203929aa52310a494852a98bca1a1a953c70d09394a963378187091a40b410552a38ab6165a950c80908994a7e317850ca53b1084225529b85fe4a6620e844ca52f15ec326529583060da2949c31110914a36338928ca52304147fa528f8c26195c34e528d8c0a1a72945c10505e94a26382825a90f721ec46852878e1a1282942c6e904794a0e40d87daa5031404326527f80923fda7d4c41b07763ea293ec047047549ee2a28726a4f31b7c11e527780e640c293ac41b077e112a939c11b140f20dc42948af80aa12c437e808f115e124a500c1d9218127f65038a0101f627f2938c6df24df00f411f493989a624e27dbc06b1f6d49b637e824aa4d7109c88648638b1a218a8b4c06b22d206e2000c08f00f60002934c6730ffd499e0379188a4cb1bfc03f52638056073c882d16d220943f60139171114e43f28d2c5712349161e0368586a4c30c7c11751598d6a456292fc027096e479a92ec043047d496e44b8436a4b31bac025823ea47b1bac91e5005a00a16ca92bc85b045d48c60239230a4ab1e0418e52538dbe425a928c6eb00964782927c04509054936375804b0911492e14e92498e6a0a32923c02b011d491635d86ab0f4945ce012805122e5490e2e084c3127549060238349240148fe1a18240a47b012c243523b8a1e146c91cc5bb0b6a193291bc2dd226548d62c58e52a4671b7426b8908a28b01248a24909808a2422908c6dd242148c636f922f86820902915c329245548b636b9090a4331c0c90c52218df2009408c9220a4571b5411752298dbe1c82913c4fb0e7148961898388a4471be4125522185920234855824aa43f04c4186521d89c21c9290dc4e10e4d48662658354a42f04ac087521580e2478a12fd21304be1aa4120823f066a0a7481983f906e20962909c2a7067e08ea908c4c50909483e388825ca41b0a741fc520b804a0464904c05100b622bc0455207807a029a193c035064e08ba902c05d06ba0932901c6970a9d48063748240a3ff0c4c2118388a3fb1aa411f51fb88123faa8fcc0db0a5547de0b68fb2a3eb064c0a651f3832242c28f8c06503ba02a28f7c03d00ce478a8f6c6df047d47ae320869aa3d322b440c822ea3cf15b423651e58dae422c801846ca3c71c1436f91e1a23609741208fcb047d477e3758240a3bb00fc26c80a6a3030aa411f402d827e02c40169180a3b701940ee80a2a30311548c0916ea3b340f41cc822ea3af01a426980a6a2a701a48a951d58a06152a8e9c03f09be029a8e8c2e5021d473e1729132a39b1bd4136824aa353209c412903d10ca08bc845824b049a1004191827f082a205489dc88306d114c602a826d22e114ae295863d0a613f6e4328fdb223a00648d44fdb8dfa0184432913b0495161e1768fda8afb161c2be516f80be45ba8e5c683107a23da8e4c3130695471e387825ca38b0a2436251c38b2a12228e0c6ff225146fe36c9096a37b0b0c1478306a377109c1fc51b99f960f228dbc445061946d632d87e886db0db40da51b3868a165a8d8c709203146be2ff85e5141546b621691ab8cf63ed28d4c3570369469e0b3814ca34b1b4c23651a38306124a8d0c03f0dba12128cfc6430d3d467603380a8a3371b74844519980ce029a885d10b0925465e2cc91958c8e14a28c6c67b042545e6321869aa2af019c7f9514d8cea084a8a2c5951f7544560349030927301a449c510789fa02f256bc5e50bfe2b5a86ec6f3092141ce38484a2a0cb441c88e50278db21c7a7fbc6e309093fd633a8fb49fe70b7c7edc70b04b924ee38884a292731c0c251493583824512496cfd522f1175638385d48f2b086c3ca4927884e41ca235c45308d5247e37b9114923301848a649118442409a485cff71fe9242622d9194920f01848ab48ff885e43723e2c7c10f8901f610d807c91fb419483048f38cba3fca101c1f7040508260fb82088457) (ReplayFast.packedGroup 6 0x423c49b90171a7532fe0168d091946045c6638cbb023232dc69f8cb1856214840724ca983fa191432481fb00e20e0c1b990090b9a06e2651c27319b5327e0168c9f1946332468e4ca3994633946564c9f805a1b9468a82ab008e08f464d83eb07ea0d3c3ef8d4904ea34ba64ec02d0c9618fc65f8cb1193a1b9468a82ab0086012c2949025195234146568c9f04d6328a654ccbf193a32c40168cf5195234ac13a8d3e99eb1b9488f4c9d996200b464e8cf5194633948928cac99eb00b46588c9d19ea449468e4cf5805a32c464e9125199132766808c9d193e098c6514cb1805a19141f88cb11a2e343c67a4d19a37e200a68bc3eb0c7e1b941559373236e1fb2269c1ff09a532c632283f11962343e36c91bf1a07449c4014cb199620ac468180071a2a32fc0168d171a1132c668180071a2a32fc0168cb1195239041398d3e9963346468180071a2a32fc016864b07ee0fc431f86d9237e1c9c39084db0e0a14a409182f9060a11146588d0f04ca347a68ccd03000e345465f802d03fe039c68b90831a11345e03681369a0732fc01681fd03fe345c6928d150556010c8228d03204a04dc9d78d191935349668b8cbf005a07fc0fd8d250e4e1c8426d86b3227a340c3ac82fd0562045409b4d25805a342468dcff3273d345e01686d90dca33d2684cd1b1a1232b2681c64b0c7e03642944cf59a4a326a65fccbf1a2e340c37282ab243633bc136827519ba3384896937319f21f0467a4d039a06345a65fcd17000e34546814cbb997e09cc65d4cd78e160b7c8944cd199ae09cc6684d17805a326a689cce104ea33ba682cd051a2d340e90d8d249a03340c13782691a01340e68982651a05349666d827319dd347669682731a05332613a8cc89a37346c68e82651a15346e13682731a01345e696826d1a25342664f82671939341e69d84ad1a6d341613a82691a393396138827519393326656826f1a15331e0ff81fb05ba042a269c2b101bd0ad637282b5047d00b6663802d224a3372016c02d19c2098c2694cc7805a3384677827109a7336c65a8cde805b00b40f484d3198e44b48929084998f134c0168cc70e4e027c89e912e89a700b404c806709a6331e66f8cc3196a336a269c6d9237e3fe41f88645100500b666f8cb5005a07f40fd8ccf00ca06c40d7837706e6336c2698cc2996b00f468a44d38e4e191432484d309ce1732016c02d19be00ec01f8ce9026602ac27184cd0c8a19240be85cf0c7e16646728cb519d933160fe81ff274d330e66e826719dd00b60168ce8997b1c1c3b4402d805a04cc66f4cb5998245c4671402da71205f4322863f0c9202ac05184a709c61394266804f00c6019c2e791b30b32331466186e51a2a08fc15a802d1a6e332469d91711a8100b610e86f5197a32d46938d25005a331a661c6490c7e1664322817d0b9e330c6828d0722e234241338d409a0f34ec1338d069a0b34141338d36998733241338cc29a2b0aac98e4cc58c9218fc2cc864502fa173c68d8d171a2a33148b8c5a70ada070457348a7914e45c29e1c12b1ffd48fe374923e90b7216c83f539b8dce4e6a9e0cfb9211512462568490a77f010406f53bd83fa07fc110807500454eee36b8037214f429c84553b985ca04429d7c2dd275d4ede132808ca76b01c41b98258a767185c306849ca763001c08a53af83fe07ec9d6c06d0229346669f826d1a31483e7d784349a8b01d4907487190e22272686cd0d04e635129d5c3f10c8a2002282c505111932966528cac923312c448c53a9838a169c45753a78d5e1ac401153898dc600fc26c9388a6ff4dfc67153a58d7a1abc2a08758a747139439353a18e0a409a9cfc64507e244b4401539b89aa4e6a8b0c7011005420e36c9025a2c21d62067d083019d34c600786c4994f129c8c48ca5097612e42598d30994b329c2558ca49a6732a425c8d329a6b0fdc1f881ff03f6045481283549a6334d49c08d30a72f1b8c9cb539d89aa14749cdc58909014e6602490d0a72f1474049539580ae124a9c9c72d215946ce0fe863f0c9205cc8d98170a7231b8c9c4538f8d661d629c6c233056d4e2e37184d527131474242538580ae09bc9c2538784d24e160e7808ea27b07f40ff913ca43b1b6490e537da6fa08b29c1c6e926e54e062649188a6ff33942558ceea6fb21844158000a6f71a5c2a353798cd24d1a87ac5a306ae014c0de90f4a6ef104c21a53758302081283ec65f081641f2928c71100ea49429b9c34304794dc6207836526df10d49b6c88511354dae399864c8353068c0d48022a6d3156c3038598a6cf0a1c17a52fb8ca64bea9b2c7990f3e1b123c6c7a90f1a1f5a9b1c083023d4d862128679035608529afc6b50d521e929aec4f309d61c0c80c535b884a065c10853598cf2066410953578a6e4d5640e88dca6a719e40cc8214a6a310940d38210a69f03bc104934d909a1a1a9a5c83b12014d2632386430ba14d1e1049345909a1a0a9a1cf571b5a12b47b653418e5e1402855d0ab04994bf61ff92fc85ef19dc3ff42f385ee0fbc17953298f764ca2623c3ab073e311a95fc3ab257d4cfe21387bea67b10ac400533b87fe10ca99cc7a7093d4cde32d8673100a1a7a99ac6710c1a1a6a98cc65b26314cce338869ca6631c3c12d52d7880e1084963c80708993b6e11483af0e3a3b6c2228ede9013))) (q (q (ReplayFast.packedGroup 6 0x46ac075811aa8cb0afc3ef8350a8c703b47d84de5822e2f9c1858e609b7703bc6dd4de39bc64a246f2546187de0afaa2fd24d1ced51763ad87a7270d516e31d85cea8b3078410a545788264ebaa2ac28707f105860ce84990ba5057644e843080070584001815ca8a718ec323852ea8a30ed421c544f97ce3982a26c22513c54b9631c92e4a897337c7e55449850a0fe2477c19511dd511e03180a6a86f50dc59f5445891a3a62a21c7611701510621680eb235550fe20483f9069608cc858543d891a14daa1dc1111bcd50e67d78206a86f2c0ca178b86a5e307d497881eea86b1064104543383fa0c547e354038212500aa18c0ef190550be0768419269d504668b819728220972a16cb3f048a2c6285cc233217150ae2379368a8533ed405993d0a84f01c412e54258cf63efaa11cfb5016e4f42a10cb03275e2e02a0fcfaf040550761db839f15912f9e1da839f17cd506e20983b7241e3492a0ccfaf0411505e1da83b71549505620884131741504e27e93d0a82301b48c64911922201b48d551498d524522a07c18303a550361fc82850ed1502e1cf8bb0a8130fcc1f483f72389501e5758187152550161f983e90699500e0838022a80308547ec81b498e32b24638818117614ffe18b8788a7e30d341a78de9808e08fa4fcc52f09aa14b24f1c3150045270e21587650ece4ffc17282df1f6a270c1fa8ce119ba32e467c838706be4fc24e1cfcb27fa27e44f189cf13860e6c0778de8a7ff10ac3b2876719be39847e593fd13c60e6c4e753fd88123f1c7f683170d894ad632e846f256a165a98bd06f08324c5a9bec7b926f94fee17893eb05e94fe627d84fd05194fde14382f8a7eb10ac3dc87b523894fce7538e4104ce39528e2cfed238a0fe29f8cc6f01de2ec29f7c04323d94fb607591ab17914f8e20893e2a7d701b488d53e99bce2fbc61a8c6726564f9e1228e4ca7cb03bc6f74de39bc637cc13982671a9a4f1c6f253e3881e30aa9f0c01d021d4f7e18b83f8a7bb1ab435487bea7b74a941a953d982222f246fc53d787f23fb414286c4a72310249c84bc9979230fc0778ba0979303b40788bc8a7ab483c83853d38506043a9e8c2151f6a01ac087520d88120cd490653cf803206d27dccfb9045d4f362a68eb0a797018c8c653c99ab639349e3c06704b14f1641b886d023e09ec05f8227057d4f0e1ef82cca77b02dc14653af81de19bc10453a7a23232f4074539f84660aea9cec46f0c2a16729c8c2b927130cd41fc53878cf610b440153858ece1b129bec7b50d894dd63ad8772a6e70ed45f05357850a489a9a7c66d04114ca60758fb4a6471d94913531d914210da98cc42507f14c3e42b8d18a303010c8c052ff830e19b410352b58c8e149a1d9c3b308714a961f982bea4db0ce415f524385760afc140830aa46f0c3c1a7505d882e4a9269ad02520b934362558d0c8adf00cc2b74cc9999234d2916c667269d488602a9386a3d312c49c24d33805e4df2653cca71a65479e32892fea1fb12d487e51e580b248828e8c41f1a39346e3328d1a997f1b5465f449180ae12428e6c4272651470e3369374800300940004531897614c28d9c12b23a12b5e01b91e48fbb00d48f3436d828e0db20fcc5fb15ad05060fc81408ef71f743bd51a580da48da658c1311961468601b922ca30701849365171880e4c8a891c4b7224544f601a91a494030194500512f80e6490a873c45d21cd3d0620f8ff49e7f3d043e087c90f8e3cfa478c1fb11e133963738ce4a25b11749de5125880e4c6287cc4df234124ee03a893aa1bf108482f91830ffd417633d80e922323efc38387bea04b107c9a950178ca61a12801d30f052d351e33a86130d39350681f8525056d34fe205816d0f420d3a69dc67321bd34de33485e5030e16cc7d18627268934be1db84389a5b41741034d2b873610e2503c209140e0472692c66d0302081a68fc5e70d0d3476180844c9a37176c7e74d1989ee195431b4d17832e10941c24d0f85e20bd405992b48a471d5c82345158a2a148c3264d0d80561b2c3798d0d011e209c412900b211e11b42ef93949a1b1bcc01586cb0bf217b4885846c9a1719bc81682049a0b19ac2aa8d01a6ae16c22b7c56f0656057a67ac0552399339602491c299a300dc36b846c999301bc9e14cc78c8a0fc43ef8800996732cc08c8cb8997f0cac1174cbb8dc64e7265bc28f00f932be035811498db16b46364cad8dae32b2524c6d7006e32ba4f8c1fd03fe27c44f98022945b28b45244cad806e32b248fc061123d32be8d2832b23d1271e01b86d7211527160fe81ff138a271c0114cada122400c8454cab89ae4e42654c327039243e443043278dae0c9a651ca1502ae27ea0c6c859108a063264fc6cb212132763dd85d6926f13049c844d38e121da2016c02d19bd0ad602182b4805b33c401686d9224e19141f88d18805b33c464e802d193e134c37282ab26e624dc6518cad19561f346574ca399de09b466e493799e2134c64f8d15000e346a269c02d193600b46848ca3126e001c0368cbb1952045c08c84d3196d32a664e8c9f005a34246548cd11946350449b80751a7612c40368cbb1a1600a40e2920919ae343249bcc9d193e00b46848ca919a2328c68580291a82071402986450c9244b46a385d1197e24dc412808b094e12c449d8d3a926f) (ReplayFast.packedGroup 6 0x49741a553f186961ba41a7483b9076047a98cc31326314fb613f8d2ca7d33eb48e153e5869a0fe4113827d05314c5e1a686e527e13a0e9fc83f89afb092408b8e831af9458603581aea16f19e410c4e83822e09242108403060e111a6c0c66b201a233429d86330b6535f65b48bc914f60edca344d71862651ea69fc67903560862696c761262d33ce3d785550bbe061c2d948139026023a66ed3bd07f1248e6be8d7104e23602486d4931aba393c1368e7e90bb19ec7ea47498dfe4582352c0f1023510f63b58e82867b1ebc2aa82a58cda34b2124c43d022e0cf415282490e760c2c69f8fcb29320f22124c2a5067a10f4204828f063e248c161828129460f241ab8fcb0c7e33c43f883450f3e0d0c66082bf19b61b44019823110b22174432890d216e140c3a486a50e5633cc16f909719ba330c12450b7822e42dc01c8b1928ee29ea4f7c54d27c9248ea4382a5854a528c19e843d19be46e2152c9ef0ea610f466f94a3067a1024147831f022e4fa473883c90626109c1fc949f054a38ec1a98dc10daa00bc1188859124651bc9f68b18a8df0d5c6a2917f06e6447c7328e731c4639ac37985ad0eee1ec29f6ce3b1c9a423413291271ab60e3c01d91daa7d327bc3ef8e7493df528c19e8391081252ac4f787f11ce2197c21c889b10962c645c28a7b0bf2020c7348d5b03ae188c26e85711cc527bea55833d072210241a182b905760fbc05f8439113a20dc9f6811a938730d4a5393e8867b10f44f794a327ce3384204828f063e52aca3785030a463fa43ab879f1d0210ac7e3833b067a38f470486d1006608c442e890d0e921cac74187f70fe6270aa37d4a3087a4f9ca3754ab887a2da2a51c43d29332f245b4548b882e281a4f7c9ef290f10f4a45541da83a52ac5f7544b84ce393aa0bc25505f127be4f7944b022e27bca0b9487294610f4a4c941d1cc152665f78ad32932319aa51c281294652be031806705dd521e4f7944b087a2f24a43549d8a9a399aa43c43d18ce2fbc1d18e60a82f10ac4f753c98336430a4f7c43d279227bc7308bc9282d50ee1f9833b05714f1688c80e90cf61c1c9e253c9887a39849e493e7a82e2fbc1dc8ad2a79310f473093c9084a045c5e48c35177603b4a1d53c9a7922f24a0e53c997de30d463393c927cd10f621e843f900e4a6221ecb1922e20eec21f843d088a52148b8843f087a527221fc807087e521aa4fc409066a527a21fd171087e39d2a56c41f089552ae1d183b9159152a6204879f0ea61faaa53c0f119055296077811ca94710248f994a29b4712ac6d154a3a71a028aa50c31307094f2e03293caa93f0a8c1fc54778106326aa1fc21500d63ed2737ce4d1bce0b2473751f38072028a681d0971a0527bea1f8409088e30d44f7811717de398466f93c906260fe48f983890e1e097403693511bce03b45dd51f39cc24f24189807104ba1c14735827104ea38ec6ad823323e651da9e4c24304b64f2438282751cd550fe2048447186a102422389ef022e2fbc9f38e6119be3934633826906260e146ad806528ee0644a1f549d888a33f42228e5f241a526e725826704ca52367638d6f0e4e139475851aba3564464a46867b00d60852a46c0e90e0e5232689cd131935526604183a11ab91c0639090970e021ff2a4bc5650c995256a4a826f04d238e2a4acd5904c6355aa49d49304d609a46b354939cb209d46ac54918e3639faa47c33907f1523689486a2a917045c185547788120194a3b80a2a91309c471c5477846651daa43c409089950fe20483f9287e05a48585485a5a64cc43fe548385ea0bbc3858f2180ce446a78fcf211e3a1dac78f548180760d4297ec42b25f951fe1878352a8fb05f48c64fcf88523f1a2f0c5e11f9d51ee0d58388a8f30b2c1ef8364a8ef00ec1a55471862a050c1a5546d8f76200a9ecc11727b1519e44b8438a86f0ffc59654158c961ce2952c409254a0d2a9fec54f1bdd4bf63b3876527f949ce9d780ef24e54bde38d87da9bc721c497e4d3f805a2c625e4cde3077a2f2408b8d3f061a519c58c42e7884607ec0cb8d1707f20b9c8c64d3f9f9633841da8b189793378c1de8313239a109c69f9421282a2c0c5e48b3f170a50dc5c3866d1f62177c2aa885310a20f4443b90070596090c1c383850f4e4bdaa33c3b51cc1508621383bd28230c4c0cb8d1707121c3ca0853c59faa11426f1cde328da102c1c88439112e227444d8fad122e206c9e28b5d165a2c6420794210e3a0e4433d92c50ee61cec3a3875b16f6127c33087a70fe21e2c3ea53c5872210e444e889711023eb45ae840f28422c6438e842b0502245c41b840b0722045c0fd867b1f8e0c3c19a94670a9a4b143b98e410e761d6c9e2849f04ca1e9c1b3546da8da2f9ca388e60a8eb10ac3b382f128e71c3c9c35471822e0c32a36d46d1bc551be08b946aa8db10ac5ae840f073e10e46708897113a3f1c7d68837022e519ca35c54d1cf5519e14084091fd20ceca3394209bc7378c08b830916ba2cfca358b18a8d30c2473053298f424e726f2c30f1a7d2446216867b1221378e08b8de506160e4420493e30872225c44e8875106e21b45ae8b3f1632091438e827904ee089ca34932917924f9c9958de2a65319ec2169329023551ae38e93e7251239aaa34c0bf02320adc13e82caa8cf10b43ab82bf017e)) (q (ReplayFast.packedGroup 6 0x3b7aa90c421080e045ca90844c828f051ca915525822e0c3473a55238f0a0c722eac4170ba95486a69830684af095c1c5549382fe524aa8fc7271d8d547633c90feaa374a1498987eaaa3308a471d432f8f160cbaa87c42f2a1d0cc61fe8330aa2f055c19855158f4e1f5aa09c643282552ce30394b2aa2709fc2008814aa23213c43e83308a471034291550f95a60edc562550d8622103c646936d06cd542e20683f8aa130eac21c4e71872639c2a7ec65d0a5e53f429655079fd21d5c3f987b726ae41b2a82c0ed1971540e00d8015021554063d785df0fad4f1621681fb1fda4f143f754ff8032004c08754fd88de153aa7dc39706d14f163a693c4a5271054949540f8bda503aa7cc7bb220153de3c38563063953d615a87eaa93353d4a4c8c50a9eb0eac1cc8c66a9e70c44197537186224dc2a78c54f1d614dc61c99370a9df1b04010831ca9db006407054eb82ae2e12a74c73b0ee1539ea698e74a9cb06040e9481f903e10e2569c3ab07622b4aa18d4311775538e07791c2a9a703a417291aca9471cec3c587f0a90f1cec997546d9fda521a3c8c3ab26751e3e213946c8d4f1e3c3c886a6a93f1e4c19842d38f160b4a95fc5df257d52661cf8c4a9a7f109469f5493882e22047d683650406090c07582eea8fb0eac21a544b85ca0c22924c2eb24914dbe2f681d2a60b03a488c843b19794bfe18c83f880870a047f582b900864b5636f8240a58f0b548c9525d807a0902169c227065d0b3e16983d9059d47cea60864720ed477e1d78b4ea1670ebc1dc8ac49e8f446407487a705ca51f41b44e71a6de20e2646c40f08692f2620b92fe939f063c18e48f184e63d1a3dec04b23bd17560c3866d06d24b5410344db89b6312c1d38c6689b70e541cd8c50856b0af415c804324010926a258e7e807300e42ea84230626102c12481170f7a0eec1868cdf07f20a1c4e786611cea2f2473887f10ea20ad426d88f11ce5136e3e187c11cd239ac39387210e92486c26d86430a510ad606f82b500820d4a5e4c4230626102c66f83f9050e3fb43cc879f0fbe0d0c7368e3b165a0a546e094db01be4fd48e29385000e094c17993872165273e08b85d50f7a09241dd830d294523c63fa8fd527e91ef64e78117049232344e78117049200e420585d50626108c4788fa908962f2433093170f421f7c3de81fd0c9614bc92c90af06951ef61898661262e1e84205842311e23fb485283f920660b5c1c394a129ba002c003925d0f7a06c47da86430a5a14bc239854e9793102c01c85d50846045c124831311e22f224e7d171293123c647880df03fe273a478c04300820d2a2eac0390baa10a420581fb23e64b1c33d91ad11e208545e486611faa524ca0e8b690872227444d891710364c143f8873b0ea21d2ca4f8e711cce1dd428887cd280253262de8e68a93f10a40fd8fed05ae0b941fc93df270e0c5436287b703694c1601c8429081607ec7f6878b0f421e643cf9385270e29ec5c287a72609524e96394989793092408b949f17914b1e2ea840b0072201ca4951f380721754214840b03f63fb4124811701ca536c33091f3258e19ec8d688f1042a431c0058043008206d4a6994e30fe20d4c3a8874b062e1b149c294c8a9c710a420581fb1fda1e643cf8337270a4714a64c7b7270d4b1ea4c91f3822e092407280390baa10a420581fb1fda201ca434bc98a9a37122ead4e30baa092408b83c929a517568b885d5100e092420587ed0cc22f222eacb5d16064b1c01c9171066e107420584450f3e538ca7287990baa0fe416c94c910a620dc5c091f32949539622282490816411c5e452c78072107420592c6a9c75264a2ac3c122e1273ea2a89cea9c30ffc14c53858eca4e12a6fc00702e54c5e20593170fe1537683d94b8a4bb102c0079365198f0d3c023834c939f4efc92e49cd8022001c07145d58e7619140168cc70ffe27344e785d4a2c7107431c863f22c6417aa6dc01d001e037aa6cc40b0f42197c3f85493a35a10a4a49844c9793045c072949f1791535e23d816f2035524e17280e8a45352549149492a9ab52e401e834a991b0c349f38e6095b32b6430085f919192b6657485f515b1534ea0e94d1861a3982a64c417267a19dca6454cf8d6a1c82a66c91710a5532e36f86db06a153264e192ff192d522e33780ef2915531e0c1817f179d531635d86b30f7d530e303855b298311bc80d4933911224caa5fc70f0f7d52f6111822105e152ee33b8802a9730d2c9f8823ea96f156c30394b58cba52ce2378596a963069c0d08022a9570c0c6bec07105dd270e20b93ae86070bd4177870b223500e620582491afa045c4e183bb0606337c1de8313084e0fe401c8dc1293e1984a5587f10e964ef41468de70012004408c80a31ab552ae1248d7d022e270c1dd8303007237041a18e3b1cea1f7c7368295165900e61248d7d022e270c1dd8303077a00e48f98d5a938735f4a5589c3079152ae2058249022e201c21083070899356632e90429aaf359c6ac82671aad529e003810ea94703946e0949fa17a2cb2924c0b7249147ce53d808316312f266e084451ba100e68f980390022037a4e1c249022e2f2418189c2993317e464c4de39bc651daa43c661208e1d2c9e252958f5e4a52a3dc5630c9951de1ff8436a8df214442581d2a8d34d8430e525da7e2) (q (ReplayFast.packedGroup 6 0x39ec3db81db2201558621695610bca17fc511935313f55586216867b042a05f48d680eb0c4e189431486871d4a23d480688cd0a761d6c40187a70b8616cc511555f86d20f3c21953bfaa4a14ac344864709fa41b42cf8fe9277d489e3a59226aabb54fc954555b8ea21e743f8555987fa51f2957c0fb255d555e4039074aaab1994aa9c5e50d0534b607d8d2caaa301b482d4f319e6212e42598efc99e719b4679532982da4ca2686c0571a1933269338cc8a3d300a48f4420b882e082a991c2892645351e32b8d46997f00cc65f51d1880a4742a5ec0291c8146a601991a887c710541f14fdb80d63f6a687d4bd1a1d400e2009002a6231004988493588a624d269bc7af1a6d551e2e0954681cf004400380e6aa9f17c457f482982c620a2776cd8904ca3bb2aa6c6531621552e3738488a7b303b49ec5549882634923cdc07121811e2618b879b0f1150d60769434aa8f01cc2514edf8022001c06f4d919dbe1a12145c28b0e71363e6c784ab1b213cc678084ad1e1536c679884ad1e6d178e2f18bf50bb62fda2f1c5ef0bc630026d2d49b0905366e7af8d9b1b4a36c2aa2c6470c7a166aaa1c40b0fe15506343953fa0ce10e2a9ec317216954ee74685071b8954ce10f9532a173102415c90b905793e5e2018f96aa7302dc1fc553787e60c4c9fd51a780160c540b394b88abf157c8d355358ca6287294bc317252d4c6625c8f54a3eb07ec98c4f5fa3ea3d7c2568f72aa67088c15c4da5895636928fac4b309723d3263cc6530ca231e2414c56323e9062e414818aaa6317ec4c7552f8bf62cd2a96c5fb161d54ae81f84811ca61b9c1a855298ca619445bb549b8096526a5e5c5e50be22f2aa1dc4092875549e20593650fe154963308526aa4305cca5c48218cd220841024c738bf631ca9f4d3e911e9543e06c8022a9df0c4c2138384a34f0c548d354d38dca49ba8fac31523e9531e2f28b66a79f179458053458cd24d14102517fa2fe4f3c1e452978f3642d2124c2491c790d2692c85990692165a2c2c585252d45ae9c3842d22d608529ebc40927ad50667b58f83096636aa9e7c42710054e263718480a3774f3c1da839f17153bde0b4804c9de337bc7788dc495cf17fc5734ef18232358a772c069240d3b7e42682069db319a49a282069daf032457d4ed5882650626bfd37d10052b9e2f285f115cd35de19f93889ae70c4c8dd49239aee35fc6b9826704e6248a6bfcd7704ea09ac4914d739ae609b476a4d779aee35fc131826f124535fe77882651b2535de76f8ed904d235da6bacee51aea099c1398d7e9aeb35d41368ed69dcb3b946d882651ded529e2ff85fb153d526e204804500924f6a6c1c3f307d20d4a6bdcd831dd63bbc13a8d7a9b07526c6c6826b1b05526e13682691df132162f285f11909519e7d69466a91b066430785cea90f01ac03694a093c73fb44f183f8a8df01a409d4a5d8be217ec52e4a8f8bfe17c4547546d8cd2104ca18c685109a08221b3c40f06cd2b3e2ff8acea80f483c10453d988324de29e7cb8d07462eb295ec41525794d1e2f28a3a959f17c456753138cd2104c9a3529d8bfe1f62942c6650b5d49e600893cea4531b0435b87be841719b40c3820a996310b46584d1d884234728efce3d24f239fa68ec4051a39436692c931321b214aa016c63f290e00b276ec2291db946ae32f906d0fd9458e2f6818128de3492859d17f25a61fea638d0b318e132a60158ca8a2c301ac0d85127828e0fe285ec3fd1f61042e0859160a167531ca03509b86ee0f120a3c37d028d2b4e569950f18a139c62078e7082f705ec73a4ed19b82356c08c8de69a630024a53437b83ba08521b7c009000e04320cdc03d014505ee08b837b03362c6418594d300720f0c215817b05020e4467e836f0ffa3b4c3ad876705be0b943b28e5f1bf250c421c889d122e426c72582a707f234c476887c10ee5426e133877286df0dd41b78e5f07f20a9ca4d437b82f60dec14e82fb080a42cc84d8421007233f41fc8785063a002c12086a90d561efc65e9138a16705ec1bd829d03360bec202842119fa0fe41b7909ba2324f62085c0190026042a26dcfd521350dee0bd837b05f64f621bdc2fb080a108408b91aa83372c640bd90bd054e0aa414e929d022e0c2c215821f007233f41fc8e8909b642cc18c837b0ffe1ff4321876705be0b94914838b017a00f40cd80230d5e09021bdc7b906f648a472f803d04d6090436f8ec6a17b2c647448e4b04de09c4a464dfb84c63902698c21f0f0248fc3748d3082f705eca924dbfa50a4c4c3f44cb183f651b2226c677267905ee210840702f61132380c421080e1c0436d86d90fd505ee596811716320c1c6fd8039080e546c21091630452336c7f68cb10ffa1ffc16c87670eca18e41fc932f0fda53bc3c0817a9963101c01c8b192a36458c1148cb11b7e42f48238751224e1c747224cb1880e00e4a8d811701ca411c6588e40a2c700e45a74dfb8842101c2268b190072045c1838dfb135e108420391630b1e1ffc87082d90ece1d94322932f0fda3fb41fc86e10f0241b43d25163880e0dbc8b1932f0fda1cec370802d27e937ee5968117060e00e4210952710020b945a78039080e2c64a8d952104522c0c5c091df01de37eaa93c039080e2c64a8d84210c724cbc3f686e10e022d3c8ef82290e3a) (ReplayFast.packedGroup 6 0x3844ca8371135e1534a9d89f4994b201c29149f78a060a3c010845f08b619843ab85232a4a14bc40287f70a9e3f5425384e119c633bc38e8cdf195a0aa466d49f5a6d21a1a4f9c4a70d6e1abc22e801708b619847ea871f194e341c652495b8d6e1abc22e845b0e3e4dfa4acc5e51f0d252622f845b29b6198429440218d6e1abc01089490e3e256c4f992df135e1c9433b87f713ea179475e4949804225642a086bd0d6e1da484282e5235a4b7c4d795a313e619dc3fb8ebd1bf217944a489f701de2702ad1c6b70d5e1c844ad5085ab7600844ac84e512b627cc3fb8e7493e719847ea495b99fa1fcc842402192b2008496f854d0a8e56ec0998e6880434b7c35b89590a8e1abcadc92df0a9a26bc22e8021002e1184aed812912b646b433b85cd0b9e1eec0d749598d6e1abc75295a30e3e3a9c75887c70fe63aba331d2df135e1c9433186670cd219944ac89f2abb715340508546abb304148d644ed8a9a13b2aebd5491f5e4ddaaeac54d1f0d268632889a0aba712cc6cc55d1894e188c39255cfa0ce10d2ae6c40d0fdd327633b845d08c2067c64e46c19f7e1b0242ec1fb10b9572e3ad853aab93099472052298cee48a27e9c653132936c6426956c92b717fc2f2895a9b271e4c7e94d8f9b1e36c46c940ad900e02b2ae3c80720f94c3e33781f70aaa4c3caa446c18d6e1b043df95c5885a4d4aae1c40b069d363e6c784b309723cbaae0c4ad1acd56fe18883990f5e17520bdc80702f556f622f845b0eae036c80055bb8d6e1abcadcc45d08b656e2a46c679291956e639084eeab6f116c23095b58cbe16627aecf5d0a0e3772ad2c45d1d4656942558ec6ab6735bc1328e5eab635254abc55a1821e46b2831c10d20c53ffe32d95a099673ffc6598c9aab5f225448d49458a7e150c4a255ad8cee173a392c7252b5e12bcad6845b2b4a3a42ad7d5ad08ba116c74555ad8e4a12a425a845d2b4a3a727afc42926a51c9622e8e9b094e1adc357872508b63acc2558e8e9e9f3d7c25884bb096e3d3aad5c6770c99367625484af1b39369e25a8da69b2319a420b8d90a217442c64f55a988523ed24ddc0ef1375569625386b70d5e1c7a6d1c4b91b450dc61b88ce92b4a3ac2ad3c2ff1f51256622e8461137a27dc2ff89589ed31d847f34959a91a25627adcf5b0d2e3da2ad2c6930d1a3f52ad1c45b08ba13a435b86af0e4156863398fd486e31a5c67e868b0d223f521b5c37106d54e3e354938eab3f055c58a45c980ce17228d1c865211e468c12650a780ae00a48534e278f424ada018c6cf006116962d28e270b523a822d2c5a70b4a38ba84ac13f212956763e48f7aab37195c34d519b89be466aaccc71d0e362fe2acbd22f124956461618cf49dcb13340998ee4806300c4ac8559580ae009c0e4808ea45f011c9175593826602aa62ec86b049d313636584b92255311e6238c5d07323132832d06510bd45b68b6912aab23141c84852478972491aac7c5c124ed481e0339206ab1b1a4491c423d8dbe0aac11e5195a32a167aac5cd5704e609b471c4437882210dcac4c3d105a1561e209866920d54fb607d93ec9aff108c6bf558581de51b2ac1c39f1919560633a841f042955fe01586cf08d950362048fc728191686032803b0b4155f681e922a870b0fd41f88384a76f00a49db53ef85524fbaabdc5a310bf1bf442f55799c7a393c1328d5caaef00dc1185575a5221da2ab9c6470c7a165aab8c65d0b2d537e00994deaadf101c3f5556d8bfe1a1aab0c17f082e3b627d9c6570c0a3eca950c407254154d638e83a30fb54ade18983bd256d52ee214867b235a08540c79402a6d31dc486fc91711f5237e46f8a1921be4a8e21c83b5141d437e50f90df085a19ec9b4865114421894314867d112e227c80688cf0d0e4aa42ff8a230a9e27ec2ad90792ac2523286fc8df14321944510893d128228342098a1f21be4a8c3cb87a10f3a28541fe83ab086a225c44f8fad119e41bc9548a13144610ac9c294baa547283446f8a19082654d47f48a1111be28649b486511442193c33e854f08de51dc44f88cf0d0e4aa4951556b886a55a68338686a1bf287c46f8a19141a104c9b48651144254d4327867d0a9e11bcab4840d142251dc44f88cf0d0e17642f28a230ab6165c3ce90deaad3237c50c8a0d08261944510893d128254d4327955b21be3fa43f88a110e964df4a3b8a17113e0e7c467955d0d0e4a8e51185d92545437e46f8a19141a104c3288a21127a2504a9a87970f4228541fe83ab086a225c44f8fad119e41bc9548a1314464e1433b87b7267a1b143ef932291bf1944510893d128254d431386250c9e18a4203955b100e1084997852320fa1fb4658874b142228543c58797141a437c33b8a1f14461794ab487fd0f4e4df450b81870732237aab4c93d12821d6c9c28a1304fe03ec20c887aa6d34da450c88072a6a148c3288a2120fa28545088a0f21b34364ab2c2291c81237e3eb85b311be24c29b4d535085e4da4291830d1e355586075848b0a6d4da650f9561141a4da43438ea511ea3eb42098a1f0ca22884ab28a231a4a27ec30a8a1b0e3612347538e992acf1c0c24e55658ca228843038a1b2ac71c6c9dfc7271d4d4da63288a21127a2504a9a864f0bb217ec2f285ff1436288c4fd846f2652156c9b486770b2e28543ef83ab277e))))) (q (q (q (ReplayFast.packedGroup 6 0xe9404749258d9a476441345fd80aa1b34137802910ce21a481e882b045e0ec40474517a05e1acc280418b80a606f409f818b1395057643b815c893740fc27e850f247a1ef42fe8d6b0bfa341c81f850f124a3a64007923d0b1240fc27d84fd0a1e145c32186470f7a1bac10f90e72b1e4ffc2af86c5208a126c0378213026e3bc44ff8a271476060471449258bfa1c9c91e8589124a563c0f08a3d9d3a3a7c3e78e78924b1ef491e85fd0b12496420492b70c12341c81f84fd0a1e145c321855f208a3a640378213026e3bc45138a3b146a061c71445fd8bfa44dc81f850f1d3117f6678903f09fa143c91e87bd0dd62494917816d02ce411474c8643247a40fc287959b0a2e192c928806f121a04dc77889ff147228f42fe8ea4924b33c4321923d207e143cacd864b0c8e1ef449283431f823a64928890d1d4a529c5fc8601154933c6007903f09fa191c91e87bd00961bac10f872719e202a4011855f1052077493b8d791cf133c667880691af33a6c3e98e9c9a0f40fc27e850f247a1ef46838d6ba1ee157c82280691d31341e91e8589207e143c32587271d32439c9288d071ad6359a683ce5504da3a9a678c0691cf2113cacb4cb38252511a654c04723c5229e453925e994f078426a939b22ca146c28785bc993b162c82740a5827202924f9c03f090509668e3838904b1272e0148053011d27064508393191926fe17e80a6936f019c0f249b380aa4eda4d7c26700aa00a467a93b700fa0b0c08b904c934f04b488849a1aa262262388c7112a8d260e1d495d692fb0fcc1f4834a92ef003c069950e92df38946ae81bd1c11250e4a18a9d07562a624a1c3b1076e2f6a392d59f16111b0600786e52725117600590f086e33e146ed85071ea9005e1d38438801f005c48088a1001d005e22e83710d0e26ba007c6c1001e005c21c83b51365003e22e8371135e005c007868712022284392945112851c9600b841306e226bc22e8687120222849168439076a272a007c97d08ba0dc44d780170d2625bc00793132b7a3f4a007c6c1001e03ac976872512ed25f61b889af08ba55a24a7c39f2a81118647a890111022284aaf445d86e226bc4a786c1002e117423085d912fa17942f889c1137e327433b89b70b9e0e7c32f95b71faa076c670497d92fa0dc44d785e5134d25f61b889af0cd217644a7801708ba118433b85cf02fa3e8c7d688f512fa260c34289f3265226824c1c3712a6226ba4bec371135e005c230845d0cee173c0be8fa310a222142e687a7129e327400b897d1072260a4fbc3bd23fd27ce1b88fd3135d27c61fe92ea93170eacae746c18d82253a00bc0171315263e082935a918b2354462494f931e27c42ff894e93e3005c4c5894f076e55024f3c3b713b354fcab649d385020bf417a49d187fa0ea421a49bd88524a2a4dac6790041266e33987fa931f26bc1b8c37125bd25862a293368d7b09bc65446b7884e200222dc0eb1cdd005e403845b1a3a005a357d4592959101633d89ba803b233caa94017803a46b4007801d03f64e1c202801727c1101622d8405001e1adc00b82810d7a0e0488d401d88b6003c00b801d20c61aba4adc4192459252620d89b48d7b107417d8ffa8d5f116c35e8807194a153435749419cba3b341648df68e4b258407d899a8cc705fc6c8445b8e4a250422d895b129e198c47a8fad0e4a25040078807137603a433b89611336538c4d3485d877645c2331c6bd135e1a1434385d90cc51c9642e895b0d7a003c4a4898f0e4a188433b89bb900e417a4a4c945274a197c4a4485d92b6251435e800f2ba2263c9d28407100e21743f749b5877648924b4d5b31c95117e1b683f888b71af44d7811712b6117c22d94db129e3f4cab6900111f61cec48b92c512d1265613a82711af1256e8b88807077e256a360c00f270e19ec360495b801e10844009229128f10843fe4945900e3ac246dc5ff0d05217631c905e8d5f007400b810f001e11747b88f8d0d5e3802404cdaf04ca3bd235ec00f20c11abe29989bd13b203b44a3452f9dda3902293c8db0bc103860528ef081bf36844e98da880430414ad4400f8a4e003c010865b1ffe0fac3f740218a4e003c07080210bb21d6c4d7896f08b614bc33080df1d2e56944c74693882651da293c00f0a4e038401085d90eb61fdc35786930cc226bc4b7852f8a5e27d2357c5d910ba3f5467886af100a26bc343890111421af44e8874713cd1af64ca86bd0e8e26d235ec41328ee25ba357c0df12b6263a007c02101c21af435788090eb2217400789af0e761764656400f80421adc22e8017001e116c00e8fff266e337c90e91b30a7e4dfc65c89f1137625124e9c4ab1b712526403932e90131af435786610eb1149e29388070d7a1adc95587688a4f038435e86af08be116ca6d89490ce644947ff88090eb2404c29349498eb600842ec89af13ea201c070873b080e411ca6d845b0a5e274c2a68f5c8a5f1d1c4ca4527802e003ca6d8949014a27cc659894481bf003c22f845b003a149c297854101bd038607089f71ccd038607086bd0d6e329a4fbc0e10d7a1adc4fb8ca785fa1da24fbc0e113ee337c35e86b70ed210ac4d780210bb21034653873b195b1d6c4fa4ca785021adc3578017001e0af415c812523c20bba4fbc3710041038601085d90eb6003c22d801d13ee) (ReplayFast.packedGroup 6 0x3bc736922d039e281a4b5c67712ab101c2108972927b0034312956d11ea3eb48388b0b2aae2c5c49e8b1292973eb44a5400d8ca62c444aa8b1712d618940068fe90f422c2458980ef194a42f4586400d92d618943278a65160a18246ed8b0908022c4c00680ef27da3ec4583867708562c342038973900e4ba44dd49558ca62c444aa896b8ca22c524aac00d0c9e2554203955b255223d47d693e117922c1c58588070fda1fbc3cb874b1f0a163a4aac9551fd21e845848b0d12bb0eacaae495592a2227c46792a892a32c143498b0c9297225c4e8493d81de4fa49544935a21a4b3c8d646c388221894314853b10f623441e8931c8663573c3414225a2ca23d2111c805222104562068757256101762a28617217500b6006893c80370e4c1888330802b3f8c72e400d801a088c11286c3005a00540fd842907f20fec206840b00ba261c4cb897912fe199c1c9840f087241ac8d6867b221a225c31480eb02fa403429d8e710eb64ce200ac94b0d86257433489550036005449a8fb0803702fc3618669005a088c10f8951132210343299017057e51b447d89010e7603ac48b88a10ee225943ad8d2b13ba25fa00ac94b07fe25ac1fd801b0d721ac4110821f0a46475c08a80151fd925564a5895d082649cc4cb494b801a261a016c00d130e1b0c016801b001a25cc4ae81172a06088c112866901da518c65c8de71bf20fec1fc811506111b0e00d89aa805b045c76a400d801a101c20e8fed0d721ac4110821f002b336c4b28721198500362108807080e3fb408b914d2a06003400a802d138a54144d846bf872210e21cbc3ff28c505e63398800803f1c6c4a9401b803e101c00d401f9ffa19cc40286bf25be1ae4006801f0d86006c206805d0f7e4a34306817912960e5c1e28e0880373ff433988050d7e4b7c4aa865b0d721ac436187ed0f4a006c302933e9ffb19cc40286bf25be4cdc08b89550cb61ae411186c308161fbc00d83f1209e182c2db8ffd0a95006e00a801b022e0434111822507f224d465c49dd8442088c9eb4955a66e045c4ee86b90d864b7c34b8955223210342e1805d0f7d45360fd914c88831d5c15f4115822a11042158427130e25cc4ae89ab12fe24f4334839f280703b4736490383c20f2208ac42d022a0bf43fc897312ba240c4cb53f583ba07a42e8411585fa005400d842d02294b262228e5ea2f30c147304e3b8e3a254a71cc54322f1372e33a82149b83102415f49df9c76372c71c8dc093b717b43d787d692ab07ec4aa433d830e0cf234cc6710c0a1a624cec7d7259210e24aac42d1fd9252e4a589551339254e21a92c90fb10e5e1cb89db13be0ea44a953e18cd250d29e0c6b90d62088410f872121194ede66f83f8a3af1d5c2069532a29b107c2038fec93bb19d400a801b229a0854214810e8d7f1afc35c87ff13ba1fea8bcc65922f1355eac58d571cb2099472250ed81de046a4eec42b0ed125560ab897892a325ac0648990872f25441cb839312a925464a8839d13b93b5600a801b2b41017602e89649cdb3b5421c4e3b9cda38e614a8e3a926b2574077899680bb38e408b835700ba4f0408b8935077e0c32726d5c91ca924d608b800d002a028c49a83cb0836110c4a5808319363fb249ac3bb276d017673082211c9a087c71d8221211a003400a82651ab6476c87680a70146475c8e98e231cd2129c0f18e651cc601742d38e070dae24d271cc117001a005410f8221292a029c71c8117001a005410f8221292a029c13182711cb2139472a4e399c7209ac72284e51c814f5e21182f8a783045c110800d002a087c1249579014e139473d53b7a782045c006801501464eda9e0c221043e01e404194952af20ef44a553b7861a356a8fbc31129f5163e776858e9bb71e848fb42f585ea376c17753a5a5522c5a6cbcd9d1b2d4e6620f8675287e56047a081fb080e449440592a10896444c22f4fc3830e0e643d784171f850cf62ef833ca41f483c103539386260ef41a753858cea41829bfc289244d4df63299586a6d306042f38ed8a6cb10a40828210a6b73ebc83752fda6960472975c5e70d054ba685887fea59f03f400752af8cca4212945c56303461742914c7b70f661b1290ec75b128d45ee2ed85550d0245ec2bb46c185021b028f1c28113a60bf4360c2ef1fd61b0415b51d98b364e642cb51c5817246b28d9c6770ff546ae20587eca2cb3eb483751118ce6196c3ff90b110014426957906e856700a4132805527820932151c2a305660fe2878c09f0132008a059c0b30082003a858c7070fde1cb422850ad8c264b7a4e5c1bd139542163288682a0db155433285b0a0c719c488450618cb2150c34f4f158e160b7c1b5825a824b049478a504f9ae61efa826c6e70fe13ede39780b50a01003e0078fb69aff003c6bf5045801e52ea80ec00f27ad404e00795269fff003ca2649e3801e278a7eac00f23553f4e00795069f1b003ca5848ef801e23ba7c2c00f27093dc600794029ebb003c97e4ef5801e4712778c00f28113bb6007937c9d3f003c9fa4d0f801e343a6edc00f272506a600781a89af3003c80e4d6b801e4d92683c00f25d133c600792ce97f3003c8584a3b801e42b2492c00f20d923f600788fc88a3003c22846c5801e1b12011c00f0045022602981c3011117f637a805504de00a42fe824d124a)) (q (ReplayFast.packedGroup 6 0x41fc02981bd027e0d5c0c6404f9ce64ac4762804f0de6459c750404f82b639cc9588ec51c2233e42988e5d0b7635b402780271c92012c375921324a2097c8c0823f1d4201b40388dcf053a12cc6fb8e2f1e2a04640de9208809f056c4e48e730a6239740ad85bb1ada01d47f98ecd25623b14139804f1b9e14947784075a5623b141398e1102b601d40388ea11c5e12cc4e58eaf104e135481e82ad23a516ee01f84dd03d24672027ce730a6239740ad8e11009e3b3c87d8d6d0b76345445a45bba5623b147088937108e3abc81e85ba809f39cc2988e5d02b64ac47628e11197e2164422804f108224de25384b31d4240248a8893b21ea38ba027ce11197e2184415821b0a623974739804f1ada22d64e580011da638bc0dd844522ed14c69588ec51c2208742988e4904ce22d40278d6d00aa24dc0048007008a373c6538ecf197e216443088651056092c4d991730586045c0878df6994f24dc0228dcf043a14c472492b11d8a099c45a804f1ada056c7088cf91a2a272c7578ca71c5d3456413903d045a4bfc7654937843a14c472492b11d8a099c45a804f1ada056c49b8ecf0dce162424389c989aa3aba49bd2b11d8a099c708815b197e218441589b3022e3abc26a92031da5013e708803302b639cc01f84dd21f6463c0f490f70152269c4e48ecf1bee38bc0278dcf197e02c484a48b58a6239240ad8e730b0621064208d6c8b07129c9588ec504ce090c0ad8e7300aa12cc7508eaf0b06002400380452702373c2dd885910ca092c1619217128116ee0ad8e11197e08b47678cbb1d95160e0ad8e7319f224dc76585bb051e0a546e789090a3e04c4354924f139a37842c19239094516ee49b8ecb25623b141338e110066056c67c807d10b2219412582c30b761dac76645bb8e121da424e86ab0b764532420c4a70ff307a4366d5931d5d14c6739804b0dd608fc67c8241241a345476592b11d8a3b4c3b587f91d99056e9588ec51d7643bc74388b525623b1473988411d4243bc74391671d76056c6b68e11004e33dc67d86cd04e645b472e80550a6246a4413882502fa40f443281ed045e093418f8357078a1114769516da5623b140ad8d6d04e6210475090ef1d0e384475d81cb097640240f691e3153d459e37a86ef1cba3b3403a8ff2a1df4ac44908ec490833aec9588ec522da4ac47628e111d76056c6b68e73108222d6724804b247e4c72420c39100ae1bcc24581cb0976009c67b8cfb0d9a09cc0478827104a3b4c81e908f088a08bc9ca916f063e16948d48e5d06e60f0a0adcebb1ce64ac47628e11267239249ab933f1d421f4c7438ed3274a111445888b511722104877886b02b638bc0ee9177079239741ab82672239056e019813f00be07042d3916706ae0f0c18f815aa74b4ac476286f3007e45bc71792cf23e14dc680f8e5ca67f39cc01f84c7267d4d5e01f8e7325623b1425384af1d424cfe75780690266029a99cd2b126723b12106c10f041a54e299ccebb22da113c98ec7cd1d9d4bfe3ef8ed2a5d33aec3e691d7a3ae3b4a967c4d91d5d484680f8ea0a4134824766520b9d5e1b7491984d72112373c9058ecca1cb1c14505d0e51d5d126e00380791d7637dc9f78dcf0232126c03b85d30b4a1c1450590e5026d126e9f78d1509161c0c262921121ca48f424d9054a5633abc26b8726a52b486c75d51d3997e3b3a031c063024e474a945d0fb24e71f3c76752639d5e39c476651e389823aba89bd1371d41475e3ef8ece9de31dac76549218fa63aea274c715088a475c6fb91571d9a3a5475d84a71d4213a402d8133116246dc805903d051e228c7788e11063e24828ebc12705ba0c2a8c5cad7138e39742ef8859211e217a8b6c7d31d0d45ae035806f0b49459607595ca8db31b6c36c87e8a29b121424391118a36143c851510d805645b230dc64d24721a2c30d5105805612dc88250bd896e498a85dc00b000e06d2836c03d23390c6e21183e706320c6c68391e2a0c7108c14082ef04a210348318d0703fa4bfa831c40d08460a0466f905723c53ff61d583309fc719dc7f14951aa9a194458a842f12a1347e1fe8d1e9fdb176c8364ddb8c12376a19ec4170679260e1fe89829f9f07ec7e74d9d896236727f1c19f29f11a6632b86989fa7181483149b78cf24a2a273c4e7136d389e2058e269f6f1984aad4ef18dae55da76ac3ef1de133260378cc88a3314647db474f8e9e4d5a738c4cd2315378ea1f94009b4b3f4c2914d1f8726543266dc4111bc532e69c48da4940f0fb4a9b49dd87fa39c24e2c3fd26e126c61d2929493570e94a0749978cd650f24bfc67b22d525e620693c492a3254444b889f1f5a233c4bc93a492a3104c4a88fe90f42556458449798ab625fc20986250c9e081c0be89970f3a556c3a884791fd225e4205859f24fa1bb639386ec932f193c4cb8b0720de2c4a4cbc6770ab625944c387671f0a425c3b287f3124a44049ff89790796250ca488b0e930f19dc24f937f245125fe4b286250c9e41f42918b0912fe1fbcaad874b12a2227c1d58e6d119e4e944c389918cee48a43ff4987962603ec2158b0692ff0f942918965082618944a88897113e3eb4467820912fe1e743cb93a5162603ec5838f85227125fe32793a512f254b434349798ab652ca49ed549109a347a006c00d127a18945868b130826) (q (ReplayFast.packedGroup 6 0x155c0a08d1885673974766894124450ab60148e5d00aa009474a80890d7a3844134802b2442023475d81171d5e009474a86d709c208b4117922b063e3b3c7de858d26bd08b643088ab23aa4682044c0291cba09a40128e950056129c25684b71d423aec7578703099e38bc7de8ecf245621844158ed301121a5c03ac1170a9d018e25695948053009474a80291c22013c6b6822d1c9239cc89f8df700a2018c74391170d79018e757822d1c92018c0278d6d0052384482980752436448471788a91d763b3c09f88430add08b6739822d009e35b489f93ef1bee04646e7422d9d5e018c0278d6d004a3a540148e11006a39cc89f8df700a208b4413900b00e908b688b808a80c7013c6b680291c2207240de8e8720a638ba027d3a31d5d00a675780290e0a009474a822d1ada013c27084cb1d763a842d2805720a6509c7438063217a4164767404fa52a08b46b680251d2a00a42d1893b1d4212b438290271d96088467c85a520a601c4a138e871952013c03181cf1c9237dc69982ac845b00a42d184e709ca24e475d85a10b4900a601492311c923abc1168d6d09ca1722116c0251d2a00dc8298e2f00a601d445488ad11ca20b490d91211d763b3c25b81c50ad6022c30181170cfa39cc76991b71fd2153203ac0251d2a486c8908ebb22463b3a014c0290e4d013e743806324221c140128e95005612b473982df00fe3b343918e4900b61b6c458957d1d9d00a60148ea109963aba014c0291ada3a1c382848b009e554482d942704b637dc717935103863abc27081f30ba62ae454880fb15c5013e1598df7009e3aba031ccf904de3924739804723da4b5416d83391f8d013e0148d6d00ae129c74380251d2a138475d804f091e22c445c900b105a448c8f48ecf24823922027c5331d9a0b7c73940298052013c2d0402980ce416c3828f21084647fc1c48029009f139475740298076088403387051e420c64011905b19f247bc72484e71d76009474a919901fe0c6c908848b0952174c5fb8c5304523062012c0251ada01d4762802921c63972014c04f00ea3b144458ebb004a35b426f80291d42090c03086fd0b4238bc2d28e7300c6466c6fb8eaf1d9a2504ac9853303c6125474388b906ba317203ac0251ada4b3c03a4029804a4cfc6b6402589863b141168e2f004a3a840399036804b013c2618ec5005239249188e8719f201241168e2f242a3974134814311163aec0e7821f09620ca46fb806b0166003c6e780b9004a000445788250b46219488e83570372083c2c8851b24790ca60148e4909863b1467c804f009208b471792151cba222c75d84b124623a1c134891f1d9a1bfc505422d809e130c762888b1d7600a472492311d0e073c03c8cf902fa07cc1168ea112323974654806d093639ca116c04f09863b1444580291c9248c475d8e87098a45143e88ece8053130c762913709863b14014826521ca3972014c04f09863b144458ebb096200a472e822d1c5e0714159920b1bed0ace89f8e72845b00a472e804f09863b144458ebb20a63a1c1948ecf0a364512014c04f09863b144458ebb0962147c01486dd009233e49d486fd1c5e3abc91984d71956143c6e784871d961644368822d052a34cc42c82b3214e06ec4328357022e04648c18df70586083c085451f809e130c76286dd0092121428dc4d71d5d0ca636a802923d20ca413792568987013c03a851b1d5e01d4253804f09aa147c28e8ebb1b9e3b2c2618e4904e634cc0dd81c50a6238ba28dcce51d9e1f3428d4531809211bc83d451b9d5e135475d44c3809e1bac9178e871242272403a42ad8166373a0adcff31ce501d602791451d9e1f3c02791451d9e01d4724923d0b16128a03ace8702b635b41568e5d00ea12cc9084075855a39741108075009e451476780490986146c2c58e53090e4b8c5fa86a90d56188c32c879320262f7228dc04f228a128c76742ad809e451476782ad0987079c25142ad809e451476782ad09471f3475d42ad855a056c6b6804f009233e42c58e53090e1aa426184b31d423abc91d84a28987013c024858b25c63b2c729815b1ada015437a807519f22a7c75784c30a3e143c28d81451b9e186c1168ea110b2468c0a18e2e855b056c6b68075009e004c1568ea100e638bc29884c31d7514c625d81c5153d130e024858b02e50ab600980550dea00a403a804f228a3b3c36484b3153e3abc1568df700d638bc0e291a31d7621649308c9c855b39cc48f8ecd055a28e408c8dcf0a3e152a156c1170262429c6e7828f052a4e5c765415b809e078c3668e7280eb013c03a8e8702b6392413982671ada172472e415b8dd648ba03ac04f009209d4138826b1ada392472e906d0dd648f40b68240809f4ac47628e7302b6013c74382ad00ea09d4138826b1ada392472e803f21f641b4375923d047e090403382a7137e4adc9e34075809e3a1c9588ec524e60ab403a8ea1009e3a1c0ad92b11d8a384487d85891ada48f4259959510b63922156c9c902b501d60278e8702b64ac476284c300ea392491e858924e50636ac78e2e80eb056c0278e8725623b1403a928b1ad901d603a804f1d0e4ac4762818d1cba160c2fe418d82b6130c80f4075809e3a1c0ad8e7325623b147088cf90de61bd43778ea11cba3b342619251225e24ec8ab82df1c9238bc2d18d6d202a) (ReplayFast.packedGroup 6 0x9474a802b2016327c281937b1da5013e2a581311b9d00de0078d6d00063b1467c8867116239cc01b827504da09cc7438e5d1c92407c75080631d9a056c0278011000e4b4c909924b06d5018e67c805b1bee3abc16e812b00da408c12f40379ce6219c413800f1ada009474a80031d8a1b2c01b8ebb1a1a1f343e98ea11d9e3a1c7699167088a018492388a7037607147088e2f068a40241e28e5d06ae0932030c05500a639748048e2e806f209c0128e95001e35b40158ed3006e06ec047805500a6015c72e8e2f0e223a82027c0031d8a0b0c16f8cf51cb900de41380251d2a003c6b6802b00063b1438b80371d423abc34b86210b8238bc0298075011900de458800f1ada4e542d186210d2e3aba014c6971da5003e73980031d8a003c72e91571d9a1dac76592e9004a3a540018ec5001e39748ab8ecd00521dac76580371c92019c0f28e111492475a014c0031d8a013c72482711ce63a1c030800f1cba000c762804f1c9209c474385c91c2239cc8ab8ecd00523a8437980251d2a228c452908f22de016c7178df703ba40d2027c00f1cba39cc01bc04f240d00a69b8800f80063b140078e49007a00a41358e87089e3b3c01b8ea100d202a40f484a2806f009474a800f1c92000c76280291ce632d476580371b9e00c4452908f007a09ac74391f11c5e1bd48b780618ff23aea027c1331d5d00de0078e4900063b14014826b1d0e113c7678e73134e128a014c00f1c9200a47658cb51ce500a60078e49007a000c76280251d2a39cc7578ee5026632cc7508a39014e37dc014900b0062373c1548ede8053018443388b1230603c486e400f80063b140078ea100523b2c3b592628053000c7628267001e3a8403491d7004a3a540018ec50f9a292475d81e51c21003e0308e73004a3a5401b80031d8a099c03c8cf719f63abc0998a39001e437442f802910ce460c1618307045a32da014c66b006e1b2c805903d193e334403e84f70caa1554235883b0c6d003e01b8267116222e481e886b00fa46f48c140038006013c6b64003804a3a5400184b700fd000e0148e5d004a3a5403f8003001e384403192531c91018e02a86d704ca229a007c00300fe003c74380291cba48c4724914f00c646fc765406384ca009474a86d700aa00ac767856b2246441456b88ad0376071414a88191c5e373c117814300820c7c0b8400380fe003c74380291cba01540128e9500c63b2c7398003011248c435886db1c923b3c132856b2246441456b88a5038a0a544328e2f1b9e02cc15940899d9a018c765872b004a3a5436780291cba1be403f800f1d0e0154015821d08a633dc67d80032462392413280891d9e15ac891910515ae229445681c510ca203c40c824b049a1de411782c72a26220c8fb4089805239740078e87000648c4724826500c63b2c0128e950d9e0154a6783450f4a159c2c9910d03760f2c222932e800700a472e807f004a3a540318ecb0d9e384492f88a5211e015445382651c924fbc6e7802b039622b4416808b023237dc75792191d42217c8b581171152210c00192d500124e1c0864003804a3a5403f81cb0ada0c7c001406380fe003c74380291cba009474a806304ca39247399231047a384418f83430ada072c767913d1152210c001406380fe003c74380291cba01540128e9500c639249188e11114e1b4c7678343047a39ca031c0291cba3b3437c807f001e3a1c02a80251d2a00ac67c86d71ce6229c7088eaf0112373c8f28df72432444c0958ea1275238bc0ed80e3051e422c42c908f00c5038e0358307061a0b0c170844304960fe4434836d116e55ea044c2b10082487c0988521060e049420e93f701c501fe75d921b1d5d003e0148e5d00aa009474a802b19ee33ec13480891c9201fc007886710d2402c41588b72442023c75d81bb0392070c7088e2f0286133c4318ea11d9e217c7a486d30cd6424489584f70caa15a4293407f811239240128e95094e12b4750870300fd003e0148e5d04d201540128e950056003c45288ad211e20b4910808f011a3aec0dd81c3022e042c71784cf1d42018e42f85a31fb5003e0078ea100c638bc03990391d5d018e0448e49005239741348055004a3a541ae9205048e1be41618ecd23823b2c0188dcf27de39ca007c0891c9200a472e826900aa009474a802b19f2241c8c1911d1c5e0b0c1ab800f117220b49108063011e023475d8e110376045c023814310c63b3c369912b0ace05dc19c8347015e042e0448e490052397413480551d5e0acc2709264815f01ac106810a801f00a472e8269223a0d641ab91830586241c71780891c92217c7a485a3001e3b2c8e08941270e45a2007c66b00aa009474a802b043a33dc67d86cf2afe42442aa865509ee003c4738827200e48842d9400f89ee19ac717821f004a3a542298cf719f61554233865511ce401c2d987dd1c2205040238811015e03d40078df6811300a472e826900aa009474a802b19ee33ec36b8089055a209c412900b207a219484791a119a2271c117922b0caa0c841928eaf058a48647509183223a217c7a4827f06b6155433584f711210b1676786db051e009474a91a10a06334484788650052397473986d7043a114c67b8cfb1bee0acc0498ecb00620a443a08dcf0262273481c8ea10dfa460c42f880f058a1554449877a8283)))) (q (q (ReplayFast.packedGroup 6 0x1ae68d6926712fd1ac63a49098897b1ac438d845308aa201425e88bd122a1dcc3ba875b0e76433482346b18982263231bc40b099d164e22984550b25018633880608c370794011847b0b3117f62c287e88b931e847f445bb830e2f2482485b08b4b127481886a9000e12122d0c5cf0e1a0d522c7c7a70b5d142628488c50ae516362c6850325be17640fb84c108a6116422a8457131a163c4a686130c1a267c4d286550cda1c6c25e8805117622346a581131a71163e2c692df098226342ec845308aa20142c785938e3612f22c7c413117623047d688a11a4a269483a8f9f130116364af8503098215ee402933701d24464383854b2aea1cb407487330d7610b488791190cea07ec32d92df26d61fa47ec85c30af615922c4c0fb0a3d0fc61f883eb0445160e3a682ac8adf10ac11144c192c224fc99b853f0982264a26bd5891255130632d84d7266e14fc2298455100a25e44b680e5019237642608dd68ad7060c4ee44d789ae257a2b4c1ab0f765472298c313077a4732221c44311b216c2293c80b080e196c20f95810cea112c34e81e10c164e62290c6110d39147e22a84570cde40b4104402d85fa00b226bc4d725bd147645086928a37196486244e98cb24082273c0a103d9136e3dd85d289af185c4a6860b0bb2269433684cb11c2215caa481791311133e21382228997116422a81810b61131633c92c28987100c79e44a388560f9c1f4838f0fe60be224dc0f10822199c361906b1f4a0f4498588f4892b087410c44918bfe2b32247c48f1ece12b47c0448f897212cc7a9446b91fe250a233c3132b8511460778205089f2134954444388ae116441e437fa74635921bcc39f074a0e6455f43619cfa0d84715436d808253b40b9435b8cb60d643f787e907ca102c373877d24d10d6628e9388852b245c43688370e3a020c9b183b9258a0a5413d43258842101c330832486730fb47f7432988560bf47fd402d805a418a192c02d12e50c860168954863700b44b542e1805a2642163c02d130d0b160168934858300b42c742b3805a43c2156c02d24510aa601690b0844700b41114271805a25da133c02d1afd097e0169044849b00b4809424b805a136a11ec02d1fa908be0168da4845b00b47c64221805a23ba10fc02d1f0908760168f70841b00b477641a9805a06a20f2c02d1af1076e0168d6a839f00b468341c7805a33c20c6c02d124905e601688fc82ef00b4228415b805a1b12011c02d0045050627b8996805b259401693c0824b1ddc3ca41198a864cda086c6570c3d042e09391ac81c7102c3d240b38ec203ec361946c811f41c47d78f9e805b00b435c86b10442087c4b28721011e04cc6ab408f8d721ac4110821f0e424fca045d06f1a5a3eb41e8925a81133b1c1338e5e80ff3e7c0bf941e80fb10246b94063885605e2030c55b0c0a174202dc4292a15013e0e381c31ac900de5f78b8d1b222f8a018c6610fe100a696993310ff500961198ffe802b019c01e86e923c1003e1bf837907f1000e0128e9500063b1400784a7095612e47508eaf1ada00a4739901f1dca0052014c0031d8a009474a800f097235b475784ab1d4200a47248ee51ce500a60148e87001e129c0128e9500063b1475784ab1d4200dc25c8d6d00d212d475d8e73203e04cc72e91551c2241fc42c8865240a0632014c0031d8a009474a800f097235b475784b51d76129c0f495931ce5003e7578e73004a3a540318d6d0056013c67c80611d42015c018808f011a06ec08b8ed3001e01f4743400f80c635b40308ea100ae013c0128e95005600c404781bb00063b14379805b114a423c9ca85a3001e13bc014853f0c3a56543e78e110b1a3b3a03ec445236e0f2c8dc830a80b7000c76280631ada009474a802b193e140c014c0631ada01847508057009e009474a802b0062023408b8003001e13bc014854c8063000c76280611d421bcc0128063001e13bc7398e951ada00ac67b8cfb104e2094805908f189a327c03a93950a06195427b85550cd6223c76989170d2e153409581311bee373c02d80310ee1018600784c91d76009474a80631ada00ac02780031d8a01f44338869201620ac62687d30bf23a1c030808e80fb003c2648ebb00063b1402780631ada1f347678e7300fa37dc095806f00fe02246e780010376073c0e281cb1d0e38bc70883452012397467a82c3021e002486840899ce6018c6b680031d8a469489995911cb901fe73980251d2a000c762882720163b4c3ef8ecb00621dac6e791cf1d9901f600784c91d76000c762804f004a3a540318d6d00561f34767805121fa384403f8c4d193e159c0448827207a1f4c7698e870fbe3b2c01887471b9e01f4020923f1c9102260318d6d009e000c76280251d2a014487e8e1122e6491c6e781bb039e07140208e87058238ba03fc0631ada013c0018ec5004a3a5402890fd1c221f347678e73115a20b440c9173248e373c0e781c500823a1c7178ed3247e40242228e49135e397203ac6f30921018e7398eaf009e003c0018ec5004a3a542718133099a3aec75087d30f9a3a1c7678ed3088a113c1868e49051e13a48c5404f80061c74762403780063b1437a9370801f3abc0078d6d006e000c76280251d2a00ac8058c9f0a063b4c0318ebb0f9a3b3c3ef8ecb0062013c7394063801e35b401b80031d8a) (ReplayFast.packedGroup 6 0x20b6334882c91b303bc5bf48d58e3a0ebc3ed48cb888a42cc96448c59c9e4a2473f488991122e7c0788bc68dbf56c436f890c91832cf45ad8245162d22f65bc80c916551b7e36f8d0280ff104c03f48b59602104c58093af16fd20ee47688b4902719bc41d43218642204a353c3210d4d00161908004902f0c8440b480d8642203245dc32111d522de1908904916b0c84474481186422042457c4750b39229e2098411173d224e38d87d891232ee48378c80911f0714718488b88ca220a444c0ed01de30f2441ce97106b1a5c747483381da046c41988351f5a230c94f943490d32b0c1d38aa290cb032466d449b8ec2126a26bc41111ea240443a88a109ad216ea198fcb036921663338b7e90af199c571484d88de1884aa24841a7be413a41dc39d27a920b63338bc690572b9c40cc61d1cd1203e21681fb080e10144038d352492450c88c47f98e3a0ccc1d793248efb19bc3be47dd881a088a3bec76101f641bc81592b88deb102c39d87df0de91dee30e8ebc8d5f19d420f840710164e64357858c8ef324043a0c8a11a5d1c8e1db83308e2f104483547118e0e32f4a06831329891c1611a834c8dff53a42d846f9822237e237ac353044e5382379c71b1f4115ee4408875081e15ea377c70722b915ee122947880bb196c99b805d0a8615ea36bc47526b91b3632e827108f6465a252c70d094917ae15684488b771034291848127121b9c3f543e384fe0f8a2d8c65f031a1fa2252d019094a01bc8c6458f8e3a08a413b45898cbe1fb43f483e70ea21d2c10682c1216a087a269c407264112f621387b5100511662b093fe888719bc07d8e6c87ab4e1c2ad867b231a110c2e84321897a0c844d642198cf206a410c432189a619444cf865313260c8432784590bf617944c689a528564ca4a5b814f12f61e2c2c4898907aa0eac7f18981191a3f5c00d458989a60c842f289a50a53193c18d44d389a6266228fc55b08de5304275816b02ca1264011827109fa41da269c45906423e9448088a10be217944cf89a50cbe3f8c18d8ddb130226244bd84c587fa560a22cc3210bfe253222bc2ad05c246cc21584d285531fcc154445588de1504ab9852888a74634262806f0172087408742c5885a0b12224c6770ab610b40d4938704325474221c5d70c0e499a1f0c42d0f7635c21e9c67706490c861e989a5097a26b4229845908aa115c33b83e112be07dc3348443131210841909557100e17744c087ff133e55844a6844911ce23542b9932d0f2625ea224cd3d0b7e350a190c64f0641110e1f0895f082612f44d6866908aa115c4cc922d127e1624343851f12ea23d448080eb0856403445085350d261d6c4e9896c87c312f44d6868711ea40348d680eb1332115422b83db8cce14da1e9c4bd08b211542c789ad0cca0f4c4af867b221e3efc0be89810b62110c47083db07c222243d783690746259a1e9c3d3131207dc2c78443030e1b3c4c0444387a6262422484bd135a19942c78443100e45c46a181e119b10f4e25e89ad0cca1b342dd89810892109c209845908aa3b6434183d302fa23d41c888cd250a1e9c2f546cd92be12f44d6866508b2115422b910f235a1b344cc45eba44a1bba224c4bd135a19942c7845908aa11244c485eb02fa16c4470885711423e8c4af8197130212f44d68651133e194c4c983d52b0517ae25e89ad08b21154379928511c222842f584490dae2622379c449131212f44d68651133e163c3d789811c4e25ec1d586f3284a257a379c4bd135a11244c486530ca2267c4c983d52ad24dda224c4bd135a19942c7845908aa1bcc94285b102fa1122379c4bd135a101c2c78653132623844448421100e16bc996927512be25ec7e189808893101c32787a70f5e26042108807128e0efc1c587ef19ae1122377c3ab12f51b5e25e89ad0ca2267c329899307aa19942c785bb08262604713947d12f51b568d686d3820203f401145bb88b211542dd46cf877e45c22c7c58f12991ac61d595408bd7443c4af458f8b1e0604265895e87ab0ff41ff897b0b9225b21e9c45908ae1a0c2f588f507aa0f4c44645958eae3fa42ca91f88bd7116422b833107b60f748e5458f8b1e115422c86650b62401c47c86868bbb197c19045af8cf60c922c9c39122e1163e25e89ac899705f488744c184fe21ea25ec179097a27a425e85931372201426586b113da13044f285dd0b1e03ec4eb842b00c649a43ad87a70b5d163e35884bd13da164c4dc866d100a132c26089e50bba116422a84570a6e417446589e1200e163c69d4593897a132c35889ed098227942ee845508ae443c8d6817d01d634144f444cb897a05e44f484bd02f21ac44f684c113ca116422a84570cd6164c4ab85eb099626e488791ad0d9b05f40758d008b2705e425e90ad13d5132e35884bd02f227b433684c113ca17ac26588dd117e164a2d7c45908aa115c335853526aa16ba358c1790d611b26405869e8d6312f435889e886b30d649cd87e88d6312f436489b925be13044f2842d0d72443c2e191190e361ac2364c4bd25be1764306895709822794338866f08aa115c2c988bb1f5a4034838853513c21d6c3c7458988321622362c4070e9605da35ec4fb02b5163632d880b0d39110e22c8455088512f625e858d132512f625e85d925bd1ac6339845308aa1a5c7a586b11ed9)) (q (ReplayFast.packedGroup 6 0x48b49d786290ca619442ec8853168e2d2c40e855b07b6122c33b822f0b9917be3dd878f0bde174a2b4c205118e181c2ad8a910c4a199c33c81fb235a15a4075840d0cbe193427a81a3291a43a4245822f0a6e234440e88a111f613147d2865316a9068e8d686790ab607ec32680b90ad210b488793d10346476492a8090918f189454888c70ca2293a463c40d0756550421c889d1136227c48b881b119e24947d2864f118e2c52548c679040a18945488b4b0cbe07ec2ad864d09ea181c8d6856901d62d041cf89d9087229ac44b948d201a122c1ed4a918be255044f5c3b5161118965a4862516fa197c2ad82050c0e10341d589d9087229d444e889b21d2245c40d87a7118e2c4a312c3ab0be255022f7c75b091614f2102c2051432081446f86250cd2104c34289011142556450a42058bde156c54889eb0cd219f45af8b630bf603bc91686870832105c47a8b3316a23eb433b878f0f7608142a7876702fa37bc1aa85d693d72a444f58af6952318942098abd0d0e48b45484abd882617ec5b68b45275e3ebcaac462593d61892527c93b1f49189657c85fb149d17be33e89eb0a9e17bcab18b5e8bdf17bc312865116962bfc5be8ab987fa3f222f7c5ef0cd256142098685152324044508a51aab22d222f7c5ef149f1ac457945ef95fe17bc57c4a498ca22d92522c4ab1d4528e60768c2e8ba317442e6819d231128be2d091ac9417191ca92483390662f8a504c54f1d4927b69af8fbc8b43066433c85a121d127ae33e854f2b8a27aa190c5bf064127ae9b089a480b70a0402d446b88d60f2c7444379878a0de474449e9a6c22d424f2c793142927764ee89e193c212acae049e19d3a12e46b049dd9d163a442598d5e93af07f4a3d496192c2035401149d3994628824e6cfad1391272e3348667145d2726523906f14ad271e14282bc81230a0404849c1882655624dfca4f149a291451480fb262526e633392b8935f19a4a1849ad8ba60c869c392672319086e720821b00a252f419049a79006542c385909e934b0de41e28e7a93473d7468749938e66263605c850086f3264c1bc898c933f2374334868511ea3eb49f085f11861266665e8800932f11dc026499386f20edc1d58abc9323161c4bb498d958e0ec4622498b8be229424c4ca2b1b2229324c3c5f114b126063118ebc92ff17c42ff8a0892f70fcc936497786260e3a4b0c961004525d619d950a92e74bf4343496da686368cae98f4a92d70f241a8496797f202f224ac4290929047e343934b023d123e7998d95095a3ce206fc48f01bd259623c957092c32fe48834497892e056a4afc0190ac64a020c9c19d0325255e2f88c7e92ab0ff44c58684929b17fc2f88ae092830c64a8548ff8916174a474c67908523ed410a81a3043923762f88bb6919309141b248c58f260c44a9a89332579064e0c98022916b23e41d7871d2505229e333892111924c22419c3992a291e16434807f25321e1433e88690a461534419478590d24464074870700fe107c0fd8407114e509469a92d720761e14840956e914f21a433e89790cbe17d430e852310d219f4aea4889848a1c744624869900e01fa419ca231112044470046ff837a38622facae719322baa286cae71d490616402852280ff06145b38a2300fe22d4402852316fe2cac58082038cde14320c2c8b504062d9c03f88051962102c6a38185223203a4383875b0cb625e421c85f5113a1d9448b86fe8d77184496645f5916a351c18483cb1df5080e45a807f100a32c4205865b01d24464a738707197a44a435d86ab0f4a1fa2063c5f50f261f6a03fcb79116a20143398b6700fe15bc99e840b081a1d6c06388e9087106161db8868818f227448b89051655030e0778e6c80ff06145b388a7144622d432d80c7081a071c4d18b3d16021fbc5ad80ed0e760e7c03f80c2830b22d432d8979018f0c2446e40c39cda10e43128897113a20cc7d68837122e030c0638203030a23fa470cae70ef5236607288bd1ba122d65c388e11282288c5b388b5165625341ff8955160219a446c8fb092ab2dfc3338955112e226444e889f201a20dc48b88cf0d0e3e9498485fb0c5218ac3168b8316e24ca45a6895f16b6103c4ab495f8cf6065c8c680eb0212041c29d81e50eb64e749bf879d04cd255e49283ff13ba0c4468f817d102a4634075811b023a14dc0628293258a4ea24aac439076a2c5a45aca2316ce23844aa8651127e2e0c3ab8fe929b21e2c47484392a822c5c44b889d11361c747d6891710361f5449288b492ab0a042068b7f2b0a3e945808901114210e4474839f23ea2d6a4a6cb2b05362de2470cb6711c2288a4a3c07b0641231e38e92c529461f52439c8c9257114361ff8fc885370ffc32980c90e8e251c80b862f0a1a231c45088730535251e1ff88f7120221bc450829b85360f64a3b429b81921d1c14d47838ec2432a0a4c783029215924a0cb8716ce279c53c493f8ca62de249dc9011142542249cc7530e9a056a49bcae70c3a3c8a49acc711c4924963d387c726ea4e1a490c66701e2247e3b092b8923324041fe89c0920f0e043c294be920b1d1c3b848ff823a1dd4962807b0e360c8247ec03f03e923be3b9945d0fa923b6309959a91d70e7c49548e987562d32473c4730a552396a4393d291c32cf424d8b7e91bb288c07288bd1ba9) (q (ReplayFast.packedGroup 6 0xac50285ff0cfa006cab680dd11ea2734515402b803600ac06a80e18cbe376a06ac02b2b8a006c0708fe90f3e068c06a88290c1e058408889e881ab5714012867d022203549fe40e18cfa00acae280252a52267c070860f0f29038633e802b2b8a00942a8811101aa37ba015c67d0cee006c015855b0f42536432f8fe90e9a125c303855119d2193428085190012004405c80e0805719f4012801b0b462b3c11585030eae3fa43cf80af022203540d18df10006188c6f784a709c6132426a84e11a9a37b46f58df300ae1bec015910a84570094567867d00361a1c47a8fad01ba2bdc9f08b3281bb07ec2dc879481ab035451c8bb481ab03bc0788b9a804b009406e844d01ba009400d8cfd07c22af47ae85030502102414786c7046a1d5415c8569057e035472584a719fa0c7c2d182e305be278c72f84991d46217c458900b207a46841158e970112466c4b4456988123f321f0c0250f190d7e1a78cc720f5009606e801b0c6619f400d80dd07c215346748597035a53640128a210c1e1bc45488e8c835b19dc3a687531eba0ab424f40258b2e17641f080251396237c00d840901ba1a1448088a1050219f42a68ce91ae619dc16185a329b23aa42b484a7035a127c75585c30b7e1cac7148e9900be1bdc24988b3121e1d8c299843928da46ea0d6c40908560a0467493df1ae6087c3f98235035a000a012c01b01ba23a4119840908560a040fd93df221e46b4ae283e1004a0d7c2e19387043e0b943a982b886bf125c45d41ad85023e9c16f84391caa0d7c50b41a5835a06944b040dd94ba148c33e8a5d0e8217641f088df00363fa43c58abf1396044434188f91036037430785310a9e26fc6f7839f25ee28b206ec7410bb20f8446f867d003629743ab94d9157e272c3418901114204447f4879f03461e6433b86610812188c47283130f1e109c56b8a3b09f651244eb89f90c9203744b0912d00e2175a56bc31315871afc1c348e591be272c34188f51f5a23944fd4abf83f616e255ec67d29e129763a083e1003619f452e86090c1e15443788e8d14422a4650e8465143529763c6801b07c21d0433e854d19d216e40888def13ce27f2472c9cb11be26fc8388a0c8b7319dc21691ad221e50a4a1f93d129fe34c42dc8bf9017219343f28fc48e831d042cb83e10036148cae288290eae3fa4a6c879f03460444472816113d3258411980dd08e6027c77b48e58cfa297450447418b2e0f8446f801b0eae3fa4a6c897f015e272c08886831be224043a089fc815f19dc9b080af2359231e879907a8b2f0f8400d8497040a207224bc55b0f42536432f86770e9a1d4c2cb859b055a49fc2e68459092d22ee4bf881d8cfa1e562a68ea48f1b19f49e647198a9e3e1a378c4810dce32e20d1c7f3034518963d189648883156c2e6807321fd0f861f0801b0b920f842ad856700360c7c147867d0f42536432f874d0ea619dc15680030a9a33a4756864d0eee14647338dc5055639040178794815f10b40fd8409221e50fc22080ae8bdf06a48874577929a1a1a220c33b0d450f8600d85ef0aee0f8431986250ca2561424d8af087c315dc00d83e1004b10a414081fb081246b404894330212041c10e802501ba11021f0c5ef0cce006c3129309120222841f084388c4b126c59d43e187220e7c1f0849b166115de2f795292b0a15dc57f85f12a820ed457645778bde54a47d2801b120222842bb867d0a9a3f3c47d8837235a03ac0848107004a39043128439023a09bc4f38a648c4b15340848fcf020e00942149433043a03ac14081690c4a240445088fb106e102421c811b072202fca32462581d20b9478d45778036102421c83910aee47d421288e51a7d15de24d85768bdf006c27c88f51f5a18942f78afd27c22ce4319cfe90f3e1e64492462589f223d47d6801b0bde2bf41eb93e1167219f42a6954119d20e7c7e58b568bdf006c1eb954107220e7c1f08b568aef0e7c59845698c463a9229dc65116f914de330824c89f31a1c1ebc5f116f90f362fd85f116dd068e3a782ac8037006c50c856903460f5c00d8a0d0826556444f88cf079913d633384f70a6d0f5e00d8a1e879b237c7d242058be228820d1ca150037081400d83cd03462d8c333860715ee03bc29d86070ab618a43298b610cee08bc87f85cd02fa122c68541a383f6006c10283cd07ae156c33c865f0c9a13d420686670c0e068c31290e9103a08bc47d901716c10f5e00d8b62879b231c00d820509f22d8c2b985d90c1e1a1c47a88f71f5a21f457b93af079a0f5c5b28a6f0f260ec4a8b45738cce2d9457b865101de14ee7d289af104223d420b817d0cee40342f78b5089f3006c4638b630cce08145b28651261217c447a88f711f24034469881b094e46b407589e90f2626141cc878d0fae1f6c3d386f1270e1d6c29d92b90e3218cc27c88bb0aee15cc45581592121231e00d8b428c4b181c2ad91ad034603ac1ed848b2919006e10285690c4a2a441d58439118e225c44c889f1f5a21f44678fa50d0e194c2ff945715f6298c7f494c31fc61e2c0a7801b15e92a461fe88c707562bf4334946326ee2ce444f840d119e1a143298b751fd23edc3cb8925843e0b1a463c3fd0756231c21c8667112e227c7d688cf2612515c57f48c795fa2df433484130ca217c4198462596922bcc209958501de) (ReplayFast.packedGroup 6 0x236a0d6c42b05fa50cc66f842b05fa0a040d691fb1f4e035c11a89a2978f19a447a8fad20e224044508b51082627445a04bb789fe2ece21182fd050216e43b3840d005a040c66f809120ae0c6411b4b9f87fe2bba5cdc3cb1d120eb64a183ad21a92b8e48b92c495c31d1c9624ad7a60613fa56ac75b13712afe32988da95630eec41d4a91919e21e2546c30725ad2a2686f867e94bb108433b8407100e45c44dd8d1d0ffe45d492483c7210e55ba52ad30914a7437c7f34a4784fe106427b8761263529161e39170947719f44a2c54d128928e66e88a2d81922bba4edc8f50eb6276a502d0170ec223d44edd00d1371275e2fd85ff15111cde39b850093ab1c2ca1345cd8a8e3ac211bc1cf12720af415d828517f208dc0ad426184c217324e6c1db27fd1cde39b83f8933f199c80b47eb8bfe17ec2f88ad48af7201c68e44ff89fe19dc40384210ffe1ecc18d863f20be1c1c2ee840705ee44a435587352ade1e941fc833722e10e6e1cd857a8d8b198436244558cba11522e0c6650fd50c862e08320868f0d1ca47497b881225ea261c5db255d106e20d84c28f0b006c3c2483b85f63e5a3f5c65122f51ec6209920e8f1f0e944ed473d8822103c613472387fe0cc22f9c5f32ac11bee1ff85ff0e451afe3298b3689ff1afc59b86fb0e7a1afc05984fe8d7f1bec4f3878f0df61cf420986690ca61a1447a8fad040e05f4329868512022284aac8aaf0ca61a1448088a10f621eec21386bf24491ec6342890111422734558478f8df61cf4329946d01f619a4342890111425144550473d8df61fac39e89e715151cf637d87eb0e7a279c5404777920222844c4473d8df619dc3f585a30e7a1e3c3bb875b06ae279c32986851202228447d891711ea403443a8411151a13dc7d085350e2e514438d83d120ca0b3239ec73d0eef199c4f38a8c8e7b194c4f3873c8e870a0c14285008e7b1a1448088a1139a2a1237dc7eb133e30b46178b9b0cd2194c34288f5201a19dc5598fad20e230943c7875b09ee14d42ff87bb11f2206c47d89170b461d6c55989d500061bec5ea83b90e3a1f6c3b687770e861cf441d87b0933f1fac4eb899f18ee2ecc6d8906e933f19dc3f58a050f1e194c4f4868511f6245c47a8fad0eb628b4837899f0ee528163f589e913ae281463b8bb318be05fc83780fb0ec23644429862925cd28163f589e90ca61a1447a8fad13ae28144f486530d0a23d47d69071176a1d8447d8917145b1dcc38e8b8c940b2eb48378c6093d3199c3348bb493af2b2c5668a870ca603724e3c5ff076e55aa4c4c41128ed1fae3f5898911d3279c53a47eb91d226244f38a72867744643d987b701d210b40fd840d138e25e449c87eb05ee197c39a924528920cec15f48e99312199c32986851202228447a900d11d2279c53689cd873e10e2352c0c90d49272e3b08904938f035c06885ee91d319e43c78d3f0eb623a24c4cb6113122cca4dfc40b0f3e1faa4c4ca6f0cf22624248956d11f623e448b881b133e1dcc3ad93870f1e1e9c63083a50fb1267e38e8bea9313194c33386850ec223d48069441257125860e983a507722f8a487c3ff125523a607589b890e719fc3b0887291cb403448f48bb90ea1e0a27fc9e715b50a2e27f828a91670c24733481da9961c82171c6770f1e1eec17147958c0e43fa1eac1ab0f760f523c6cf3f1f211d8e0e684451ccd1bde81f8d410571006e00d85230ded1bfe37f8e328e8339346b14739932a36e2395c42105c11bde00d878c85ef32f417b44db8cee1fcc2eb437f8fca1d3494042e385da0e2a134ce7d1cae0b8c134837e833f067c26d46ed8ab656d20a6c3f3029a2fe2351c63b0c72173a24bd129092d18ce3ab8fe924820aea2dcc6770f1d13c627884eb0dba425a2cbce551bf639ea006c00d15d915ce13a8d888037201c00d4497938e1da2032c06500d24b0a130c2610b9d124e24c807684c7006400594ff04310926124826304d65222131ce4504c63962226c03f2a950f860e18d4e839b3a9c73d826b1ca906de0db8d4f1aba07346b241618c9205821b6ce7b1ac609a472a42e584de3902171ceb304d6395a115c0ed01e22a32112c2bd0dca0ada0b0d4f707f1017e25d84b51b3100aea1f86a2804b2914763401b8036148c3c6801b804a00ac00d867d0c66536424b81ad0c0e15446744025804a017c52c88df00560a0400d84090cfa17c4319868711f2206c2a68161044a28ac40e8ce90c1e35cc5028a4d02fe2622112c6330cee0a040fd9361235a06b452690b905ca28dc24f871d07464c320b0c63314aa296452986f10e3611943938f56815f19e40cc849480bf19dc01582810586009400d84090b4619f4319854d015e129c6748091035a3aa40b08d730bb2183c34388fb106e089457b822b1eba127c75585bf0b860ab43958e991c521ce402f86f7092618f44599543121e0cec3b182bf017e43b2115c409046a1e7c92183c906da0d42112c42b0cee0a048d682152172170c172849e82c305847528f5f0ae6255a0b0cacf1d4902be33e854f0cee00ac00d86f119d206b475480af1eba127c7558ff901ab1dac75340af846a1e7c376402b803602bc07080250056291c05795c51456106446f8a590be24de407d8a56815f0354012802b148e237c00d87571fd202bc52b8a2b01bb08947d240d5804a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c01083a100fe29342f39561145607ec216867b221e50fc331d27910b64f422acc29d12f90e86331867b085a102432980210bfe207417e891107922244332868311ea23e42ac88811096206c0c183a117aa10543c78a2912c10e861d081d500f21b7a40ec663085a07ec010881d0502041446d918c903b00842ff86630cf610b42048911114a194c332868311f2206c42588f511020f242ac8183103a2f5420a89ab0f1e28a64d8814f0f1648da40ec3a103aa074c03c814f103915662ac8be2914b19ec2168891912255b2331c653004206cc33185e7079222945d68be303020ee471248a5aac2060c5c683a110770f24712454788421024010857b0a8e07ec452828105f620eca3a939127be24e2452c0210af6151c0fd8421100e10143889118903b35ec3a4881c8a8f288c0d988a50302151a452ca290306151e4038e30819713842a34087800a008406580868cc7194c33140878ca628645b380870bce0a0421582fd16a2558457b81fb020a46341778071230e542a043cb670ca619942f3868316a223d444080870cf610b4452855917b522960c187af23ee105459940cb887e008451885e70ca619f42bd8807019619ec4524a318af6288a2c9cb7f20de2c02002c0050b262ac450c88319f960bf466f45938b26008441886530bce19943418427146219ec2ac8b0c92e30c4c3d0897106a528c6329808692e305bc0b3822d0da64632461c40923ea0a0c213831303f6512411a8233041a08b49c38991231920c62138c330bfe1a1c418867b112315645f648318bfe1a1c47a8fad1121164e42e80048ab30ee45184005800a00842ac8b671432194c2f386650d0623d47d6802d01d604148e18af68ab310fc002c0050b260eb2002c021000a15644188a190bce19ec33e8807114b17740ba89d30c3a387a418c0050a16194c33285e70d0619ec2138a31161915665118b670a17201c8e840058ca628e404380050197283413c8a12810f2bdc13c8b32800b00142f38301100e2bb438e8f231e36486c79440058ca609e41478b390bce194c13c89710cca1a0c47c884b0302075447a8fad238601444da802726d20f740fb881b11ee230c27b80f323961564002880d106222940138b0701961c74043850b227a1f6a51cca39105a2afa51cc8f51f5a2c0459e906f16fd28c647c881b11f6245c38e8fe71fba4a724e3c287147d0f7e1f983e9069d0cb61fe822929c20f7c19648c9874223221b1c18306c5236651188690f0a23624dac5e729c9246657188fa8cc72ee43318c6485372c84200829b1619236e6be885a8a530414a55936484f310649b4402184f200845394083810625ca13cc02104f213fe4f38b6084f3008413c8a7286c7020c1d081d484f313fc01088db136a006c294891916ea4d847d288fb11f221b4425881b04f20a54588427998222f4c1d285ff0e3a020c94e827906c6075248cc9b51439236e0108afb004219a4294868511ea3eb4838955716a90a6e11482988043236c010867d0a9a006c14d80e513f603246e248db8042006c533829b8cfa13fc14d80210036236c2a68679085203948d68dc5042a4d84075891907fe271c2078c24923317fc3438ea511ea170c806849f15aa2c9a46dc67d053600842a6801b01ca236c0758dc513b6032450f8a19123255b24edc65316422c9c7d2891993b6101246dd1ad05351cae1d284010622055ca4f4021853619e401084fe8df7199c48c901685371bec14d8a628df70a6c395801b0cd2194c34286fb14761cae14d872b0cd2194c34288fb1202245c45088db1472104ca3b8a3094732aac3a392c5153928c6a288a9491b7194c14d86690d0a2404450872b09fe06b45d98a6f14da1314535476d8cee127c97683290f6e4faa395c4ff05fe10ac33b86690ca61a1447d88f9100e26ec2ee80ad122e206c3ff875b0eca0e443d3872b11b626fc39d876d0e3a299246dca77258229aa37dc9011142299c3498a6e8537236c37d8a311472006c52080c90e8e0a6cab688f711863062520c9e7172928e651886fb11b6006c40380e5147128c637d88db14191bee46d801b0ca619a437d868511ea3eb48069071148228c432986690d0a240445088fb122e23dc46180c90d261d1c97d87710eb616e46304a319462279c6074a318b721d6c51889e71825290633486530d0a23ec48b867714821d1c3b8875b1375290646d801b0cd2194c34288f51f5a41c4aab8b1e946303bc4dc46fb8cd2194c34288f51f5a41c448088a111f6245c46d801b0cfa309c37d90750f7616e4001875b0a9a28c43a3876d1d521f043ef8eac946329041d98a308df719a452684130df5309e33486530d0a23d47d690712aae285a51fc4231e791bee51f86fb1499309650b80c9163d306697d8bb495af03fc0818022934710ac33b933d0ffe1ecc3b3828105fa10340d6893929e9236e56b88db134630643348abf0cd223d44808fad114241c45a88693163d268e56b89a3183355b448088a115ee2faea288aec934713fc21188db15ae19a43dd85b90eb62afc47a88fb13463eb448b831308162f747d1817d12ee0b7c17493b697bb2c845e3cae11619268e48088a11346104c4e88bb78d262c724d1cb210bfe1d1c4fa48db95ae13fc5db88db035a268c80b866715f9268e48088a115ee2bcc2628af491b7194c33481ad178e) (ReplayFast.packedGroup 6 0x2cfc596897d1701010e21988e52bb2010c58142d3881a0b4a021c23717ce0ca40d6823717ce0bf420683c316321c7477c8043237e1db2194c23708560bf45c08b5d170e13dc1948b4f16321c744118b8529b21cec66f87751f8e244c187900d11020d9a411c7af19e6177c46692f4865308dc5ae84131f86221444d89f1163108de21582fd05021034016810319be208c82b823704a61d9c194488997c2312c1e1888891cb0de459f841111ca2d745c08761163209147f38913123a21d445082cd07a223aa472cb3f084e2e045238b4f0a622e1c33583bd167e1d8458c94111fce2c0c48980fb11c9291e3b083fd1476227448b89d59fce2c62260c42720a248944ea880288670de45c08b2d09825764581841307fe291c48e88a108662c62523c74714834b1458c44c189ee290433d95c5235a3efc07593e3170e2cb459f866b0ec21302520ca411659234648f83fd11a2228451d4a41967e25f45814a3b875624aa51cc16302d2008a518c7271cd50d9e17e8281085619ac3d7836704860ca48b282ee8ebb1dcc353c75f0eba1a9a515d2ed0eb6250426d4a2986a21f7c9524a179606276e5c38b5d0cda0e7c0c387af0baa0f3c3d84435a6ee10d42088ba08db71d2436d87208fab1f6c2d487d493972da44d5cb03170e2cb45c28b190826177c1ff83b51c75037e39380de845708ac55b80ef15012696531818714d91b2632d86c8934308cc0114433876a10ca4c1d1ad01d6432a3dfc8010ffe45643838cbd0f7e16dc9b542238816088a4bec66f148d25ae2088393062226844874711867a2baa19dc42d01d244640fd94a91eba0cec388496185fa3faa235c20d10050de653d817906f229bc2358961156a2ab42088989112e21d456d93ed0ec22a2c865842d01d63fd24b0ca6708d629a44c4889d122e272c53a446b94de20142b7840b08d525161da8a649283122c29a443d8fa610f23e3c0031fca3ae43e38ec2927b493415f42b5a8760ad236dc40d0ea61b6c3f849279eae3e0c25b8dac86ab40bc1aa946e91b30f2c51f83c890470a0421189408e07366c7a78d968be71c2480f82f28bc313cc38184ea86f320140e385e106f21034402856f20fa0c2c206865b100a1fbc15587ed266e4b7c65d874d0dc2071c2a2813324360f2430f90db08ae277454f45e1900a39d227fc4ff0bc20d8c0028b610f5e060c2f386651f3e0df444b862710451786002802116f1164e155896a86c7235c403907d000a0084a9485f30ef644643d384ff0b2619942f38779030623d447c88cd1096178452f836317f5164e01088070be61dec33d8a230f0a164a27fc00509fe2d522f9c8d7100e41f4a9484ff000a008433e81b316aa17cc2f388d90c3a38da2f9c5f31785236e9b6883891af235c46d48e1854a189cab048db89fe00840028b7915f62d1cadf8b5491b3060c0c08bae90bb0ffca0d44ff800a217446c84ff0e6b102c8fa8807080a0eec88c87350f7208340ed89bf0dca501246cc85d11af19ec00284ff000a008433e88070bba17fc30e81751c3e2d1c0ab8b7690bb001401088d710ba2d845bc893d15f5235e002802116f22bec5a385e713062d8446b864f09a61e2c1d8868711f2206c3ed871d1621235e5a3898316c2101c40381810bce09e49a28b3701d62dd40778a1d005a0bfc592951b1dba2c42464c8d725f10a8ea6c87a10e620d341519028914b197c3d09316854b105c3d782a491230a1c01145f38be6324a3c7cfaf121d1dee8e883a08ef31994975437d8bfe0df2340c6650bce0df63bc868285a70ae416987f0800b279c002429b8a9a33a2002c005022e0df414d867d01ca46b4075854d1b8a03244ed46638cf610b4a114593822e008433e8869117a17740728ae7078f18746ef437d8ca6001408b87850cca179c34088f5078e19f414d900d0a9a19ec21681fb022e008433e910f287e3a946758ce70c3a197c1be866313490df68d680eb221e0df45b145538aea4f421bec1170f0a199433d842d03f6194c27b92b923961d6c2a993870c9a0df43a1950a8aeb0a0c03e9278878f001408b829b100e19ec2ee87850bce00841e3445f90b6443a14dc00505362bdc3298005022e117c14d85e70cca1a0447a8fad29c62d8a22fc02111b10a6e33e81171289001614d80050ca6008422f8b668a8f4b145864505880606cc22e83130776537214dc29b100e41f401083738cfa238214dc0050ca6008414d8a2301ca286433285e70d0623d447b88d3100e0dcc33d85dd02ea274c5108ccd1b7a332c2aa85050ae90dce32980211446179c4038407141a0604ab091711c62285c1b9845d23b6283ca8d896885370014010829b07b22d9c329845f8cca179c34188fb122e2f721ecc021074319ec216943f221e46b40fd8407080a45c4924845e85370014329802107422d9c33285e70d0623dc4378af726d22d0c59083d90e8e0a6a1d0c00500420e821e3c67d0ef50e861d086530bce199434188fb122e164c2a382ff015a0f1c1d086650ca6179c3418407100e23ec48b85930a8e0bfc05688f51f5a1e3c577881d95c22bb23c7c67d238603ac49387650ece08f449b454791f6245c2a345938ca609e457789cb15f9151e58d8ae1160d0e864038407105a405c1d08b3d05fe546c5958b4d1dba2c5a1d0c8f51f5a164a043c4151191001600280870a8e)) (q (ReplayFast.packedGroup 6 0x53643a5815b15aa4e1c38484250e921cec3d081a704e205f413e8cb1062610bc44c889b10de212c37a93e5029e15f42c8839103a2115407a83051e62323a07ac89b1096226443786610cf607ec2058d7327f2193413e8cb1062605f40d0856529b21bd40a7936e819b0edc08b89a9167e2d3c208827f121e225c44c889b10ea21bc425881b170207c43b080f501d603e41668d3f231a2e1c0be85ed03a607540aa815110222034413882f019a0a5c19592f71365096600a825908b1128e63881b3283a20ea22cd43710262c0a12cc459002a2904a1b825916f62c0c187941b170d09665818b7b082650dc5a78b8112960ea44e8866f20ea1eec44c889d1cda1ec443e886d122e05f412c8b1888b3079c581443d978a291c61d43898cc20ef411ec313262e102c215879f04790b2e2a0861508de4d7200fc5e91125005600a801f2bb22c0a0aed3230b1216c43ce87670581007e00a801f14f65714581401f802a10bc021943702ba0e2421e93e3003e19ec21691ad221e03ac07e817d28ee088444b8875119a0b2c3d088f328b20c14a2742cba7c60b2c6218c3f18563f4462042cb84fe1e0c1658c6f048a2ffa0f8c1f1167d007e9f18bcf1762502c3d7801f177e4ca45e685df12a61c745c9401f8bd2007a21ed42516050e2600a8abb152610444c48389112d0fd63a5828c871321d41c48aba8717456425e415d802a50dc0ae438995ca0e1e3b08982866714ac296847b09fa008a0aeca7b167e2c0c5a78411170250948d6876116ba03ac865839302b90936a5b85d0802b0054217804303ce0934187c30f0e961d4449282ad0f321162187c6612a864c8c29b879f0ece0b1a126d437082610bc12694990862225c7d6867714f62d745c08b4f0cde081c0be830f170a18242ad91010f662494197c79d12c90c3e2098431113221f43c994f304522c6212cc22901d610ac38e92c504ee1cec121838f09460c3c1978030849b104ca3b889d122e16e43ad89d4841703ec3b0820b10aa432a11ec799065a087c828937f04a6076a0f8d443219500561008015142d078e3938e7e80ef3edc33087650ece0aa410f823d031a157485a87f70062167c1fa8514802b01dc2178043286e109c0f1840b062609341c8846727e21e6400a821f065a4dfc1c3825302b50056209801502fa51dc44b8fad04b1005623387a108164724113831327e2109c2098661294248943dc82a915aa083427d922704fa0fdca3b801511322ab40f8886f0c320a5c05f89f8849b102c20986610862225c44e889b1f5a245c40d824d157e081c0be8333272627dc3cf832c86672bac1c58aa4849b225c7d68413155a0ef4126817d04b32afc103424d8626102c21394b92942001c12c41e395c62afc2099437086250e420981e3286e10c444b8fad0666226c40d889d10da09345a78b8701d60f9c0be842f0086109c3308b190e3a08a43ea82770f16090c251838f15aa1fa2199d34f041219bc64b424d882650dc218889b1036227448b842f008609345c3432d8cc20aa49bf820c849b19841c58b1883cf2cfc9f68b8083c72d3c3c78b3e80ef276c2099477049a102c5718077085e010c126840b112e3eb42098abf0412081c1f480eb24fa0cb40be889d10da0f9c21382010666079c0f18b4f02fa03ac1f3842707120e3c121858f16310e263dc8ad506ea4c8c25189690b623af460285df18050cce1c490c30f4e0ccc4d5432d885e2b145528229074e0f2c71e4077849a102c1f4842f0086104c5568ab70f220eac2098a9f0cda225c7d6820702fa0824075889b103610bc2d487a7257e0cb4199809522f20dd403b8305254e150409d433382ca07941389106865b31049f68c94849b104ca3b842f0086104c44b8fad157e081c0be832d14f6109c330816d02c60ef4a5092250e1e1ed41548ad50aca1fbc12687f509f63e72196cae3286e10bc021889910fa226c40d88971f5a104c55f8209040e10f444e89170cc20cb493e833318b62f841c5c71d258a528c3ea433390fa053c10089cb00060e2c0f38b190452390c3e183328717000c0be8e3d071608a42d68c04939719843d387b905522b549bf87f1031a272a196c87d029e1984562832d0fe21e2c1998aa4887b2adc55683ab153e053c217843d0b512a7e62193ed192d16a6001817d0b5a16a41c581e7060a39a21c5ce7921920e2a21ec661085e1e9c1548ad50fe21e2c54f83330faa267421e8375060a116c5ec443d887a3a02571c3ab26e52b563a5875104192afe3368b86956f308c9f68c5895631d4429b4aad95ca4fb455d432d90fa21bc39d832d154921c613f898910e253824a5c413169e252c5c34a41965a10bc28180430e8e0edc21c889d122e2902409c41316ba204c5c04a9f8402310c21a8c96952b0aa43ff494b9296349240accf32092082a21ad35b08690b4e43e881504fa0b4a545c3ed05eb0fcc18b82f4950307ac2e181f494bf2c0c5ae8b85067a2e1a3c7cb8107561e3c83742d184fe1d841688877113a23aa021c04316f5291e9f68c908a530bf414085288087010c5b4498f881a0a0415c8feb085650cc11a8d0f0ece1d947ae863f0499239607580fb235a2eea411cc3519061d8433780fb0edb4ae480689131fce2fba382c313081a1ee410681db0e0914a64c784290a5110ce04a802286cf19ec21693048653) (ReplayFast.packedGroup 6 0x10344b08503051e045c1898427035a0d141a182bf07ee0a14141901d041a033c4bb870b275a16e405840cf802a00bc06d8757081a0afc14189611fd2140c02181bb051e045c65780b10b7206948a780cf08e656643118ad91d65033e06d91f902660132058c1bb0c3a0b347218eb51b8e38346f880330da202c40678230835b10344b081ad0ab2338403e41ad884e103492082bf050a1c142609225232619dc3cd414d808606ec56983cb002a00bc3ab8043029a04942a0843c824b56640f1402f802a10340e8802f03f6049414082fd137a0414214805b27be1b04177943301ae073c38580711272125415a86392a85049601780150a1604920d3c0d7273d04960d3812503a1069e02181bb27ce06b41e481a7005e0a7e4888eeb042350b45ae41ad834e00bc33d842d03f6074400a840d062647d44619449050606b41a987df0f3e0aec10680d7134e08b44bb41ad802a074401788c3034e06b415d80d7058906b600a840d03a200bc46191f5050625c433d81fb221e4d841c5837f034215920d3c02f008606ec00a81d1034e06b43d094d90b2605bc16241ad805e0a7c0d38911008606ec1e4910f0cf610b400a81fb03a208443f086db035a0a744ba41ad837628a483d803b03590a7e09191ac842300bc887842d03f6074400a821104660a74a8583150da90846017867b085a010c0dd801503a21034a38834d06a205cc01d80d712f61f9436d81ad92462c620d3c02f221e19ec216801503f6074402181bb081a0c4c8fa88c3034206ac0d39449053e0a0c1508bf912e2187416681ad06a60d34a4d803b22ee0ddc9c391ad0ed204ac3a483711aea2ff20d6c7e10e8624b2092c015067600be017857b002900be0e88319005e010c0dd8015035a128a017c04303760c64a0e83c91d12010c0dd8319283a0f241d481d1063e00541478e610422159c3d094d91d0a1d343a982ab05620ab471e8dc3000600bc092421184222c0a1d4c1b31269084602181bb063250741e48e6103a200541088e8107522dec1dd81311cf50eee6e18a290a0e517a1d4c1bb118e38940bf8b5c84230c640e88043037600543ef82ab04220d444638e2484230c64021817f04210c660e8801510620c621cec63f0c8a2a549d5432b8f82000a108cc2b04222ec2166c1bb0599074600a857b03a10c665bd8b3f16061df45c041d196d2074418c8b5d169e0744215801505fa0a041958105231a0bbc0be824313890cae188840f03a210ac02181bb15a6005417e828113a22c0ca498896863308dc00a420ba71224f20e8cb6903a2082c18c43298e86193218cc04318960e744448c22842331ac3be8c6e8417010c59f83fd0752082c49541d183a2084461a8c7d19062eec3b0936111ca3224335876c84232cfc5a7841100862744105c89d122e2e041948fa083a3010c0dd8ad303a2084459f820b04020ff421a8b80842308046488c5518760ff421a420b8efa31620a6c1bb04162d3a045c2bb057a08cc1f78283044208541088641020228e40a640438086022c00a8523100e2da2021c0150af6010a045c44301160c6400a840d0eae036c4b093e31fd21e2c5f38a7b16ba2e0459f87612b8a2e1c8d687af077603ac3eb832b125224ac43a95888887022c2218318845f19dc11791008887005420680db0eae25845818be71702110c59f408b8116509453d443d88de47e221bd06f01f6214c7d68877112e1d8421b43bb802a036c2ec85e90bbe2dcc5c285410b2a47ca195c89b10361f6c194c71d1631022e00a8b03170208dc209808b167d0c662178042852f17cc817425981fe4d9a0b2c31902ca4b2a105c17529d638220f8c4170415074e3cf9542803f06341944015802a007c0e98c1703aa074c00f8015182e07ecaec83a1235a4d8452e41d3803e07c40ea81f103a6007c0fd95d907421cd452e91ac83cf1fcca9e821e83a7007c0e981f103ab203c8d641d383a6291400f81d326c20e820e9c01518a20f2c14b8bee803f007c00a8c1704b251540ea401f803e074c12c801528aa2eea00fc1d304b2079c980801517de06ec0218389061e0cac6338c8907222f243d7833d10a2321c40d9329003e31d2195c389061e319c64483a30f5e0cf42ea8de5190d079e0e9825928aa079a163ce4721123912126c6090ab60cbc33b82c7124a1ecc3cb824c8653150430a92b4852f08a41d7871d23bd079e00a81e7186909665968b0303aa07c4403842104b20a5c1958677263e0c943ff875b0f660ca410f89bf0e762d745c08b190cde1c743b794cd20e10ca6194843c8657075412c81f1100e41f452f42cd8bda17d214bc80720fa0de45648ae90cc20c6c388425983aa102c18981f10776555c45280ad0a0a0bfca778949238e004c003952083e300545b441e7a7da320a0eacb2d03a72c0c5a7801503ce2da417f8407100e546c76e8b1883a3208c63e415d82ba16243a587510f2e087c1604015965a0964aec801481f31e84a5b40cd8cc21e840b7847b2329005606693e3286e10bc00a81bb283a10c444b887504b251040f840cd84b2576406640f58cc2550c29b879f0ece099a066c2590cf6290400a8b7b0cc210940fd9437019a102c1898d7327f219341c5910f035606842b294d91f6e1d2c56a815b270e03d43858ac281eb102c330867b03f635cc9fc864d221e06ac0d085651f6e))) (q (q (ReplayFast.packedGroup 6 0x19ec21681fb0342102c2c494d907ea35ca0d0c57d09fe46b407e910f0cf610b40fd840b0cc21624189838b03423a0ca4b45898cc2102ca1f81fb2176378c9fc89e28afb15f42d780208afb06ac01081a3235a03ac567857796c62c845a887610cce10543c1847310f115d66ba8b0c824b0494010408794922d8c5a88b67161a1d847d284150306091447a88751102021a17bc67b085a07ec074911905ee1bba2b1c6470ac513061d192da856b130433d842d03f62a3400d82b48ac71974426859e8ab31764a5a81f88aa71d248a5453781e23602260c08b0cf610b40fd91ad221e50fc33193d129fe130405c8309081635cc0da80211ab2198456794c88a5710b40fd80e9223232f438382851081130600d8574897b47b4ad844798bca31ca239c8cf112a3eac33f446181c22d921cdc76113e9022e0458b2f011610441cd95c5284a46b488780eb02fa2d245a68b410cce1d842f284bc8737022c162c9e714d506a623d84790bd5022e162808b03520e6ca1086bf1662103c1cf95c5221e2cf40be86650bca1ebc230867e873706a427f8a68835306a4a108b3116720e7c33395c5235a443c59e80fd02fa08843d7809b07362cec46493088737443c3d0932911e611ec59a86b903c21c9c6c741a994d20edc2ff81a9167619441cd868116790e6e21781ab024a2cc459c8b1b081e199c39141a994d20edc0d1955d1679068e33c81fb034653642888d5881170b14216867b03525714a1291ad221e0d9ca1f80eb01fa05f40c782211472022c23981cf046628a41c884c10cca17941cd87610a5640346c0891f0f5e2d52295c8f5122619fc7f3954c87372d5c58987af0e3a0e6c97a44c196fe2de458b86670ec2247cad78fe688e7443c0be91ad01d60b4433285e5070e2c9c592865310e50e1e2f28386811706a488791ad01fa088404d867b085a50fc0c7867d0816509448895c50cc209c422484c10eae08cca6c808b08e61b6c0d2861924ee35d426bd419161d13060d495c50892443c8d6817d01d6509420882d10cca0e1c5938b1f0ec212f61cf87af1b02225c47a892b0cfe0f44314887a870f19941ff838716ae1ebc4758897113e233446785b30c4e19fa168c41116fe2d6c1688b2a889317942fd814326522dc20d4c1a9004213fc53984a314f2194c332867f11ea40348d68a7501d6247a0d4c1a90946279c53a84590ec20e1c533875729b229dc52a8a64870f1d84208827f235a03ac3c1887b10f218a495941a9882210bc0d5812513ce29b453a8a67073e243c44b8875070d068e205867b085a07ec3d094d91f6e35640d194b708921d2c27e816f06420ab40d444a38bfe179453c44978bfe42fa0d1c6610945050e2f285f1170504967f487a1024a1e7c2058cb10cf610b40d581a30792050c9c341258eae036c319910f034a04948fc414381b61d5c7f4840b03f64a940a18233022a125c14187090351128e3d094d90ab614548084087a786021a17bcd5909f60bda239c54102021b4c13888e688b3199442b41ab885a34fc2dc87bb03562642224c67b03f6356427e84fb0ab618941568449088226dc0b786cc86e32a243b842198562227a0d4c2190352175c2b186d2858b0b1459782c506e1115648088a1088751445834371867610bc1b8807f2aba0ed4583437181c214c459d8b310be2253a19dc9e714d10b161628a15058a126c5a442c5867611541b882c485a30ffc16843718822110c21e866706e2290a221c8df0be2110c0708531235a262c53080eb0ec23e941cf84d68633199c38b42c5858a10bc184840b03f60c64734842d0cf6198c88791ad27a247d405c92790b7a1984010431992fe46bc18c802088ab10bc00d807f0cca237c2218683120222849514443885e10d221ec8df20d20ffc50844358bca01fa19dc33b0f0a55741da849b16250ea633e907d0c3a2b9c7c342c5803607ec162433b86760ea41dd842f1c4e038403f955d25520e7c47d8b5716aa2c7c41b86a487530cec1d483bb877617c41b8849b164d0eee24d8b7c875310bc33e80e10f425364994807f0e76153c954955d06123c5c47d87cf122e1dd21b8c7770d0d0cee1b884ff0676536439d8a6710ca29ca1b8c31906770dc419d89011142262421c83b714cd0dc632889e714ed0cee7d285768633102c0fd842d0cf6443c33191ad27a247d405c8d5924f10c561cf955c859b19f40fc86211d790b16216867b056b154c88742b1919e130a020c041007604d20a6c1fb085a03a488c91ad029a443a14fc311082a544c89d42319f8624cca8042118cba186a0f1c0fb0f050746295905508f21af20d6c05f1b55069e00580070371069609591ac829b4924893405f80be249a058ce0d1c0607146a7409780921212021c009276100be04e80970045005600a802f194a0054058802f081a036c3ab89611fd2010c0dd81a505760534461834327ce0a7a0d2c0b10cf610b400a802f03f61d5c33080db1fd2010c0dd910f0db60534a6c91ad01fa04ac8fc812502860f2411681ab08e6187416695991f05050e952855912e904960a190ae81630054017804301b61d5c7f481bb029a4f9c05881a7057648fc73040b1808606ec00a802f01b61d5c9f3840d12c202c41e48211024a393c2a080cfa6564f1c09b40b1808606ec00a802f01b61d5c0a693e71fd21e7c3cc94d9063e) (ReplayFast.packedGroup 6 0x3b549fd419b9aca3acc25c8e8e824b10a40fd810702120bac4f1410b824a042a051c0a3033652020dfc1bf07c10bee448830285e310a40fd83f3120e0b5a151c67d094e1c62082c105063e539c0c1428988160a8c1af41b5843e15741e34105a35a0c7c0c1828905ba06d4082867d0a9a13fc08483b30b4610a40fd82f108be0c32178c44505f629943b1859724e20db2144c1b5063e060c8d681050cfa5272107c67d0c3a14320dac20f0cf6102c1d985a303f60c7c0c191ad036a0f2446c828905d603d43a88266836b443c0848107081610a40fd885b047a42ec0da91a705e108f6330823c85e33ffca6e42d787e60c5c10f82f0841f443c1d985a3063e060c21481fb041e46b4083810905ae100c4f1841b2175083e18f8183235a042410784030766168c214867d088e3ea482581b50a6e19743d085631fb114de1d985a30a6319f441543c78fe61e2410f41db885207ec85281db069d0ece18f81832bb219f43c283b30042288c43480e5117a41f42fa83c68353156c0fd865d2b5613ec0d4452b85da51cc9f5418b9c3a38d4404818b1b5d0ece2d783b28a170bf414084092719124603981ce87670ecc18f95d903050ece1d9807e88b7156ca6b43b3863e060c1878020845708ac4fe4375889e2f220c1c0f90b4612440c1428d950e2f24563418381f2060c53789452ab9060e0c180f902fe001427f85c9051a106413c8d250ca229247d68b15112e0eca146c4610ef224044508af707662bb20c1c00501f205fc0c18305051a0c142d181b306ea269471143758302388a0c1c00501f205fc0c18305051b109c189840b0b4619f44158cdf0cbe53646b98731277a0a346f38011003206c428582a915aa116c1ba82a28a17388c00189770b5a35147324183800a03e42d181b314c6060c1828e228307060c57a450589fe405c56e43d38d262aa207cc0f928aa03e41e98491900e1242260cb2b27da2dfa248d07d06e511e628180e50cfa15346ee8a2d14190f4e07c945507a510ce04d843287a703e41e9802084c340541304473973e41a2230c65115fd10ee2f88b6481f305fc07c843b16ce02cc5bf443b81f210ec0bf846101660f5e1eb80e10bfe29d2230c0b30cd211845be80e111d11186328908506fa240453a88a10a6210e41cf8b56887705fc21d80f888ab292406e8b62888712440708956887710ec2ff85f108c229ba21dcb6303474d3483740f9800a2c04002817f034603e4070954f01f20ea6298894f15e9068e002817f01f2038446e81a281f3008407c85c9151e068c4f38a62834729244f48bb503462e3207cc02115ee0ea444f88cf087603e44eb868688772a3c34343f595be2b4480b89011142514455143a9882251dc21c83b714fd05fe597808b82fe51540454367947207d20e1c6511675022e0e1808b0bca2cf2045c00503862bc40bf86691666022c35f84550d05022e0458b3d0b922cec58384c30433419ca28408b967a0d9c59e8e270116086459d43678116225c7d68bc916610a960c382a4838705fc0e180e10be22cea0e1c687120222842218b3282ff05fc1d48c2102fe2abc0028b9906ce306c2ff88d70386198440384d3265e1cec370874b195a0b021d4c17f155e235c1e981c382fe2abc4f38c1c82ff00140e18a6906c62bc42ff867d080619844038ca5063641f482385050c3a38dc0c0817f18522b544a44367830217fc470433b87fe194486b41c386762cca045c6931635021e547897f01de2532002c087011600140e18b2e866f1ebc26041c3a8aa2cca002c087011600141b3833703850d9e2d78b32856b4bcc3ec4005810e0ad45578367000a307a1b3c5af06cd0e862a683a886cf021c0458b3283872acc0028c2c810f022c04381c31686201c1b343378042201c3bd430783aa2d0a119c7870639070e0438a6b09fe021c33d808b064a2d0a092c6ff0392070c702410b9aaa36540df8d50810f022c043812528aa042a0e7c4a523624e1a085d10f235a03f4110809b085a19eca1f8a39031e50844889353060e10240e782331dee14ac5149459021615d4642847508f10c1e88791ad01fa0884216867b287e28e4075942126a607ec183840b07f20e84a2c83370aee321445784788743508421691ad01d6443c07e82210cf650fc51c809b03ea17642bb4307a35a19ec21693bd249210ec9c34125810e515409241a38cfe068647d89171ed10496092808b010e068446f95c500fe199452b87610bca19fc5298a3683430684ae2807f0cca1794a6c873b16c603c43b0847312361dc20d0d5c500fe1994a1081a1149a29643d7930911ea23342658d1a834317943328b6516c62d4407888a70ec24c243d7847316c223d429b887912623fa4167878b06ba5402092c087024a10b41838ff0824b021c04595c500fe508450c8b630bca03c42bb408781160ad40d0850b010d042e33d842d2262154c9c34087834204948d680eb010e11645668ad10bca1d84239891b1fce2a72043c1a1024a443c33d842d03f619f42ff84ff1fd219843ab80db0f3e1e844968d030c3a13ec04383131186083415d89a7021615d2043c1a1024a13fc7f487a1010d049633d8021064a04920d0c1a30742068453741a3834219ec0108325035600848d680eb159a2aac5638667082a1d843c181a310f22b3c23941a18afa13fc8d680fd221e)) (q (ReplayFast.packedGroup 6 0x74a051c7b70b46129c23b80a303150416084800d020e28e40698121005e04b4295830d081610a40fd867d039e04149c382eb024a35dc1fc82d700b203942a6804d09e214bc36e847f0bc6135a082c00d005e034c08481cf020e28e4090852b061a102c3d393dd22620bc403f830d0cfa04140b7c54f02cf1794787410580fe13bc92c83530f16423495488f910361794082413b885207ec19f833504723bd2096d1ad020e04241b341218626065c1de93c9231a07d40838a3881a700348d68109020e28e433d842928b200bc20580d302420d2c1a883170f3e087c9c3830d05e10486006867b08525164205812102470c4c1734121805e003420591ad0212041c51c867b085251642ec852b061a04843c5879f0f321a1c681821f11f235ec9c3881b0f4e0412090c42903f60f7c1a789e304720b5a082c7d701eb2c2c1cf8b0c81a7102c8d68109020e28e433d842928b206ac18780e10c1e02bc07283212a56013411c852b061a1c9c16b81db0f6e1d9c38940af905202ba027c651098615548be40338ae63c42017c1d5001b003418f8183006620c4006831f030600cc17e8281022a00840178459009e00bc08280d2809f0084027802f07e900ce18f8183001a19f401980f505363f2a07ac02f001a1e14082803301a70f1caaa88f51f5a298c02acbc914d900ce006801b063e060c02a8fcb001a19f401985c915ce33b202ac00d0cfa04140178785003606cc01985c915ce2694715404f801a0c7c21f8182805f003418f818309fe008c3c285e7003619f40178fcb19da00ce2e4861c804710aca19840905fa008c66f80908047102414082fd01b602f428582bd044a0154011402f801a0c7c0c1842b286613fc2048281020a19f465285c90eae0c3c2b485ff036618740b98ced11b2434a006c02f001a00cc27f83c706da199406980f50722013c07fc439113e233caaa404f89fe013c55540f586262292069c0f5001a00bc1b684ff004200cc082831f030619f4573861d19da298c07f839101a503fe189840b206628fc21192c729de3a7c3cf828881eb00340198313063e060c21184ff081603d4a6c87a119be28fc85282870eb2420c372816f06a6059c0118251211a299207ac00d004214c2069c66509fe034caae8aaa81a70084573804f08720ffc44f90d7119e1944282404f89fe2b2c54e90170e8e2462019c105001a00bc1b685e509fe0f1c1b6866500661a0c47a89011f5a22841468bc907a500ce5438315150900be0068033063e060c17f8807005d00ce403800d004219f483e8936805f008433e83a0801b0c7c0c1802f001a0b3402787271d8e00cc2ec87eb294e197422d855b01a60d246b78e4b233a0222069ccfd04ea09b41398e891cbe392c16d835e809f00bc73a4033805e003433e907d13010036017800d0a823ac2017c00d020a0c7c0c18033005e108c18995a7081653643d08fb7061e2294027874b15aa079c1c89297093e056c32082530ab225dc0be845d047e0d4c0a790c1140201cc38987270a82034c07a874112a22c3207ac6831db223e4209884b16ce26d453740d38e822bb2066c6831202228421c8af6805f00cc18f8183001a02f4082867d01a610ac20594d90f423edc187874b03ce06cc2af80f5079222941f9831702b600bc31088f30046040ca0b402f817a1504017810302460334011402f817a00bc2a082f9026e095413840f5820a06cc2af831f030602f433e80f50c421c9c1e4890a81a700cc18f8183001a02f4082867d05fe093c0d9855f01ea07e4310872702423acc3d193dd06563ae205ec28701fe13f406980bc82430bfc21581b30abe06d412c80f50c4239a207ac541005e04ec09e810304e1015608182f4809f199441640338066093c57340338cfa0034082831f0306093c30e8ced009e102c02c832d00660c4c211840b214a28fc12982e91dea099c32089cc806708f42058059065a33b41898423214a19841ab82c3063e25dc72b845d047e41ec7218e0d06a600cc3ef879901ea3ad410f86430da201546b291f10a8214b4096812105e5015602a82651f72091a027c00d049e0c7c0c1867d0c3a04140d98e2b19da102c403805907920b8416f8eb7009e0b7416a9151206637c474d89070a66000c1b08c6c809f19f430e820f1cfa395c1ae813304d2013c54d42e18cfa206216fc42b043e0b649ef40a388561fcc3d9830280b31aa43558ab0801b016483e831f0306003418785e510d1003616f830d00b253643a5840b1f6e1e8418f81830856041466f800d15aa35cc94b81e7050e056c12989771fbe0bca006c059049e21a416f840b1f6e0032036c67d141100363d094d90cca0c7c0c1842b020a0f2445282f505ae03ac036911f01460dbc11f90db14ca1a1c47a8fad07c2470c006837d17190b7eae38058849f0c7c1878182810f42848b040598a06041418f8183058610ac222841b06e62af489c8677094e4ee416c82df0eca1ffc6fc8e5f05c2016436384711d2e093c0438ebc849f168c67e85bf0b863a8c718885f0dfa22c445c900b10d64684848824f1c9600d41ae8d77068e3862222c41b100e0c32172c2e51cf5106e18f81830cfa0c3c41543e193fe28d48388a2682df05bc11c8d82878f194c539428988160a241fc43b39b361c0c7a78d9d1b4d0db627f802114f10d7e16a8d768607) (q (ReplayFast.packedGroup 6 0x3ff2066c66510b1027658d8b391662199c207867f20ce1e42035c0d90a82027409b4053819a4c22017c747123219fa013c0530ca600bca6c873b00d60c7c01380f9000a003457d932915f21c6c95480cda1be1dd2029c31f004e03e42f280cd063e01ac01380f90cca0014045868312022284029898915ed033618f806b004e0014577406b863e009c07c80cd0bca01aa066c31f001a00bc02994d90e76389c3d0840b004e022c20c81f702da03e42d1862b024202f413f898907fe21c444b8849044e51fa05ec375163d01ae18f800d005e014c71380270116106407c86650d063b644808187114201ac4c48b5080d700340178e27163d014eae3802f863e009c07c86650b460014045802f1796047c2308af7082211ca017c31f004e022c08f802f0ca229245948989112e3eb48378b7c805f0c7c01380f90b46050c08f808b083219949bc868301f62404450802f13122d8a017c31f004e03e42d18143011610649bc80fb164d009e029806b005e009c57783ff001a389c0708af51602103c1cf85e50f5e254c38e8aec804f014c0178027001a4c0457b4053801a01ac713812508260334006806b004e05b432f840b0f42536405e85d900a604eeab4947680a72c7c0298b2a817b10ac2ce859b24b21b8c32086490aba360c1a9821f100653144838759067202f447981031ffd0496006806b1c4e03340068027260204865a8837516cd033600680e100d701ac017812080d703340358104819b19a40358b29210a240445080cd16425144582406b805e01ac090c461019a2bdcaa7802f02422c04aaa8123920222845f5412187520032035c669001a01ac209803328ee227c467901716ee0c3c1c48449170604845ac40338ca217c4019406b819a01ac5b240cd801a4c04013406b8be21944334800d0d0623ec48b8027260203345b3833d16a20e2403540cd801a4c0433486510d0623ec48b830f00d72f1c5b040338cd21a0c28e8900804f0034013840b00d600cc0b6907d29b21e84a6983511b060d4c0f491b707da1674a41803f0dc6511c99481e7271e281a019c033040a0034a2a80cc823f515400640cd8066237c06686690d0624044508a110d262862066c033005e2832019c00d004e102c0358033019a050c03c85f107ae522c5ac41058be22ca2066c033005e553a019c033001a0414205868711f620dc47a8fad019a009c0358079027e270c00683c10cfa2c4c1d1830f28d50416019800d019a009c205806b027604945a88417245a2d8a019c0cd004e01e4017811f061e00ca066c00d004e102c035802f019a04141e08687083a01e409188f511f63eb441b8bc9027f52945ab410580fe041409dc0f5076a0e8c5a8412390d2112a035c313077a01aa066c02f08c203340918b012aaa23e45768af510360cda066c07f0cca033457683b515ed04b6069841716b1048e00680270782100c189806b80e25352019ca2d1dae2e5a013c00d00660f0401380e1025a04ec4c38123001a00cc1e083bd004e0384096813b00d6105c52480d3088504ee0068033078204b450c800d00660f0401380e1025a292409183bd16a2105c9bc80eb02760c3c072413b861a3b42096c123001a009c0708033077a0e440928205001a009c070812d061e54a2096c033072200341de802702460494ac283d6824b104c334843d0cd2104c00680e1245a14ec341833112020ffc4508b051a562c7a091c00d004e038401983c1072200bcaa780cd2ad210e44f44027801a00cc1e0802f00fe179400683c100fe0ef41c88105004e55740908b5080a72f2442890071a6d009e83e94d9236e337c0b68567078201fc1de81bb063e39a47038d5b120618540138e23027e014c0af883f1086211445481890f5e000c3fa94c527ba3fe43ac8e6b189a398c2bc8514820b1994066810514921a0c47a8fad17922d42082c1050872227c1588b58819b11840664121882e061c15286271db10416a338bc881a703bc4d7406b8be2318a026c1870f6100de01b87391b2900de01b88f11dc100de13789951dd100ce019802f001a10ac0f981f51f82058c0b4840b22e20c340388037009a19dc0ce86df05f60e0c8c84037861a00bc33e8037061e527201bc17d03723b7c0358ed1268e00da038c313279202bc51c404d8372013403884bc8067003401780d3081619f48b8830d020a048409187270065048e00681690cfa048c27091ed05ca358a091d0db121a37a492c915100b213b2090c42b03d604840918677033a127c36f87672235048e21581a7009a52e4a65911f05ad048621581eb15020e0c0d393dd05ae52e2082d171061a034c07a8e60806f1a1c47a88cd1f5a19f403f8b150ca2346c01b87af1f462e2a019c54f006639ea069c00d06264f2420580af1472119c3cc9171062600349e480af14724fc4211830d19be28fc77a82530f72464a057c1ff138d013686d890d00e206e488d800b23f900beaec800d009a4f2c33d842906f600bc8d681071472102c091840b020e4f2c214852b29aa0c347ff82d7007a1e7c1a840a383be443a026d1ad005e0034069812d061a10a40fd867d020e042451c810503320c3c05780e50a9a01349c389ad21d21d9c3b282eb0ac2056c6bb8996809b02bc070830f033204240838a39024214ac10087b30f6e04ec0268e410146168424093890c76) (ReplayFast.packedGroup 6 0x13ac24c81e4827701ac019813b0062009c5798aef15e217945808fe3027e2bd4315862d12d504ee09d81678062027604e8027027e2bca09dc03300d600c4083c24d279d02763298afa80d701ac04e80170d0d02760139569176d01ae3438901114210e41d58031004e0272019c033087600cc0358a4900622bdc3348b2116c2031e0178b0c80d700cc5b285f100d502de3938eb280d700cc0188af716ca19a484288f91036009c5a1806b16be1504036cb2102762d0a035c71b020e031a027c41921262a440f1404d87260132019c0b700da041405b806b00da00cc00b804f0d26226444b8fad1f4605f444e891710fa21bc80684130cd207dc5be8fa5016618a431581c3028619dc03b8b590b721eec3ad89410ba501de1d583fd0622212413e80770eb61dc43b9829305221f3480140778856127c17c87a70486347a027c5f100d9005e48088a1002e013a019c027169600cc58e406d806201dc03640b7806202dc0188461027f00c45278afc816f11840138ba5013a3e92035c031016e2bdc05b806b2a5219a45b08b21161a1764017411d875e1dcc7ee87d880d702dc2ec8a49004e00c457b86690d062c845b28b4316c61e4c08e860f16ce17040a9806a82774364586406b8a82028425381bb1d5a01ac6b18def240203ccab2821a823b2d0c5b2879311f2206c2ec8b5f0e361f6c083c3af161901de20980770ca204ec59440b7816e176435840b78bb200c4036409d9202228421c83b5171101de209866907fa1a0c1988901074e2284027406d804e2d2c58e833b15e5013e2099477160900c60ea807700da10b404e804f03f600c48d681990ab6098c69884530cbe56aa03bc04f00ee02dc23a825e816f013c03691ad0062156c2d04031813a00c433e854d00da04742f28ea480ef013c04e806d006219f42a691ad020e04240f286ed023a0c340b3406d809e19f404e80310c2a1524459804f0cbe19ec21694590c1218548d68031013a01b403b80e905521c1c3b282ed07ce16c43ac8d1727b901de027809d006246b430a867b00da041c32f867d0a9207ec3f980770af2193428086ab0e5e3fe41868f1280ef013c30491ad0212073c04e80270c1250949ee813e80db19f42a493870ece1d94a25818d0e4e3c62018c1d5009e00c403b804f013a0474013867d00da0c240c4816f08de02dc8c694ff1a62431c0b48ad528a6400419784fb041905a621681fb05ee05a43f1816c816f065c0a394c527ba02da0b7c67d02dd062630a854f1ccd01b6887818900ee1294027865d085a19ec0fd8197032a063ca6293dd024a191c125874900da11bc27791ad020e0aca036c189013a04742f2806c831301dc027809d004e443c8d68107094a065c11093dd08f604fa0b6d5710fce514a0b5d453203505a6a62952319b9057e0cb89ce816f1974216867b03f6504c9e8824b0e0e02dc074413f885a19ec33e80a30c2a51642a78e7b1ff225b46234077809e0274013867d00ed049632e864d09fa084203bd119270e10b433d910f284a063c03b93d122b20c7405b4077a2324e1c32e825f0ece1d940b5847b031a01dc9ce859f0fce153c50540318c12156c33c81990b9e440438681fb1ab213ec0c694b72ae2168428a90b707ca00c205bc4fd03f63ed4a1480b7220653f204ec04f024a46b404e80eb284a04fc0ea82d116cd04fe0278125013a576459e4125a21e05f4a128125027e075458f838716a104fe09295d9284a2cc2092d5d9235a443c002817d01d650940af81d5024a04fa0afd5d9235a443c002817d01d607540928b3282b310541888665073217943d7829f06d218d4802413f8bca15da092c3fd024a2c6c59385e50f5e23ac3b08d81112d049620787af11b61e4204ed359020203f40f281990c12139c04e411fa566221a04ec55b145d013e027811f024a013c04e8a2107762cea092c04f023e02740278125004e46b40ac80eb16962ca41d58b7d0cce10e440f8897113e02fc064900d119e2ddc09f86850d0e1ecc31483cd124a0f6c3a884710916514ca464159804e237c5258a4f14c1049602780271696050c358404f809e409401381591686194421d8793024905660ac8005013a46b4075815f0ca224ec7d283bb1671057e00280271422284c2088989112e21d4865875b270e27943d383ab0be226720acc651009e46b40cc8159075610e444f88cf1f4a13e20acc027163a2d241ff86671f4a41ac480840f11422d0421c839105c504760ea807e809f05a40af809d03aa2c8401383070ca208040dd807f130a176c26188f511ee23ec47c88cd11a620dc48b881b0f26364c027815302b2403c06c8b51032e46345b180eb023a046c03d80c10192204440b8847115a0624848848d1fd903663c980d882d30274217807f0bb61ac404e842f00fe130c48088a1004e5144584415f813a057c0ea8a1882bf027451184c312022284013815e82c75144519415f942a005c507413f833210a483c8b7d01d63e9434386290bb223fc1ed412596c63e9447c881b01c32354586409d813a2ca4070811f83aa2d92070d5d9167650945ac841516fa46b40758005098a22ec44b409d83aa571406686512bb20014a12809d16562d6c5b38401081e41aa04ec651235a571407594252bb2176c04e40d98732540204ec09d0aee2cca04ec0cd028600141fe809d0822))))) (q (q (q (ReplayFast.packedGroup 6 0x1b401394c1029e014c04e85e5169a2dfc260840101122cf40ae8b5a813b185475e4053802e101c017806b0c2a009c50a8a230bca014a044c399062254444e1406b802e00bc0138089168a2c3c203865f0e4e4c1c0354089811219f4393871b0181022600b806d005e009c203865f22e2201c93a929b09a60c6c9c18727011201ac5858b07013a2c5a044c17f169a2d040f88b4880db00bc32f8017011218540368031004e2bcc40385dd09a60c6c32084790f162c0457d85e52982053c3fc8aec8183153c7534089802e201c55e806d802e00bc036804f8842101c32f8807009e4a6c93a84d306361fbc9c7912920761ff2036c017005e00c401387270842101c32f8807253649d49838ec7290a392c38d8089171d01ae38e82291db63ba2027c0a10c2a3edc237854100d900be027802f1651013e027802f00d6041433486510d0623e440d879311aa2c12035c02f004e2c72027c03115de00be013802f002e2d2c2038807009e193ca94831b09a61fbc0a1935f0e761b1490e89f4809f005c4038407004e00c40178aff009e2df458a951b025a08a41d783bf1dc1013e0278a21005f009c018801700d6049401784a70ca2054c334868511ee23ec47c88d3106e206c2f88793027623540dd89631626529487680c50182251a0a9c0270062005c01786510be21e4c57e8aed116a424a017c65115e617c4334868511f6245c2038b09005e4b145a3873b264d0496027812502a619a401389e50be24c2447c881b11aa283a0a9c0271429049602780311419014e507951b00a501ae2f8804f00d6009c5a28017080e19f4403951b0a9e559458740d984520ebc770406b809e005c33e880700d6186418d86610aa23ac2035c8070545014e1148ee6809f005c203804f01b207dc03580530802009c8b883bf16b22c541148677100e26ec955951b1a221d6c1f18b3a809f17c402740d98062553c027406b80a6013c2f885e5002e009c20388072a36392c1148c0080a7013c01385f11695013e00b804f004e014c334867722e2555c40392d706360c944dd92ab0c9e1d6c06c806b0e8e0dc2035c06b18d22fec0928c3880d71e4c5aa806b1621036633480d902fe31245ef8125848a232a035c06b10fe54d2029c04f002e00c40138677084245c4aab8807064a1ffc1c892ab0f4e2bcc0298aff0f261f5c49789171039014e5d78b91178223145ce404f802e013c329802700a619a40928153005e2c5a0a9c6690ca600bc33f88f511023f0c8b883bf16150496334865301b300bc5844053809e00c458080310cca194c0178aec809f036402980170d9e013c5ac8b83013a4c0c59d404f8ca210848b8880725ae4aaca42804f024a2304964404f9662013c5ab40d980a6005c018846116022bfc06c86cf15e9036606c8931119e424c57e4053802e00c401380530d9e2d345a58b41100e20549558b4901f605fa029cba317522e9c3328407100e411c5c4873b0e3a014a09fc0ef028104ee3c9855702a6479a092c793073208c2035c401045201aa083c4130cd22552063c6650bca3ff2036c4f30bc21c82035c39529e5005e035802716862c840368031002e0dbc013830d161a08eca8c406d802e01ac0188af700da2d84329866903ee03ac5b184f7202e26bc41088f507ba105c806888d16a213d44dc85ab0eb616e45b3406d80d6005c0138b0d00da1c742a0812b146102760fb818702b101de0c8816480d701ac00b80770cd203ac20982091f5a23d444b8027013a267c528409d804e55645a3407780620274035c06b0cd2005c075841304123eb444b80272ab22eda035c03115de005c075806b15e210444c4889710ea1e0c57e406b8062009c579893b027e118408386868067028416540178062005c019806b01ca28645908af716c62d840648dba80d700cc00b802702ce01ac03b8b7516920ff49be40778cfa27ba035ca1f00ee2842019c0330062005c50c8af716c603bc1868de68067005c013806b0cd200cc5088b1d01032ae45934033882619a41ff8077143e1a4ca31906b113e2ce432888cf16fa00cc343407787fe104c3348693112e41ac7d6945711bd01ae0188027141a2bf4579893b093604fc3438af108c200ce1268434802f005c035803316422ccc9f68b62806701ac334801700662c8403b808116c21d1c80b88fb122e151a040c24d298d01de00b8b2100d601dc5b086530cd2031a03bc017130a2c840138b43058601ac0198b630d0e23ec47c886d122e206c1268b672b7e2c3403682290e3a0ebc2a0877304f61f6c13b8b5f0ebe020462e86a680d7005c0188af6803f02842a0851e802f00cc035813b002e007c58d80b3164d007e3348693113e233c80b801f166e4fb45ba401f8d26225c7d68fa302fa17642f2801f0ab619dc2fd8077014205a400c81ff024a3f8c130849280ef2cd49f68b6c803f130459e4017827601ac019801f0cd2009c03b8b25163a005c80b40778cd21a4c44f88cf202e2d1c3348693113e233c80b8899113a245c43e886f112e0ffc20981f72b0e18ac2f28b791fc619dc03b8b54803f04ec019801f004e2c7400b824d25522caa00fc03300d604ec3498897113e233c44e8917201a19a42ec85e5049a2dfc7d285fb0c522dc4050846f0a82178427584f309161c5429a87750eb61cec9bf801e82d3028423785412986) (ReplayFast.packedGroup 6 0x14c1d5955d00fd02b60568785002e27ea056c8df075603fa029c03100a6008403f80cd18f22bdcaaa88f511ee403450c8b61015a2d8a066c03100a603e4537802100fe179433e854d1d4a185495488f5201a2bdc5b18b61027e2d7a010c0210036005a029c03101e200c403f85e500a6292407e405381a600c403f80f9020e18a45378af716c6048400b80ef00a610349548fb7065a23d4001900d0199041e018807f0bca03f6aaa88f9103629bc01880171fd21e2c07040f980622862069c03101a603c600d80dd802e29ba069c03100fe1794069955511ea2bdc7d689c927b22cca069c8df15ee2ccc4ad8b62815b07dc33280ef01a6014c27b84f507ba16ac41e4031815a4c0c01840cb91aa1c743ae40ad815a10fc01840ad804e02b2060c71d023902b633e8807279a201c01885230196005c5224031880e201c056800502fe00c400e8033018a0c9429190470cee1cec07880dd1752030460640dd8bce03742f381a3169103c65538ac127da2a0a018c107006103761cd8ba4806302b40028030815b201c21080fd080e0c7c06e80f101f2201c19286770a46047c0568b3c823f03c407c866109a61e2c4038407208e1cec29185e7023e2bc41cd8afc823f179c08f8b1b0d0e23dc437887d26222c1a08fc1f70bce09e420c81a30c563494593884f0762458c200827f10de544c1918298820f03e44038523151903c60188807003a00cc2918a6314d2299c9f68a74806300c440387010cfa15340888f8b1c02041c08a8a0d01e22bf208ac0fb01da287a083c71d160d037620285af223200cc383917125ae443c8d6814d06ee051c00d903b2a16444cab74031900e148c01880dc820b113ca1740dd84561be2044c089067103362d683da8197108407e84070cc2411c0ae87510e96134c3d282c120ae0b6496b402ba35a1ba401540c793261932060d3ed18ad02b62608b00813b055c5b2408ba22a40c4037c06f026901563ab91f8809b00cc2d7801d12ba29ba019c01d0042027453c804d003a0414019809d2aaa23d47d68054809b0074010809d14f200740828033013a01340458ab501ba2b6a026c09d003a0134082955511f2206c40382ff015a29941c885e50e3a1f6c3ec878b0f4e4384269408b813a0074082955511f6245c0458a6515c2299a045c01d0066013418085e5100e0274534877d154219f438e8f1b1e46032c7944033803a00cc04e8a628067013401992d6809b0074006809d14d6007404e8a6f003a008404e895d14f100ce180801d07b100b606280051505008e33484130756501a00fc5e50f5e0ad409d401d802e15ec011831f003a007c57b8017005a2ccc017cb6301ba1d843148142805b103433482fd050210ac11b8115024205845b18b5116c2268c27b899f082e194c47a89af1b224034075817d1455008e00e801f15ee008c5b08b43002e047c0bf877d16c5008e5a18017004605fc2e48454803f007400b802f0a522ccc8d695c501d62d8c0668a0500662d8200ec02d003a041c329804d003e048c35f401f820e005c0268651082619a41fe801f01662df41d5895d0f622dfc0be822e803f070caac889f119e4aa43438b3d003e54ba026c0170ca618ac32784130cd207dc1fe82fd05020454a94823707562d54aac87b10622013444c817d127e0b4c33b91010ea6160a00ec01d0ca600b404580c115f61afc5ba91ad0ec203ac36140c1803a00b4045803315e2118457e812d12ba22745808917003e1bcc57c401d805a031c04583fd018246b488795c5284a03ac0be801c818f00b404583fd018200b41fe95c5284a00cc5bc873d018d0306578831915f900ce18f80328117005c294828105fa045457d823715fa1bec57a402d811619a4060901712022284016817f0efa5144589402d8116104c33480c1202e23d47d6820702fa4034329946d01d6005c2068281005a04945a08bc9169a10ac97689a302c22d243ad84db09ee2502060c01701822d1c092817f024702cc5ba40c1881a19a406d875712c205fc0598b490b922df458982192611022e00b802f15e6049404580c10cca005c0a98afb0246405a0a9c5c915fe4c2457e81a115d9049600b811f85fa10ac0929433131e2b5c3a98a8b19be3f1a00ec0cd003a2dfc4688b3c803b0eac32983fd023e24ac00e889e823f2cc43d785e5023e20e200fc607003d01c61de80708297493c10541438cde442209dc6532125017e2ec805e825b0ff451d412581ae142a082c09d078d03f61f5839c81f306ec1b1405b83f6016a062c31f0305030618f80f8817b052c119408b863e022a04ec1bb09fd02261f9890680db07f44af406b89aa0d62029c66508a1013e402835a8067005c3ab80db0cc210344b08fe9009e5714a1291ad221e244407e81010922063c11081e500660ccc23d809b034a05ac90d81e11af62c2c58783991b1d013e922842d26be5714a12867b0ed240ec401402f8a52001200bc02f0cbe005c029831b1656013c00b802f100e00c403586150cfa15344ac406b809e01ac00b404f802e201c01780310cfa013c2e6406b900e2af2018c053164e014c00b802f00622bbc32e831b100e2cac05e85e502ba068c58d4053805e01ac30a80170cbe0c6c403804f00a619f4072854d12b2377445e8a2280a7005c017806b009e197c40384d30f161774320831b0c2a)) (q (ReplayFast.packedGroup 6 0x19d47da81fb01d244649c280330e0e456489489930d56196c11192df0fd216143d2408180462bbc21680b30cea50fc9568b1f26a60e7c40292df266e351c074861728b2028c0279073091e2c8a011c0b3100a008c0478a670166183496f4023811e299c0598b2b010228440118673251e2ca42ef8555016619cc8308b250cb6102c99b87ef0fda2c9c2a2873b0f1603dc59140818cda020458e80b3020a2c6c2158222820b041c5908105016502060838b210cda0202082d46328060fec1cf8104811f023c590810782f202ca047c107011e2caa083c41301665524a0d8851079e0fec44289b1020b133c58f408f8166201483a8b1f011e19bc59340ff92de354c0e48e0281832f5c2a280c081fb330464d81bd199d03e626f803f090d03c625a88a311c603c207bc4f70caa119428440f58ce64182000c00106f103ce000959881e3000430140e180022d7206ec001170d034e0008b02819b00045d540cb80023142062c00114f5030e0008be0818300045ec40bf80022e4a05ec00117dd02ce0008b2c815f00045b440ad80022dca048c001135102260008b4e810700045c2407b8002289203cc001163101de0008b8080e300045ff405f80022cfa02ec00118b1016e1e589430e4a382202ccd6f037a384a029cd6f111e3af2026c6730d42043434f40398c1619c42744033a5224e9a018c42b24d100be0008e7d1aba38940f981c506f1005600080148047008c0008015215a000420680150ade103432d88050fde1fb43a6935f02ee44a44cd40238002005432d802325be4cdc40285d90c26185c2a1806b1816301c4458c088047000400a8119004500b6000805d0029009e00092df0029008e0008015215a000400a92df0c2e4b7c99b8805009e2ca459187930e36008c2328b2480473d6c4f68f66804316e4738819e803f1fcc14582ac803b19bc061401b80361e3479f8f430f963e6a00dc78b0f8a3cfc7c987d11e89005e0d6805f2632249a006c00102f5001601c8001803600140008027085650cc0068017006200743c292a91202228421c89011142514407a401b800200140138281081210ac01081fb27be3f3c0069433002e00c400e801b003e1d5c02c8569043e08740449386803f009c006801d0f0a2d845a88b63161a1c741d1801e80430004013800d00620074002842b2866005c00d812115ed005e20483bd015e01c418991c927922682000c0170046007400040178046008400b800180020b12010c005004600843c28001005e00b44f3955d076a2e2454c8fe900b61e040af910e805b0004209802c805f1e1446f802f2aa9008601180010062008403f89eb2ab900be48088a102c500b62f2922d1691008e0188001168500160008023000a007401789e7005900be01189e7000a0074062800102fe008c0598ac0800b008c4f3800480570edc7364005800200ac011817f000a00bc24d8afc805f00040158005141900ae000817f004600ac3348027002e2a9c1cb8a02805700040bf802b0f0a041446f402b8f0a008caaa800102fe104433488f51f5a04541044023800205fc0028031005e2bda000c0230196000401589e7006600740269509113e233c34385d914f219ec0fd855b1ab20cbc27d84fd055a06a49c391472ae61c240c6402b804600ac2ff842d0cf600c434388fb11f2245c40d80c0805702b4000c00100a6008c00091ad01d600c42ff8a1901062c32000c0cb00460c7c0188001075600ac00b8439113e233c954807f07aa0f14a68402b92ba1e12000c0cb004600c403b80f901ba1e1495488f910363fa43cb878b0bca10347db87570cf600c446a80012646087c9c38267106500063c28fe90f1600041c8839900622d443c292a911f620dc00d840d1f6e1d5c33e91ad01d634c408d80bf29fa13ec27e802b041a08b412b810e8003179495488f91036235447d883711ea21d401887d70fb61e9c3d787ab0e364e1c3ad8b33288225cc08d82cf00f642ac00040778196008c07c8031004201fc9548a6f11ea40342f2867b0cfa02441cc83af16a246b40cb807701d615345b180cd1666042424a807902822fa2048c031004201fc9548a6f11f2206c32f85e501ba25e4206867b03f60c7c33e80d3166602442a68b6301c22d4405e87af0c9a1f5c3c587f1238a0dfa070c031004201fc33d91ad032e01dc0758109092a073ca22807992e601e45af86150dad034e95488f5201a00c45b180cd92422d82065c0cb076217fc0dd8023063e00c433e8175019a279c04e40cd9c123834a3483c4819700c4065801d14de0eac21c889f119e1a1c00e84968197032c1d580cd0f0a005c24b9540819b2574065c03101961e1406e402b9fd21d5c206842d0cf61da49c3903b00560832065c0310bca4aa447c881b16ca1e4c07040238046279c0188af7004600c42ff8b63005e2ccc343842b11f623e448b881b01962d9c33b80c181822c32065c5ff0d0e23d47d688f91036212c47d8917130a0ec48e189b501ee03cc0a88155102e032c586405387622762011c023003a014c53183ab07fa19a44e087b1113e05f44679309019a00cc330801d0d0e17642fd84a314e219dc2ad8541296e11bc3ca832f1d621f7c34482ac819b007453b40ad803a00c453740538062008c00e8a6e8047014c1fe80ad019a006c00b8a63004603bc53a40cd8062) (q (ReplayFast.packedGroup 6 0x3a22017c0ad0cea196c34e808114e22d7c0178b6f20fa18145a28b710f5e15aa017c0ad0cea196c34f8a71005a2d7c01785230a9500be20783a5005a008c99d889910fa1cac5a2840b196203940178dd081e318343098b6f067a2dc2040c67503f6196cac086af01ee4494405869f006e144404040838cbe020a06fc00500f5036e09080de819f515c03b40c981120ff405740c1817e515c03840bb81760fe204ecfad112e270203ec5f30941016e32d8014805f0a3c0178b6a80a302745a1402f805e286a025c4812712413201bc6910b7900be0648022805315b4078400f802a4cdc02d830105fa043c01b804b00a21d6c09985430a8a1c9c007802913ba18040cd869721ce266a014c0c117e1003e339807d001e45fc86d400f8ce601f414e82a7019e344c0078029084e0e0440140298ce60ee40148697005d033e1e593b5023e0d0407e407d9aae2434155829d07960f2408f8235282a0532030c6971d8d016e0d2933680a319cc02582fd00a2338c7498e8d229204cc09585430a8a06948448d5f1bd63a44030805b09762774747883522b616d4348936b08ad016e060805a80c3338c139827504da38fc73b80cf1ca1014699b82fd00c245648a48037021e045c09981310256150c2a281a52112014403e80db0e3a2fc206dc0610a8615140d282fd229245640999089022e043c01b81310256014403e871d0181033e14e82a706d64b4a060c0c117e61df45c7407d8972278425a8c9b22b61c246b2958d0e66056a028d0891ace37246f98051096e278403e8eb280a342246b38051051e016c2838ebf0556335c1638d57277501f68ad91892b1e1814a6f812480c30bf408b8eab026604c409585430a8a06946b48dcd1bea018425c87271d810186028828f00b6141c76482ab1c8e4eec13282731cb64e84760405b986e322c07d8bbc80ab134488a40538c7647aa025d337009600dc08783010262150c2a280530d2e015402d860508ba048c5cd405b80a6150c34b8545006e043c18086f117350156029868b0a8a150c9cd86910d2e40fc0988133009600dc08782fd0602015424084830de2044c354800704ba355c02d4055a46a40fc2bc8055055e1b8c09d835106a60c4c1e44055821604546e083ca80a7150c2a2903f026204cc01b810f00aa02c40248e5324fe160424286570d56014c3478115057e0fac204864d02e2006428040558a86151481f81310266012c01b810f05fa0c0402a8ff70906121432b86dd0dce018434e928d0c8206cc2cd91d912f6102408d834c80c3121437391490906195c7fb903f0d1e018403e8fb3036501f60db814114b501862c090d1022a370202ac0070092117487981b706ee015437883ca80ab01847e9404b821e07ec33a9337026204ac2a185451fea084c10b903f07de0504212814b1fee002485d855b06fe4a3201bc10f0002036c32c8543006e0aac14e82a7230a38e48fc852d25ca012c3de864b00aa043409b8101085a278a02ac10f000219642a180370556036c296864b053a0c0408f830105fa043c00085430cb2036c01b82ab027e47e471c9135021e0aac00091f901b60bf43de829d0a5a192c03e80cf039900de08780010a8600dc02a411f879201f41e54037805a00da086c12721ee084a01bc10f000200dc89a8142806f047c08780010a86036c17e8301006e19cc09f810d0716109c0a38137124634241e5831300fa407414187b9195e0e3a0a3c301021e047c01b80010a86050c17e813f021a427487d858b1c82092466183cb1b0601f2086c3c9049100de08780010a86196406d82fd0602033c0a386a1021a4184296864505420abc1b5813f006e00fc26e919c828f0bf4087800101b6150c06781470e9e047c0a1868d029b109c23541478b0e455c09b41438a86146a08fc10f0002150c32c80db05fa0c0435686a922921d548c28e3923f20744375847108fa047a0a0c3e528c1047e30f85b904b617bc1e4811f027f2a8453e8a97086e2a7202dc17500b504ee1e5800102760eb4308860b02ea122422e896e82770f2c0009235090212141d6896f0c0a1172092ce2d037a383a091c40927364e2c91a903f27b5047ead8824909ba1c9a058c0b1023e06f40e58e2a823f35940e08d52821f005496f811f021e0bf400a860d0c2e1c9c32d840d005a048c3398805005216ec3f781210556037c6ab8bf517ee2e3c19e8be48247071c00a4121a1ce456c4cd411f804e184c00a411d820a005208dc3770f8d04561fb8328821f00540999336821b18f48cf400f801e4c52084c095013604bc09489670865020633a86c90102149c2a540618cae19cc8c4902f0b721acc3db806d270e06bc03041078ce60fbc1408285133249a2082c5450d7503de33a858c8167196c8d540a3a66e150c000402d805a0052040c41f1e8219d4950812b0d9100b601688052522195c8d6842d0cea07ec9c28801274e1a744c9872d0bf900b6040802d011f4b7c99b85450c3d020621692910cea07ec9b0865b100a1efc96f4023816605e401140338cae1482011c0b3100a2c840408a67076e10e444e891700462bbc074875b22321e9c21680b30cb6088c0199075165617b44ce878b29d21fa2019cb1d164200cc0408a67076e10e444b888100462bbc58f840f078a0c4477d8f47061100ce059880500462bbc21680b32522) (ReplayFast.packedGroup 6 0x6cc69d80c300810036006806d01c62bda006c5a3001a020601381bb011e0052006c01500da009c1db800f0102575c402802320fa2bcc0418afb0e8e04140658915123a206c450800d025a1e9c578804b900a00c2013c015100a005407a804b004d02fe6768ce3023e01e205ed27b0029012e00080df017a005430b87270d221a5c099860d0c26003c0258130817b005434886970c2601aa05dc727028902be07e8db71f1e043c7bf40a5814a36cc6cf81171b6d02960528f6101f23d92052c11b023e3e3a048c0bb0c9902260a38f648097127435a86a9271e012a041c119002901b607195d900d9010699b8805008102061ff802280f704dc6b140799ace04ec6b24077a49e27cc09e405f817a1a5405f8ea6801b03f408a87d8800b005400680af00be034c03d80050112049c4e0405f801a02bc03d8005011201e41d384391136206c44e891700be008c20692c502861cec3c5879301061fc202fc05f014a022202fc01500f6003405783ab00be038403b8439113a49ac0cb80c5052a01e203bc07b001a02bc069820300ed017e00680af014a0224262889d122e225c440900d1f5a0e4c188801500f6103c048805f058610ac0a492e110720d9406e87a70f5a1ea433b88030eb601dc0678771235a1d1439f877301d622dc38e808110ce460a0a4c00d015e029404484c5112e3eb400a807b0996033a02fc357001a005403d80af014a0224262889711020e4c188840f07fe0a3c02f830904fe0524069814d252634841e284cb25c2052c669414d801a02bc04484c5112e22041c983571a460f14265800d015e4b8466a814b833203720a4c1f728c618c44244147822e03fc7bf41459d323a340808ea682871c74477414182f2003202ec05d0202045c784413f9b72045c6d0413b822e357a09cc727013904ae05a812a826f3a9c08d8e8c826304c46af8d6702023582024c09d009223f2098c1311d22041c74e41318226046c745412b8a261402092c03f090a1aa425040f3800e121a072c42701ad038e0bc8014819b110481740c78cf6031a065c0fd0ee90326277809c818f443c0749119235a038c06340c38db23fe2060d08d17a1027604e8e9d1d6603fc74840bf9d1a045c75240bd9d7a3a5c08b8ec6813b027408681171d15027674d81011d1d01c633886a1219e1334a2d402183d24b7c010402f8c7a00ba02eceff021a3bf2010c1dd221e0e4409283bd077e008405080c900f601c406580cd082601742184071824a0efc0578125077a0efc01080a100f6077403880d3019e104c7d680e480e301ec06180bd221e02fc04e80c0804304940799361025602fc00a807b03d201c47f080ef004237ba095c125077e0054079807b26c202bca288127912e3eb406740f3824a0efc00a807f03d2045407980b6819f033c0694125801a02941e1400d802a0032046c4a70119048e253846c805b12fc016411f896e00b208dc4b90059045e25a802c822b17a40164113896600b2087c4b100590436257802c820f12b40164101895600b207fc4a9005903e625d802c80a3014453740e38b8e052206dc6dd01f102ce05980a481af088c05240d1a22a559c00b40b987ca4b72042c17900fd020629e862f0a7101b6182800f0615016e2fb802c80971fbc07187e8808f1cdc3264043810a00b200cc01501be0064013869722be01062a28037805a1c6c7634019802a4b7c01b8019002a037c2a1805b001e103434b868b0fde1fb43a68cdf017219342c2877f215215940a281eb0102000201bc019002a037c2a1805b001e103433880270d2e183430287ef0fda00043a68cdf00da02e401b808110c605cc06b8041056e0fbc6e54019802a016c20692d9002a19cc00c4041801e011c0218040803303fc068804b0f42036c00a80df0a8a150c02d800f081a045437b859902021d343ef8cdf251e19342808009003205c2080c05b002a103496840d1802a037c2a1805b001e10343a986e90fde0ae434781148097016c00a80df0a8a10342a1804b01b60344338810726be0d14080810b805a1c9c1d94107805a1c7c24e83b281a3016c00a80df0a8603fc06d8115020e193434e801501be150c007840d0fbe0af415c80d1068649142804107801e337a080d277015b07b405640ff802a016c20692d10c82036c00a805b0fbe1a7205cc5190a0202e409a40db802a037c34b8107001e337c2a1939b0af61514016811f0c1a036a07ec71b0059037e99b80148087003c06b90410085005e00b84f30059029600a80de803700f40349287222a454c33880a501fa102405380a9027220a40848bf90c8e0af49fa87df0035029634b860d014903f625086a924b9009601680251d2d03ee371909c80bb225c7d6945700b90036006807a81ef119401640f18c0200b2072c89713e102c62db861e815b02c4000408192de06fc07f402f8c861a72016c0ad100a02b4016817916bd00b6056802d073e0eac5a98637168900b605692df085e00b457c8e89005e41d469d8427099e2dc43d3822307f62d149bb941b113629c440d8613257e2dba017c0ad25be00b457c8b5301e20f22016c0ad0cb619d4016808116be00bc9568b53073e039434e80e912f210b48d6944b28b23bea072c805015900be056880514e202b40408b5f076e19d432d869d005e2d4c2129361042a187c83e91192136)))) (q (q (ReplayFast.packedGroup 6 0x3140088029008220041f2805f02ed011e07880a28023004405080468023004404a804780ca01a2008c00d002a4524035810301c200447108041002610ac06286ad004e01bc0348135295e0fcc1f483f7008e16dc2b2406fa03e456c17783f70b8901ae00a87272312013e03480a1009e0092034c04f002a04e2027c015009d0196013801501510186013801500dd014e013800d002a0474045803f814200fa022c127020a410a013c015004e0494022812f024e014cab3807700c1014e0138077024a014a013c027002a1c9c04a809b00a701140978015012202747ca811b1ec5009e00a8065004e02843938045025e0054017cec700a635ba013c12f008a0054085802f02561acc35580e1016a005428b849d00e64d247fc8015025e01140134065817a01943248045025e005403480a1026248e40904069808a04bc00a800d006900fe751803f0202044c6d040658c9a0194022812f002a1c9c05f40658c9a028400a87271a92005407e405382363a5a022c0e1002a0034484924f207e011429286ab020a04ac02981250af219341f583f700ca3312029d233002a0384927800d12121aac09586a9025e014a032c2b901cd014e08280531a52363478e810f00ca3c2a029c10508c6014c6c58ca1021a361c032d02f0b4a01cc09385c521fd014e08280f90226349c0418f09024e1714066404d8eb63c7c3b58f0b021e3632024c119027500fe6dc81071ecd00ee02f806a803f046408a81430099005e00b80a10185005e393801f007e00ec01480ab002d007e01f803b0a96007c09e80d0807f00ec0678727005200341aa801e807700a49c48105026d00d60698f011e3a047c6c64029814204ea013c079004e03e408d8150804f3acc08f8e9080433b0475b80f91ad1007e07f80268037023c093801f0036017c060401f807e023c03480990271006e0478021003600ec0f7809f003e172c8a980fd0e51007e04f87270042027c04780488037049c047801b014e133427280531d3a06ec2d1808f004200fc0ec8029003e1f4c7a6401f8376168c0478021007e07640148193024e006c05387d31c360194779826b006a0c9c771808f0f921f3c7bd8f7d1ef21ba400f4035806a1b2c43088ab024615c43e48f791ef63df43ef87f31eea1dac7bb4065811e07640dd85a3004200fc01487d307065672014cf2f1e6a3cdc0148e1680a7049c047801b014e133401080651cf2023c03884cd00a5019604781270036029c26684e51d39007e3ef801e80a7174c3f987d31eee1f3c3b58f790fbe3dd201fc127011e006c01f813300ca477201fc03f024e023c00d815f004239e201fc0db024e023c00d815f1d3a1f4c06d8127011e006c0af803f1ee6051c70d81d92b5a014c26c8fbb02c1051e093808f0036057c06d8f73007e00840a792f1028e11340b0c7cf1ef1057e01f8069098e029a07fc15f1eae03fc7b6415f804e043408b8f4a827b017c09e40cb822e032a0aecdff022e37f2013cf551ed604047c14005804e0012025c04b00090106020800481030204002400f801e0012038c0710009056e0c28004807300e4002402f805e0012042c08500090486090800480a7014c0024033806600120acd2bb000901360268004806300c400241558fba00120a9c8830009054641a8004829b0fc4002414b899e00120a4c56f0009013e0278004828f13a400241438d32001209fd3b3000904f699a800482774b7c0024137a18a0012099d0eb000904b68678004824f19c400241258d16001208ec605000904663098004822b184400241098c160012082c657000903d630b800481d7201400240e38cea0012070c5430009037e29f800481bb1a8400240d98d3e001206bc69d0009030634d800481431a5c002409b8d2a001204ac691000901de347800480bf196c002403d8cb2001200dc01b001a39a200dc00500364bbc0068e650142003401e401ba2a6001497780a101360254006801b11da1a6c03b805e803700140068cb3025e39c480f84a1052e033c00d8e6f13be0aec06040d381a63bfc08d8d8a81a703e408b8d84819f00649c740cb800a150c0068e71024a3c0c3b58f048147028c00240c58ce60012061d337000902e600280f101fa3acc34b8e7480c7018c00240a98e1201be817800d00d201ba04ec0f9023e3d9a048c13f1b69023e3068004811310b406b406d9e1a0404783402d8ae200b2030c06d1ec601846da40839dfe169478440158a8a0052040c0810d2e020a023c091008d00f6087810d01fe356c73590f91cc5006e25086a9222a04bc034800d007a49bc12080a9003620a4306802f0211020e7ac8f8902023dba040c081028e02240868f5081033d847c781011ee901b6036810f023e3d4a036cda901fe3682030c1071ef901064cd80312291009e40291b4801f051434b809c801b00340208027002a003c07888050ce603f421c889b10361f643ed87a70f1602e43ff400f823a0202006c06101c6003400a800f023231ea007c06101c60034640800d001e01840718c15010201b45dc80150cae009c0dd897d186610ac5f680d7100a313c1e58dbf01b102060408061802a201400a865b00c24ccc00a4061802a182c39380fd00c2005430580fd002a182c9df4041876e009a006c0270b4600340c08015100a196c01381bb00da4b7c0408e310c22) (ReplayFast.packedGroup 5 0x1932006c727006d002e02c8e308013055c53140078276000e008800301ea00240508007005e03d400540078012028400180f5000e35ba004c0f5002d000e0ef8002800f3b1c0898ea28007001c04780f50142445405d808f01ea001400380a103d2046487d80fb1c52445406d814100fe3aa400480030fe6035475540098b5a28f2003c01b000a002400384cd01ea0504013807e800f0024002801b001a00f40108013023207a40928029213a4f748ee8067070a001a014c01b0e4e445401240279d7a3a8c2d38e308027003401e8012804300c4013400d801a002600d80dd023203d40108009006a1c9c014403580aa0372014c0dd01ea0512013c05f0036031406b812d01b24e8c08c80270ff61adc1c693dd213a00a2013c1191ce2009a014c0f50049006e047801b02b2122c3514027804a452484e4021807a007e06280d88027031406b40078026001c24384830d5a143ca4b401781fa3a9a00ac015023a001400b8119022a02ac098807b0142048200bc11501fa005c08a8727003302847534017803e0454092801722221c9c07e8cee802f001408a854a802b0454393401181ea1c9a002c00501850036002854a8017023c08c813f20621aa4079400989ba27ca002c011004e038400a800d000a0024245915300c2022c738801b019e04740238f1e8013002400a80e1000a004487c80490146003405c4009802a002405e800e8013005439380150049001600a8727004e003409a800b000a0024064400b8022009c0708015001a01840458cc90d6626340224009800a014c0084005800a005400680090d521b743718061004202840144009800a009c00681350022038400a8097090a0024005800719be00d402280190b4a1c9c00b4035931a145c9a086b3006a0284393802980523caa01ad5451f7a008200bc0e1015a00140088105002a003402481b101c6035c00b8021804201340574019820a04948514005804e003409a801101c2264c01a803f0032337c062857f000900fe07089930022041423f914915ae03140fe9140806b019400a8727007e0322008c0150e4e003402e8069009e004405080650081004600a804f203e122c034805d01c200442408027001a3c946e98f0100c200d47778f1d0a0e1c24094911500360574793807d01460b2402d8c38809f0054027406980ba005407080171d8d017600a80e100221204006805d002e033c030806c8033038400c809280bb01a400a800d00ba0194036405d802a0034050806500b901a600a800d00d200a43b580a11e0a045c78f4069802a003479580a1010202940658f1e80833e64014cf290ed63cb2008c6ab0d52)) (q (ReplayFast.packedGroup 4 0x4400a866f0055008e00880150cde009c95c401781fa3b1c07e8eb30142005a008c0110402008c0208b39003600c40758df8808310340a440118282010401f801080832dfc020885d16c501060038a74807f042409d403381d600ca008c011027500f60508e0c803f03ac01e800d0027037c00f400f8026003a002c005010d00ee0028084806f080c0074033818a00ca00ec01d001d00d6062812c806303b4007401581de003e0a080051432001400780150275003e51080070ace00c40078001000a17e40078a1d018603ac09d8cff0076054c07b846909c6138426481091ade3b1c7518a230e3a015c0468825211e01d49878a0c806300c4011842d02a900c60078001051e0edc217800501d602240ba89d30049003e007813a804b001407491191c2a3864a25909b2319003e007802480330424008c0fd0e4e0064763400f829a012c06180df00221c9c873800e804b0014012815b085e0c240758e74804b00940628324805f03c407e80b6804b001450c400f801e0092013d00d122600a45b18b330ec2009a014c42b005200b60aa8022805324143ad80eb00c5009e02f900d1226241401180eb29d25732010c3450165006e002811080270edc21c889d113622fc425881b0bf2010c07e81d7005a1f6a008c50f012a049400191110162) (q (ReplayFast.packedGroup 3 0x441d8808916850046002800d0a462bdc0dd808900a205d4012400d80be0034009800e801b001457f83b70376022488c800d01be443c84d8f3a800f03c43938016800b004400a842b000a00dc0164005800a001a00ac005002a001e0038018802b004400a866f1f6200741e883fd073e34b459780e5166100660a08a6e800b080400880190036005400280fd01e200c4a8f4005807e001200cc141004e0044002866f003200bc01c8b6100461d6c2dc8b5120e2214c48b8028800b00ec0dd85ed030200ac0088181002a06ec1008e31000a37e2015c011002a08040158005006337c40508dee805738ac0508e28804f) (ReplayFast.packedGroup 2 0x9d8003003e00040a080050066001a002c0050012002c0448af68017002404480050012102c02f81bb15fe003c075813b029600d400581090365002e1db8e890042002a004c0050376003457f85f902ea2bcc0048e0b007a384a006c1fb001a017c07580c6801b03ac002800d15ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32767 : (runProg 6 (evenMask 217) (s32767,get4 s32767 0) p32767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h56 h60 h64 h78 h80 h84 h103 h120 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R Z3261 u125 125) 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,Z4737,Z724,Z724⟩,⟨(R u29 Z1505 29),(R Z5397 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2262 60),(R (R Z7151 u40 40) u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z151,Z3572,Z151,Z151⟩,⟨(R u93 Z1070 93),Z4923,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,(R Z5726 u103 103),Z1759,Z1759⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7439 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z331,Z3764,Z331,Z331⟩,⟨Z1241,(R (R Z5067 u14 14) u78 78),Z1241,Z1241⟩,⟨(R Z1920 u103 103),Z6350,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2603 113),(R Z7646 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z519,(R (R Z4143 u14 14) u78 78),Z519,Z519⟩,⟨Z1404,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1404,Z1404⟩,⟨Z2171,Z6812,Z2171,Z2171⟩,⟨(R u113 Z2928 113),(R Z7786 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4761 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5515,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2293 u124 124),(R (R Z7294 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z185,Z3619,Z185,Z185⟩,⟨Z1125,(R (R Z4944 u84 84) u103 103),Z1125,Z1125⟩,⟨(R Z1814 u103 103),(R Z5982 u24 24),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2486 u80 80),(R (R Z7459 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z380,Z3847,Z380,Z380⟩,⟨Z1309,(R (R Z5091 u14 14) u78 78),Z1309,Z1309⟩,⟨Z1966,(R Z6449 u24 24),Z1966,Z1966⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7669 u24 24),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z550,(R (R Z4164 u14 14) u78 78),Z550,Z550⟩,⟨Z1421,Z5230,Z1421,Z1421⟩,⟨Z2188,(R Z6847 u64 64),Z2188,Z2188⟩,(R u126 Z2991 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3413,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z933 u84 84),Z4802,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1641,Z5567,Z1641,Z1641⟩,⟨(R u109 Z2318 109),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z250,Z3660,Z250,Z250⟩,⟨Z1147,(R Z4983 u103 103),Z1147,Z1147⟩,⟨Z1845,(R (R Z6174 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u113 Z2518 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z429,(R (R Z3980 u14 14) u78 78),Z429,Z429⟩,⟨Z1347,(R (R Z5115 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2069,Z6630,Z2069,Z2069⟩,⟨Z2744,Z7716,Z2744,Z2744⟩⟩,⟨⟨Z569,Z4232,Z569,Z569⟩,⟨Z1451,Z5278,Z1451,Z1451⟩,⟨Z2224,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2224,Z2224⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,(R Z4876 u103 103),Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z295 u78 78),Z3724,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1182,(R Z5029 u103 103),Z1182,Z1182⟩,⟨Z1861,(R (R Z6306 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2553 113),(R Z7521 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4124 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1370,(R (R Z5139 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u109 Z2121 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2797 56),Z7749,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z601,Z4471,Z601,Z601⟩,⟨(R u29 Z1478 29),(R Z5347 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2246,(R (R Z7053 u16 16) u80 80),Z2246,Z2246⟩,(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3300 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z4744,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),Z5434,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2272,(R (R Z7191 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨Z162,Z3579,Z162,Z162⟩,⟨(R u93 Z1083 93),Z4927,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,Z5738,Z1763,Z1763⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z343,Z3773,Z343,Z343⟩,⟨(R Z1251 u120 120),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z1945 u40 40),Z6374,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2613 113),(R Z7653 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z533,(R (R Z4147 u14 14) u78 78),Z533,Z533⟩,⟨Z1409,(R Z5195 u84 84),Z1409,Z1409⟩,⟨Z2176,(R (R Z6821 u24 24) u40 40),Z2176,Z2176⟩,⟨(R Z2942 u125 125),(R Z7803 u40 40),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3355,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z894,Z4772,Z894,Z894⟩,⟨(R u93 Z1593 93),Z5526,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2299 45),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3637,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1133,Z4954,Z1133,Z1133⟩,⟨Z1820,(R Z5998 u40 40),Z1820,Z1820⟩,⟨(R u113 Z2506 113),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z386,Z3858,Z386,Z386⟩,⟨Z1322,(R (R Z5095 u14 14) u78 78),Z1322,Z1322⟩,⟨Z1972,(R Z6470 u24 24),Z1972,Z1972⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7677 u24 24) u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z556,(R (R Z4169 u14 14) u78 78),Z556,Z556⟩,⟨Z1425,Z5241,Z1425,Z1425⟩,⟨Z2199,(R Z6855 u64 64),Z2199,Z2199⟩,(R u60 Z3003 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z4816,Z958,Z958⟩,⟨Z1654,Z5589,Z1654,Z1654⟩,⟨(R u109 Z2324 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z263,Z3680,Z263,Z263⟩,⟨Z1167,Z4997,Z1167,Z1167⟩,⟨Z1849,Z6210,Z1849,Z1849⟩,⟨(R u49 Z2524 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4028,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1353,Z1353⟩,⟨(R Z2078 u103 103),(R Z6670 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2759 u62 62),Z7730,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z579,(R Z4275 u84 84),Z579,Z579⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5287 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2232,(R (R Z6940 u16 16) u80 80),Z2232,Z2232⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,(R (R Z4907 u14 14) u78 78),Z997,Z997⟩,⟨Z1730,Z5673,Z1730,Z1730⟩,⟨(R u45 Z2386 45),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3735,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1187,Z5037,Z1187,Z1187⟩,⟨Z1865,(R (R (R Z6318 u16 16) u40 40) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2557 113),(R Z7556 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z499,(R (R (R Z4128 u14 14) u78 78) u84 84),Z499,Z499⟩,⟨Z1383,(R (R Z5143 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2144,(R (R Z6789 u16 16) u80 80),Z2144,Z2144⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7767 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z611,(R Z4523 u103 103),Z611,Z611⟩,⟨(R u93 Z1486 93),(R Z5364 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2250 60),(R (R Z7071 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),(R (R Z4753 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),Z5445,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2279,(R (R Z7200 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨Z166,Z3595,Z166,Z166⟩,⟨Z1102,Z4931,Z1102,Z1102⟩,⟨Z1788,(R Z5791 u103 103),Z1788,Z1788⟩,⟨Z2472,(R (R Z7447 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R Z350 u103 103),Z3823,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1255 29),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1953,(R Z6399 u64 64),Z1953,Z1953⟩,⟨(R u113 Z2617 113),(R (R Z7661 u24 24) u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z541,(R (R Z4154 u14 14) u78 78),Z541,Z541⟩,⟨Z1413,(R Z5199 u84 84),Z1413,Z1413⟩,⟨Z2180,Z6830,Z2180,Z2180⟩,⟨(R u60 Z2961 60),Z7820,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R Z4784 u84 84),Z908,Z908⟩,⟨(R (R Z1627 u16 16) u24 24),Z5535,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2304 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3644,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,Z4967,Z1137,Z1137⟩,⟨Z1827,(R Z6026 u64 64),Z1827,Z1827⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z395,Z3863,Z395,Z395⟩,⟨Z1330,(R (R Z5103 u14 14) u78 78),Z1330,Z1330⟩,⟨Z1976,Z6534,Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z7691,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z560,(R Z4190 u84 84),Z560,Z560⟩,⟨(R u60 Z1429 60),Z5253,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2211,Z6863,Z2211,Z2211⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,Z4842,Z979,Z979⟩,⟨(R Z1658 u80 80),Z5603,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u45 Z2330 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z276,Z3688,Z276,Z276⟩,⟨(R Z1172 u24 24),Z5006,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1853,Z6238,Z1853,Z1853⟩,⟨(R u49 Z2529 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z462,Z4070,Z462,Z462⟩,⟨Z1357,(R (R Z5127 u14 14) u78 78),Z1357,Z1357⟩,⟨(R Z2082 u120 120),(R Z6763 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z2777 126),Z7736,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4328,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1470 29),(R Z5313 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2238,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2238,Z2238⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,(R (R Z4911 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1750,Z5693,Z1750,Z1750⟩,⟨(R u109 Z2409 109),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z310,Z3741,Z310,Z310⟩,⟨Z1196,(R (R Z5059 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1869,(R (R Z6330 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u49 Z2577 49),Z7582,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4133 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1391,(R (R Z5151 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2156,Z6793,Z2156,Z2156⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R Z7775 u40 40) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z615,(R Z4558 u103 103),Z615,Z615⟩,⟨(R u93 Z1491 93),(R Z5373 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2254 60),(R (R Z7075 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3328,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z776,(R (R Z4757 u14 14) u78 78),Z776,Z776⟩,⟨(R u29 Z1567 29),Z5467,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2289 u124 124),(R Z7247 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z176,Z3615,Z176,Z176⟩,⟨(R Z1117 u24 24),(R Z4939 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1800,Z5838,Z1800,Z1800⟩,⟨Z2482,(R (R (R Z7453 u16 16) u40 40) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z354,Z3830,Z354,Z354⟩,⟨(R u93 Z1292 93),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1960,(R Z6418 u40 40),Z1960,Z1960⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7665 u24 24) u40 40),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z545,(R (R (R Z4159 u14 14) u78 78) u103 103),Z545,Z545⟩,⟨(R u60 Z1417 60),Z5222,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2184,(R Z6840 u40 40),Z2184,Z2184⟩,⟨(R u126 Z2979 126),(R Z7836 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3397,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z929,(R Z4789 u84 84),Z929,Z929⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5552,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2313 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1143,Z4973,Z1143,Z1143⟩,⟨Z1834,(R (R Z6110 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2514 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3875,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1341,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1341,Z1341⟩,⟨(R Z2000 u40 40),(R Z6567 u64 64),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R Z2731 u125 125),(R Z7704 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z564,Z4211,Z564,Z564⟩,⟨(R u60 Z1433 60),Z5262,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2219,(R Z6873 u64 64),Z2219,Z2219⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z983 u84 84),Z4852,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2357 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z286,Z3718,Z286,Z286⟩,⟨Z1178,Z5016,Z1178,Z1178⟩,⟨Z1857,(R Z6291 u64 64),Z1857,Z1857⟩,⟨(R u113 Z2549 113),Z7495,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z479,(R Z4092 u103 103),Z479,Z479⟩,⟨Z1362,(R (R Z5131 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u45 Z2096 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2783 u120 120),(R Z7743 u40 40),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z593,(R Z4392 u103 103),Z593,Z593⟩,⟨(R u29 Z1474 29),(R Z5335 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,(R Z7008 u64 64),Z2242,Z2242⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨Z141,Z3542,Z141,Z141⟩,⟨(R Z1014 u24 24),(R (R Z4915 u14 14) u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1755,Z5718,Z1755,Z1755⟩,⟨(R u109 Z2421 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z319,Z3760,Z319,Z319⟩,⟨Z1200,(R (R Z5063 u14 14) u78 78),Z1200,Z1200⟩,⟨(R u45 Z1885 45),(R (R Z6342 u16 16) u80 80),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2588 49),(R Z7637 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4138 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1400,(R (R Z5159 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2164,(R Z6805 u64 64),Z2164,Z2164⟩,⟨(R u49 Z2902 49),Z7779,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4632 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5377 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2258 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R Z3263 u125 125) 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z745 u16 16),Z4738,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5398 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2264,(R (R Z7173 u16 16) u80 80),Z2264,Z2264⟩⟩,⟨⟨Z158,Z3574,Z158,Z158⟩,⟨(R u93 Z1076 93),Z4924,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,(R Z5727 u103 103),Z1760,Z1760⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7440 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z332,Z3765,Z332,Z332⟩,⟨(R Z1248 u84 84),(R (R Z5068 u14 14) u78 78),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1924,Z6358,Z1924,Z1924⟩,⟨(R u113 Z2604 113),(R Z7647 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z522,(R (R Z4144 u14 14) u78 78),Z522,Z522⟩,⟨Z1406,(R (R Z5172 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2173,(R Z6818 u24 24),Z2173,Z2173⟩,⟨(R u113 Z2933 113),(R Z7797 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4762 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2294 u124 124),(R (R (R Z7295 u16 16) u24 24) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z188 u84 84),Z3620,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1128,(R Z4946 u84 84),Z1128,Z1128⟩,⟨Z1815,Z5986,Z1815,Z1815⟩,⟨(R Z2487 u80 80),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z382,Z3850,Z382,Z382⟩,⟨Z1315,(R (R Z5092 u14 14) u78 78),Z1315,Z1315⟩,⟨Z1967,(R Z6451 u24 24),Z1967,Z1967⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7672 u24 24) u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z551,(R (R Z4165 u14 14) u78 78),Z551,Z551⟩,⟨(R u60 Z1422 60),Z5238,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2189,(R Z6848 u40 40),Z2189,Z2189⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R Z4805 u103 103),Z936,Z936⟩,⟨Z1643,Z5572,Z1643,Z1643⟩,⟨(R u109 Z2319 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z251,Z3672,Z251,Z251⟩,⟨Z1148,Z4985,Z1148,Z1148⟩,⟨Z1846,Z6178,Z1846,Z1846⟩,⟨(R u113 Z2519 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3988 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,(R (R Z5116 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2071,(R Z6651 u64 64),Z2071,Z2071⟩,⟨(R u56 Z2746 56),Z7720,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z573,Z4236,Z573,Z573⟩,⟨(R (R Z1461 u84 84) u124 124),Z5279,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2225,(R (R Z6935 u16 16) u80 80),Z2225,Z2225⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,(R (R Z4904 u14 14) u78 78),Z991,Z991⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨Z2382,(R (R (R Z7424 u16 16) u24 24) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z296,Z3726,Z296,Z296⟩,⟨Z1183,(R Z5030 u103 103),Z1183,Z1183⟩,⟨Z1862,(R (R Z6310 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2554 113),Z7532,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z488,(R (R (R Z4125 u14 14) u78 78) u84 84),Z488,Z488⟩,⟨Z1380,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2122 109),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2813 u63 63),(R Z7753 u64 64),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z605,Z4496,Z605,Z605⟩,⟨(R u29 Z1483 29),(R Z5352 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2247,(R (R Z7068 u16 16) u80 80),Z2247,Z2247⟩,(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3306 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z750,Z4745,Z750,Z750⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5436,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2273,(R (R (R Z7194 u16 16) u40 40) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z163,Z3589,Z163,Z163⟩,⟨(R u93 Z1088 93),Z4928,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1765,(R Z5753 u103 103),Z1765,Z1765⟩,⟨Z2466,(R (R Z7444 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z347,Z3774,Z347,Z347⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R Z5076 u14 14) u78 78) u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R Z1946 u40 40),Z6378,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2614 113),(R Z7654 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z534,(R (R Z4148 u14 14) u78 78),Z534,Z534⟩,⟨Z1410,(R Z5196 u84 84),Z1410,Z1410⟩,⟨Z2177,(R Z6822 u24 24),Z2177,Z2177⟩,⟨Z2946,(R (R Z7807 u40 40) u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z905,Z4773,Z905,Z905⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5527,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2300 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3639,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1134,Z4955,Z1134,Z1134⟩,⟨Z1821,Z6002,Z1821,Z1821⟩,⟨(R u113 Z2507 113),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z389,Z3860,Z389,Z389⟩,⟨Z1327,(R (R Z5096 u14 14) u78 78),Z1327,Z1327⟩,⟨Z1973,(R Z6502 u40 40),Z1973,Z1973⟩,⟨(R u49 Z2682 49),(R (R Z7681 u24 24) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z557,(R (R Z4170 u14 14) u78 78),Z557,Z557⟩,⟨(R u60 Z1426 60),Z5242,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2204,(R Z6856 u40 40),Z2204,Z2204⟩,(R u60 Z3007 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z959,Z4831,Z959,Z959⟩,⟨(R Z1655 u80 80),Z5593,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2326 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3683,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1169 u24 24),Z5003,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1850,(R Z6229 u64 64),Z1850,Z1850⟩,⟨(R u49 Z2525 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4050 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1354,(R (R Z5120 u14 14) u78 78),Z1354,Z1354⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6671 u64 64),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u126 Z2768 126),(R Z7733 u40 40),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z580,(R (R Z4284 u84 84) u103 103),Z580,Z580⟩,⟨(R (R Z1465 u84 84) u124 124),Z5292,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2235,(R (R Z6941 u16 16) u80 80),Z2235,Z2235⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z998,(R (R Z4908 u14 14) u78 78),Z998,Z998⟩,⟨Z1735,Z5675,Z1735,Z1735⟩,⟨(R u45 Z2393 45),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z300,Z3737,Z300,Z300⟩,⟨Z1190,Z5042,Z1190,Z1190⟩,⟨Z1866,(R (R (R Z6319 u16 16) u40 40) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2558 113),(R Z7567 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z500,(R (R Z4130 u14 14) u78 78),Z500,Z500⟩,⟨Z1388,(R (R Z5148 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2150,(R (R Z6790 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u56 Z2841 56),(R Z7769 u40 40),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z612 u80 80),Z4527,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2251,(R (R Z7072 u16 16) u80 80),Z2251,Z2251⟩,(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),(R (R Z4754 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5456 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2281,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2281,Z2281⟩⟩,⟨⟨Z167,Z3596,Z167,Z167⟩,⟨Z1105,Z4932,Z1105,Z1105⟩,⟨Z1789,Z5796,Z1789,Z1789⟩,⟨Z2473,(R (R Z7449 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R Z351 u103 103),Z3826,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1954,Z6406,Z1954,Z1954⟩,⟨Z2626,(R (R Z7662 u24 24) u40 40),Z2626,Z2626⟩⟩,⟨⟨Z542,(R (R Z4155 u14 14) u78 78),Z542,Z542⟩,⟨Z1414,(R Z5203 u84 84),Z1414,Z1414⟩,⟨Z2181,Z6833,Z2181,Z2181⟩,⟨(R u60 Z2962 60),Z7821,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z4786 u84 84),Z926,Z926⟩,⟨(R (R Z1628 u24 24) u64 64),Z5536,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2306 45),(R Z7352 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3645,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,Z4968,Z1139,Z1139⟩,⟨Z1828,(R (R Z6042 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2511 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z398,Z3864,Z398,Z398⟩,⟨Z1333,(R (R Z5104 u14 14) u78 78),Z1333,Z1333⟩,⟨Z1996,(R Z6538 u40 40),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R Z7696 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z561,(R Z4192 u84 84),Z561,Z561⟩,⟨Z1430,Z5259,Z1430,Z1430⟩,⟨Z2212,Z6864,Z2212,Z2212⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,Z4849,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5611,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2331 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z277,Z3708,Z277,Z277⟩,⟨(R Z1173 u24 24),Z5007,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1854,(R Z6245 u24 24),Z1854,Z1854⟩,⟨(R u49 Z2530 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z469,Z4074,Z469,Z469⟩,⟨Z1358,(R (R Z5128 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2083,(R (R Z6764 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u126 Z2778 126),(R Z7740 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4336,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1471 29),(R Z5318 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2239,(R Z6976 u24 24),Z2239,Z2239⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3534,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,(R (R Z4912 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1751,Z5711,Z1751,Z1751⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,⟨Z1197,(R (R Z5060 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1870,(R (R Z6334 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u49 Z2578 49),Z7598,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4134 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1394,(R (R Z5152 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2157,Z6795,Z2157,Z2157⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),Z7776,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4560 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2255,(R (R Z7076 u16 16) u80 80),Z2255,Z2255⟩,(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3333,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4758 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5509,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2290,Z7258,Z2290,Z2290⟩⟩,⟨⟨Z178,Z3616,Z178,Z178⟩,⟨(R Z1119 u24 24),(R Z4940 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1811,(R (R Z5970 u16 16) u80 80),Z1811,Z1811⟩,⟨(R Z2483 u80 80),(R (R Z7454 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3831,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1293 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1961,Z6422,Z1961,Z1961⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R Z7666 u24 24) u40 40) u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z546,(R (R (R Z4160 u14 14) u78 78) u103 103),Z546,Z546⟩,⟨Z1418,Z5224,Z1418,Z1418⟩,⟨Z2185,Z6841,Z2185,Z2185⟩,⟨Z2982,Z7840,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z930 u84 84),(R Z4793 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5554,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2314 109),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3652,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1144,Z4974,Z1144,Z1144⟩,⟨Z1838,Z6114,Z1838,Z1838⟩,⟨(R u113 Z2515 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3881,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1342,(R (R Z5108 u14 14) u78 78),Z1342,Z1342⟩,⟨(R Z2001 u40 40),Z6578,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2734,(R (R Z7711 u40 40) u64 64),Z2734,Z2734⟩⟩,⟨⟨Z565,Z4216,Z565,Z565⟩,⟨Z1440,Z5263,Z1440,Z1440⟩,⟨Z2220,(R (R Z6886 u16 16) u80 80),Z2220,Z2220⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z984 u84 84),(R Z4860 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5638,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7419 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z289,Z3719,Z289,Z289⟩,⟨Z1179,(R Z5021 u103 103),Z1179,Z1179⟩,⟨Z1858,(R (R Z6294 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R Z7506 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z480 u14 14),Z4100,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1365,(R (R Z5132 u14 14) u78 78),Z1365,Z1365⟩,⟨(R u109 Z2110 109),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2787,(R Z7745 u40 40),Z2787,Z2787⟩⟩,⟨⟨Z594,Z4422,Z594,Z594⟩,⟨(R u29 Z1475 29),(R Z5341 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2243,(R Z7009 u40 40),Z2243,Z2243⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨Z146,Z3543,Z146,Z146⟩,⟨(R Z1015 u24 24),(R (R Z4916 u14 14) u78 78),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1756,Z5719,Z1756,Z1756⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z320,Z3761,Z320,Z320⟩,⟨Z1229,(R (R Z5064 u14 14) u78 78),Z1229,Z1229⟩,⟨(R u109 Z1905 109),(R (R Z6343 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),(R (R Z7642 u24 24) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4139 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1401,(R (R Z5160 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2165,(R Z6806 u24 24),Z2165,Z2165⟩,⟨Z2916,Z7780,Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4733 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,(R Z5383 u84 84),Z1500,Z1500⟩,⟨(R u60 Z2259 60),Z7084,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u126 Z3293 126) 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z4740,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5403 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2269,(R Z7187 u64 64),Z2269,Z2269⟩⟩,⟨⟨Z159,Z3575,Z159,Z159⟩,⟨(R u93 Z1077 93),Z4925,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,Z5732,Z1761,Z1761⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7441 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z334,Z3767,Z334,Z334⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z5073 u14 14) u78 78) u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1931,Z6362,Z1931,Z1931⟩,⟨(R u113 Z2605 113),(R Z7648 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z524,(R (R Z4145 u14 14) u78 78),Z524,Z524⟩,⟨Z1407,(R (R Z5173 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2174,(R Z6819 u24 24),Z2174,Z2174⟩,⟨(R u113 Z2934 113),(R Z7798 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4763 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5521,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2297 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z189,Z3632,Z189,Z189⟩,⟨Z1131,(R Z4947 u84 84),Z1131,Z1131⟩,⟨(R Z1817 u103 103),Z5990,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2495 49),(R (R (R Z7461 u16 16) u40 40) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z383,Z3854,Z383,Z383⟩,⟨Z1318,(R (R Z5093 u14 14) u78 78),Z1318,Z1318⟩,⟨Z1969,(R Z6458 u24 24),Z1969,Z1969⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7673 u24 24),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z554,(R (R Z4167 u14 14) u78 78),Z554,Z554⟩,⟨(R u60 Z1423 60),(R Z5239 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2197,Z6849,Z2197,Z2197⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3422,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,Z4814,Z941,Z941⟩,⟨Z1650,Z5587,Z1650,Z1650⟩,⟨(R u109 Z2321 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z259,Z3674,Z259,Z259⟩,⟨Z1165,Z4986,Z1165,Z1165⟩,⟨Z1847,Z6182,Z1847,Z1847⟩,⟨(R u113 Z2521 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4012,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R (R Z5117 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2074,Z6658,Z2074,Z2074⟩,⟨(R u56 Z2747 56),Z7721,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z574,(R Z4258 u84 84),Z574,Z574⟩,⟨(R Z1462 u124 124),Z5280,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2229,(R (R (R Z6938 u16 16) u40 40) u80 80),Z2229,Z2229⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,(R (R (R Z4905 u14 14) u78 78) u84 84),Z992,Z992⟩,⟨Z1723,Z5657,Z1723,Z1723⟩,⟨(R u45 Z2383 45),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3729,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1184,(R Z5031 u103 103),Z1184,Z1184⟩,⟨Z1863,(R (R Z6314 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2555 113),Z7546,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z489,(R (R (R Z4126 u14 14) u78 78) u84 84),Z489,Z489⟩,⟨Z1381,(R (R Z5141 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2133,(R (R Z6786 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u127 Z2828 127),Z7754,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z606,Z4515,Z606,Z606⟩,⟨(R u93 Z1484 93),(R Z5353 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2248 60),(R (R Z7069 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z767,(R (R Z4751 u14 14) u78 78),Z767,Z767⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5437,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2275,(R (R Z7195 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z164,Z3591,Z164,Z164⟩,⟨Z1091,(R Z4929 u103 103),Z1091,Z1091⟩,⟨Z1770,Z5769,Z1770,Z1770⟩,⟨Z2467,(R (R (R Z7445 u16 16) u40 40) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R Z348 u103 103),Z3813,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z5077 u14 14) u78 78) u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R Z1948 u40 40),Z6386,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2615 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z536,(R (R Z4151 u14 14) u78 78),Z536,Z536⟩,⟨Z1411,(R Z5197 u84 84),Z1411,Z1411⟩,⟨Z2178,(R Z6823 u24 24),Z2178,Z2178⟩,⟨(R u60 Z2949 60),(R (R Z7814 u40 40) u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z4774,Z906,Z906⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5533,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2301 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3641,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1135,Z4957,Z1135,Z1135⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨(R u113 Z2508 113),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,⟨Z1328,(R (R Z5097 u14 14) u78 78),Z1328,Z1328⟩,⟨Z1974,Z6510,Z1974,Z1974⟩,⟨(R u113 Z2708 113),(R (R Z7684 u24 24) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z558,(R (R Z4171 u14 14) u78 78),Z558,Z558⟩,⟨Z1427,Z5247,Z1427,Z1427⟩,⟨Z2209,(R Z6857 u40 40),Z2209,Z2209⟩,(R u60 Z3008 60)⟩⟩,⟨⟨⟨Z87,Z3460,Z87,Z87⟩,⟨Z960,Z4838,Z960,Z960⟩,⟨(R Z1656 u80 80),Z5598,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z7411 u16 16) u24 24) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z269 u14 14),Z3684,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1170 u24 24),(R Z5004 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1851,(R Z6231 u64 64),Z1851,Z1851⟩,⟨(R u49 Z2526 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z455,(R (R Z4051 u14 14) u78 78),Z455,Z455⟩,⟨Z1355,(R (R Z5121 u14 14) u78 78),Z1355,Z1355⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6733 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u126 Z2769 126),Z7734,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z581,(R Z4294 u84 84),Z581,Z581⟩,⟨(R u29 Z1468 29),Z5293,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2236,(R (R Z6942 u16 16) u80 80),Z2236,Z2236⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,(R (R Z4909 u14 14) u78 78),Z999,Z999⟩,⟨Z1736,(R Z5681 u103 103),Z1736,Z1736⟩,⟨(R u45 Z2395 45),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z308,Z3738,Z308,Z308⟩,⟨Z1193,(R (R (R Z5057 u14 14) u78 78) u84 84),Z1193,Z1193⟩,⟨Z1867,(R (R Z6322 u16 16) u80 80),Z1867,Z1867⟩,⟨Z2574,(R (R Z7570 u24 24) u40 40),Z2574,Z2574⟩⟩,⟨⟨Z501,(R (R Z4131 u14 14) u78 78),Z501,Z501⟩,⟨Z1389,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1389,Z1389⟩,⟨Z2151,(R (R Z6791 u16 16) u80 80),Z2151,Z2151⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7770 u40 40),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4531,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5367 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2252 60),(R (R Z7073 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),(R (R Z4755 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),Z5458,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2283,(R (R Z7237 u24 24) u64 64),Z2283,Z2283⟩⟩,⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z1114,(R Z4937 u84 84),Z1114,Z1114⟩,⟨Z1791,(R Z5818 u103 103),Z1791,Z1791⟩,⟨Z2475,(R (R Z7451 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R Z352 u103 103),Z3828,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1956,Z6410,Z1956,Z1956⟩,⟨Z2628,(R (R Z7663 u24 24) u40 40),Z2628,Z2628⟩⟩,⟨⟨Z543,(R (R Z4156 u14 14) u78 78),Z543,Z543⟩,⟨Z1415,Z5211,Z1415,Z1415⟩,⟨Z2182,(R Z6838 u64 64),Z2182,Z2182⟩,⟨(R Z2971 u62 62),(R Z7822 u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3393,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R Z4787 u84 84),Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),Z5537,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2307 45),(R (R Z7376 u40 40) u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,Z4970,Z1140,Z1140⟩,⟨Z1832,(R Z6054 u24 24),Z1832,Z1832⟩,⟨(R u113 Z2512 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3866,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1335,(R (R Z5105 u14 14) u78 78),Z1335,Z1335⟩,⟨(R Z1998 u40 40),Z6542,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2720 113),Z7698,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z562,Z4196,Z562,Z562⟩,⟨(R u60 Z1431 60),(R Z5260 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2217,(R Z6868 u64 64),Z2217,Z2217⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z981,Z4850,Z981,Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5620,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2334 45),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z283,Z3710,Z283,Z283⟩,⟨Z1175,Z5014,Z1175,Z1175⟩,⟨Z1855,(R Z6247 u24 24),Z1855,Z1855⟩,⟨(R u49 Z2531 49),Z7490,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z473,Z4078,Z473,Z473⟩,⟨Z1359,(R (R Z5129 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R Z6778 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2779,(R Z7741 u40 40),Z2779,Z2779⟩⟩,⟨⟨(R Z590 u16 16),Z4377,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1472 29),(R Z5329 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2240,(R (R Z6981 u24 24) u64 64),Z2240,Z2240⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,(R (R (R Z4913 u14 14) u78 78) u103 103),Z1009,Z1009⟩,⟨Z1753,Z5712,Z1753,Z1753⟩,⟨(R u109 Z2412 109),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z316,Z3758,Z316,Z316⟩,⟨Z1198,(R (R Z5061 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1871,(R (R Z6338 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u49 Z2579 49),(R (R Z7611 u40 40) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4135 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1395,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1395,Z1395⟩,⟨Z2158,Z6799,Z2158,Z2158⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),Z7777,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4568,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5375 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2256 60),(R (R Z7078 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3335,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4759 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5510,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2291 u124 124),(R (R Z7271 u40 40) u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z180,Z3617,Z180,Z180⟩,⟨Z1122,(R Z4941 u84 84),Z1122,Z1122⟩,⟨(R Z1812 u103 103),Z5974,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2484 u80 80),(R (R Z7455 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3832,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1304,(R (R Z5089 u14 14) u78 78),Z1304,Z1304⟩,⟨Z1962,Z6426,Z1962,Z1962⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7667 u24 24),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z547,(R (R Z4162 u14 14) u78 78),Z547,Z547⟩,⟨Z1419,Z5226,Z1419,Z1419⟩,⟨Z2186,Z6842,Z2186,Z2186⟩,(R u126 Z2989 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3410,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z931 u84 84),(R Z4794 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1637,(R Z5560 u103 103),Z1637,Z1637⟩,⟨(R u109 Z2315 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z244,Z3654,Z244,Z244⟩,⟨Z1145,Z4979,Z1145,Z1145⟩,⟨(R Z1839 u40 40),(R Z6122 u24 24),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2516 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z3978 u14 14) u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1343,(R (R Z5109 u14 14) u78 78),Z1343,Z1343⟩,⟨(R Z2002 u40 40),(R Z6599 u64 64),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u56 Z2737 56),Z7712,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z567,(R Z4224 u103 103),Z567,Z567⟩,⟨Z1442,Z5268,Z1442,Z1442⟩,⟨Z2222,(R Z6916 u64 64),Z2222,Z2222⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z985 u84 84),Z4861,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5653,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2360 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z292,Z3721,Z292,Z292⟩,⟨Z1180,Z5022,Z1180,Z1180⟩,⟨Z1859,(R (R Z6298 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4122 u14 14) u78 78),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1368,(R (R Z5133 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u109 Z2115 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2790 56),(R (R Z7747 u40 40) u64 64),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z599,Z4426,Z599,Z599⟩,⟨(R u29 Z1476 29),(R Z5342 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2244,(R (R Z7015 u40 40) u64 64),Z2244,Z2244⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨Z147,Z3564,Z147,Z147⟩,⟨Z1042,(R Z4921 u84 84),Z1042,Z1042⟩,⟨Z1757,Z5720,Z1757,Z1757⟩,⟨Z2435,(R (R Z7437 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z328,Z3762,Z328,Z328⟩,⟨Z1230,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1230,Z1230⟩,⟨(R u109 Z1906 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),(R Z7643 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,(R (R Z4140 u14 14) u78 78),Z512,Z512⟩,⟨Z1402,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1402,Z1402⟩,⟨Z2166,Z6807,Z2166,Z2166⟩,⟨(R u113 Z2921 113),(R Z7781 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4734,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5385 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2260,(R Z7108 u24 24),Z2260,Z2260⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u126 Z3294 126) 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),(R Z4743 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5433,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2270,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2270,Z2270⟩⟩,⟨⟨Z161,Z3578,Z161,Z161⟩,⟨(R u93 Z1082 93),Z4926,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,Z5733,Z1762,Z1762⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7442 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z340,Z3771,Z340,Z340⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R (R Z5074 u14 14) u78 78) u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1943,Z6366,Z1943,Z1943⟩,⟨(R u113 Z2612 113),(R (R Z7651 u24 24) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z531,(R (R Z4146 u14 14) u78 78),Z531,Z531⟩,⟨Z1408,(R (R Z5178 u14 14) u78 78),Z1408,Z1408⟩,⟨Z2175,(R Z6820 u24 24),Z2175,Z2175⟩,⟨(R u113 Z2939 113),(R (R Z7802 u40 40) u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,(R Z4768 u84 84),Z883,Z883⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5523,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2298 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3633,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1132,Z4953,Z1132,Z1132⟩,⟨Z1818,Z5994,Z1818,Z1818⟩,⟨(R u49 Z2505 49),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z385,Z3855,Z385,Z385⟩,⟨Z1321,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1321,Z1321⟩,⟨Z1971,(R Z6466 u24 24),Z1971,Z1971⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7674 u24 24),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z555,(R (R Z4168 u14 14) u78 78),Z555,Z555⟩,⟨Z1424,Z5240,Z1424,Z1424⟩,⟨Z2198,Z6850,Z2198,Z2198⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3424,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z957,Z4815,Z957,Z957⟩,⟨(R Z1653 u80 80),Z5588,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2322 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z260,Z3679,Z260,Z260⟩,⟨Z1166,Z4991,Z1166,Z1166⟩,⟨Z1848,(R Z6186 u24 24),Z1848,Z1848⟩,⟨Z2522,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),(R Z4020 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,(R (R Z5118 u14 14) u78 78),Z1350,Z1350⟩,⟨(R (R Z2077 u103 103) u120 120),Z6666,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2750 56),(R Z7722 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z575,(R Z4260 u84 84),Z575,Z575⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5286 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2231,(R (R Z6939 u16 16) u80 80),Z2231,Z2231⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,(R (R Z4906 u14 14) u78 78),Z993,Z993⟩,⟨Z1729,Z5658,Z1729,Z1729⟩,⟨(R u45 Z2384 45),(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3733,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1186,Z5036,Z1186,Z1186⟩,⟨Z1864,(R (R (R Z6317 u16 16) u40 40) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2556 113),(R Z7551 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z495,(R (R (R Z4127 u14 14) u78 78) u84 84),Z495,Z495⟩,⟨Z1382,(R (R Z5142 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2136,(R (R Z6787 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u127 Z2831 127),(R Z7758 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z607,Z4520,Z607,Z607⟩,⟨(R u93 Z1485 93),(R Z5358 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2249,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2249,Z2249⟩,(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z768,(R (R (R Z4752 u14 14) u78 78) u84 84),Z768,Z768⟩,⟨(R u29 Z1554 29),Z5443,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2277,(R (R Z7196 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z165,Z3594,Z165,Z165⟩,⟨Z1095,Z4930,Z1095,Z1095⟩,⟨Z1787,Z5774,Z1787,Z1787⟩,⟨Z2469,(R (R Z7446 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R Z349 u103 103),Z3821,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1254,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1254,Z1254⟩,⟨Z1951,(R Z6398 u64 64),Z1951,Z1951⟩,⟨(R u113 Z2616 113),(R (R Z7660 u24 24) u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z539,(R (R Z4152 u14 14) u78 78),Z539,Z539⟩,⟨Z1412,(R Z5198 u84 84),Z1412,Z1412⟩,⟨Z2179,Z6829,Z2179,Z2179⟩,⟨(R u60 Z2950 60),Z7818,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R Z4776 u103 103),Z907,Z907⟩,⟨Z1606,(R Z5534 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2303 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z194,Z3642,Z194,Z194⟩,⟨Z1136,Z4966,Z1136,Z1136⟩,⟨Z1826,Z6018,Z1826,Z1826⟩,⟨(R u113 Z2509 113),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z392,Z3862,Z392,Z392⟩,⟨Z1329,(R (R Z5102 u14 14) u78 78),Z1329,Z1329⟩,⟨Z1975,(R Z6530 u64 64),Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z7688,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z559,(R (R Z4172 u14 14) u78 78),Z559,Z559⟩,⟨(R u60 Z1428 60),Z5249,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2210,(R (R Z6862 u40 40) u64 64),Z2210,Z2210⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨Z88,Z3462,Z88,Z88⟩,⟨Z962,(R Z4841 u103 103),Z962,Z962⟩,⟨(R Z1657 u80 80),Z5602,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2329,(R (R Z7412 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z270,Z3686,Z270,Z270⟩,⟨(R Z1171 u24 24),Z5005,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1852,(R (R Z6234 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u49 Z2528 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z459,(R (R Z4052 u14 14) u78 78),Z459,Z459⟩,⟨Z1356,(R (R Z5122 u14 14) u78 78),Z1356,Z1356⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6749 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2770,Z7735,Z2770,Z2770⟩⟩,⟨⟨Z585,(R Z4296 u84 84),Z585,Z585⟩,⟨(R u29 Z1469 29),Z5298,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2237,(R (R Z6944 u16 16) u80 80),Z2237,Z2237⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,(R (R Z4910 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1749,(R Z5682 u103 103),Z1749,Z1749⟩,⟨(R u45 Z2397 45),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z309,Z3739,Z309,Z309⟩,⟨Z1195,(R (R Z5058 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1868,(R (R Z6326 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u49 Z2576 49),(R Z7572 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z505,(R (R Z4132 u14 14) u78 78),Z505,Z505⟩,⟨Z1390,(R (R Z5150 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2152,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2152,Z2152⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),(R Z7771 u40 40),(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩⟩,⟨⟨(R Z614 u80 80),Z4536,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5368 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2253,(R (R (R Z7074 u16 16) u40 40) u80 80),Z2253,Z2253⟩,(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R (R Z4756 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),Z5459,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2286,Z7239,Z2286,Z2286⟩⟩,⟨⟨Z174,Z3614,Z174,Z174⟩,⟨(R Z1116 u24 24),(R Z4938 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1799,(R Z5823 u103 103),Z1799,Z1799⟩,⟨Z2478,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z353,Z3829,Z353,Z353⟩,⟨(R u93 Z1287 93),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1957,Z6414,Z1957,Z1957⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7664 u24 24) u40 40),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z544,(R (R (R Z4158 u14 14) u78 78) u103 103),Z544,Z544⟩,⟨Z1416,Z5213,Z1416,Z1416⟩,⟨Z2183,Z6839,Z2183,Z2183⟩,⟨(R u126 Z2978 126),Z7830,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z928,(R Z4788 u84 84),Z928,Z928⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5542,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2312 45),(R Z7382 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,(R Z4971 u103 103),Z1142,Z1142⟩,⟨Z1833,Z6078,Z1833,Z1833⟩,⟨(R u113 Z2513 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3868,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1337,(R (R Z5106 u14 14) u78 78),Z1337,Z1337⟩,⟨(R Z1999 u40 40),Z6546,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2726 113),Z7699,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z563,Z4208,Z563,Z563⟩,⟨(R u60 Z1432 60),Z5261,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2218,Z6869,Z2218,Z2218⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z982,(R Z4851 u103 103),Z982,Z982⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5626 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2356 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z285,Z3716,Z285,Z285⟩,⟨Z1177,Z5015,Z1177,Z1177⟩,⟨Z1856,Z6270,Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z7494,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z475,Z4079,Z475,Z475⟩,⟨Z1360,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1360,Z1360⟩,⟨(R u45 Z2090 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u126 Z2780 126),(R Z7742 u40 40),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4379,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5330 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,(R Z7000 u64 64),Z2241,Z2241⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨Z139,Z3540,Z139,Z139⟩,⟨(R Z1011 u24 24),(R (R Z4914 u14 14) u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1754,(R Z5717 u103 103),Z1754,Z1754⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7434 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z318,Z3759,Z318,Z318⟩,⟨Z1199,(R (R Z5062 u14 14) u78 78),Z1199,Z1199⟩,⟨(R u45 Z1873 45),(R (R Z6341 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2587 49),Z7612,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z509,(R (R Z4136 u14 14) u78 78),Z509,Z509⟩,⟨Z1396,(R (R Z5158 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2159,Z6800,Z2159,Z2159⟩,⟨(R u49 Z2895 49),Z7778,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4628 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5376 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2257,(R (R Z7080 u16 16) u80 80),Z2257,Z2257⟩,(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5512,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2292 u124 124),(R Z7277 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z182,Z3618,Z182,Z182⟩,⟨Z1124,(R Z4942 u84 84),Z1124,Z1124⟩,⟨(R Z1813 u103 103),Z5978,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2485 u80 80),(R (R Z7458 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3841,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1307,(R (R Z5090 u14 14) u78 78),Z1307,Z1307⟩,⟨Z1963,(R Z6446 u64 64),Z1963,Z1963⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7668 u24 24),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z548,(R (R Z4163 u14 14) u78 78),Z548,Z548⟩,⟨(R u60 Z1420 60),Z5229,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2187,Z6843,Z2187,Z2187⟩,(R u126 Z2990 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z932 u84 84),Z4801,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1639,(R Z5561 u103 103),Z1639,Z1639⟩,⟨(R u109 Z2317 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z247,Z3656,Z247,Z247⟩,⟨Z1146,Z4980,Z1146,Z1146⟩,⟨(R Z1844 u40 40),Z6146,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2517 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3979 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,(R (R Z5110 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2067,(R Z6606 u40 40),Z2067,Z2067⟩,⟨(R u56 Z2738 56),Z7715,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z568,Z4228,Z568,Z568⟩,⟨Z1445,Z5272,Z1445,Z1445⟩,⟨Z2223,(R (R Z6932 u16 16) u80 80),Z2223,Z2223⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3493,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z986 u84 84),Z4869,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5654,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z294 u78 78),Z3722,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1181,Z5023,Z1181,Z1181⟩,⟨Z1860,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2552 113),Z7516,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z483,(R (R Z4123 u14 14) u78 78),Z483,Z483⟩,⟨Z1369,(R (R Z5138 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u109 Z2116 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2793 56),Z7748,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z600,Z4470,Z600,Z600⟩,⟨(R u29 Z1477 29),(R Z5343 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2245 60),(R Z7021 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨Z148,Z3570,Z148,Z148⟩,⟨(R u29 Z1044 29),Z4922,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1758,(R Z5725 u103 103),Z1758,Z1758⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7438 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z329,Z3763,Z329,Z329⟩,⟨Z1235,(R (R Z5066 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u109 Z1917 109),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2602 113),(R Z7645 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z518,(R (R Z4142 u14 14) u78 78),Z518,Z518⟩,⟨Z1403,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1403,Z1403⟩,⟨Z2170,Z6811,Z2170,Z2170⟩,⟨(R u113 Z2927 113),Z7782,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4735 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z5392 u84 84) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2261 60),(R Z7112 u24 24),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32767 ok32767)
