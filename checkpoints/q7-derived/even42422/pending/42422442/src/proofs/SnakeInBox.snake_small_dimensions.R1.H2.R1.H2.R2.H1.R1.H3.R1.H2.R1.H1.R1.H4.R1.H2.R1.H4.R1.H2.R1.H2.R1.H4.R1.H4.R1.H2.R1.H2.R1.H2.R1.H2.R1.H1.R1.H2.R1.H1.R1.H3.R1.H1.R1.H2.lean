import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 96768163971110) (lf 57349)) (node (lf 48932092846089) (lf 12080930868) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651925158) (lf 10603528222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 130851011411976) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 13355901063) (lf 3408193) (lf 1062950674377605176) (lf 13355901063)) (node (lf 88255274378863047984037892) (lf 85771570872336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 12214255656) (lf 4094009373) (lf 4094009373)) (node (lf 15101296856) (lf 17181016076) (lf 15101296856) (lf 15101296856))) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511141) (lf 6641539518842936737816) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412634141899923931268) (lf 8265060175009817395246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 860201) (lf 972874286602321942) (lf 860201) (lf 860201))) (node (node (lf 29139004497941) (lf 774708756708950046) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 7084261378811794538524) (lf 12282388627) (lf 12282388627)) (node (lf 44535388921925) (lf 738675560569667598) (lf 44535388921925) (lf 44535388921925)) (node (lf 134706416615604) (lf 14496235600) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1597575) (lf 3375385) (lf 8707908129171172032550) (lf 1597575)) (node (lf 972861642219094152) (lf 12886237248) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542185) (lf 95668115193886) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973286937) (lf 1153012773199069192) (lf 5973286937) (lf 5973286937))) (node (node (lf 110510650499207) (lf 3293511) (lf 8707755023276515573828) (lf 110510650499207)) (node (lf 56628540203047) (lf 1008885487810969616) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228243487) (lf 1008923970718318632) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 9530114062) (lf 1925315) (lf 1925315))) (node (node (lf 9731956875) (lf 918823943845543952) (lf 9731956875) (lf 9731956875)) (node (lf 25841409253391) (lf 1008889885857480728) (lf 25841409253391) (lf 25841409253391)) (node (lf 1646665) (lf 8265042163909842763828) (lf 1646665) (lf 1646665)) (node (lf 893035) (lf 17181212708) (lf 893035) (lf 893035))) (node (node (lf 810733705035423890) (lf 94568939094056) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973740181) (lf 6420241642551826022428) (lf 101716973740181) (lf 101716973740181)) (node (lf 1062970472097464516) (lf 13288128539) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852597337) (lf 17181769832) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 1098986073030033476) (lf 4630683653)) (node (lf 103914386137229) (lf 963882476215304259) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845495992472) (lf 105563719991326) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 8560172030501967134728) (lf 1810643) (lf 1810643))) (node (node (lf 13624254603) (lf 3424599) (lf 1062958370958999622) (lf 13624254603)) (node (lf 31338833158153) (lf 7527082309176361648144) (lf 31338833158153) (lf 31338833158153)) (node (lf 175926223028280) (lf 8264961094718503436332) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241477) (lf 107762072190996) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 864780748853870616) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221903) (lf 7895990173451506008088) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958123) (lf 15570698344) (lf 1958123) (lf 1958123))) (node (node (lf 87421443301523) (lf 810742501865848876) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857884217955877012) (lf 6715425576528734748700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 1044925283906158628) (lf 6510223437) (lf 6510223437)) (node (lf 17248936127) (lf 9002758795676143108132) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 1071984266475061352) (lf 2617319431)) (node (lf 104464276209814) (lf 6715299469142098378768) (lf 104464276209814) (lf 104464276209814)) (node (lf 1548443) (lf 1008900880973791272) (lf 1548443) (lf 1548443)) (node (lf 14832738461) (lf 1153049057083326472) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000834017446539126980612) (lf 3195235) (lf 9003074076237361938520) (lf 81000834017446539126980612)) (node (lf 15771984011) (lf 8265105194513416765456) (lf 15771984011) (lf 15771984011)) (node (lf 680003) (lf 7527082325669036064814) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 11812388886) (lf 6912794663) (lf 6912794663))) (node (node (lf 96766755192968) (lf 819740898585133084) (lf 96766755192968) (lf 96766755192968)) (node (lf 864788446912544912) (lf 8265006119719660945432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 128107668906121) (lf 8265105225299742343240) (lf 128107668906121) (lf 128107668906121)) (node (lf 7718199347) (lf 108864805060676) (lf 7718199347) (lf 7718199347))) (node (node (lf 6715326495144419672198) (lf 918829992434565166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 8265006121918684200988) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 1108016360619688046) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3522833) (lf 1098975077242667046) (lf 90119)) (node (lf 10330573028832560971784) (lf 900819985864613942) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653868811560468630) (lf 6641602572536254922782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004270019068054) (lf 6125057697579801018376) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 13745036271623) (lf 3522881) (lf 1153040264211398712) (lf 13745036271623)) (node (lf 125906229502117) (lf 6641539514444890226704) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559213) (lf 12885426216) (lf 12953559213) (lf 12953559213)) (node (lf 827459) (lf 7969732107153134878732) (lf 827459) (lf 827459))) (node (node (lf 7527046286980976582794) (lf 3441021) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304812916909) (lf 86871619387416) (lf 130304812916909) (lf 130304812916909)) (node (lf 12027736550504451858498) (lf 7084369478396991160372) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638249700) (lf 91270471270436) (lf 15638249700) (lf 15638249700))) (node (node (lf 10182836931263069331474) (lf 819741997224189982) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1482805) (lf 7895918118056491204636) (lf 1482805) (lf 1482805)) (node (lf 59928820162573) (lf 738672804676984854) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880279) (lf 16509747280) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1335443) (lf 3391773) (lf 1153055656166457382) (lf 1335443)) (node (lf 237595) (lf 1008913531800387648) (lf 237595) (lf 237595)) (node (lf 3825639465) (lf 7084360459103108497438) (lf 3825639465) (lf 3825639465)) (node (lf 119311441666201) (lf 96766150705160) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110511187370117) (lf 3244363) (lf 1044942872669454404) (lf 110511187370117)) (node (lf 100617059360903) (lf 7084324422609508073488) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581247) (lf 95669054717996) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 17181032462) (lf 1876069) (lf 1876069))) (node (node (lf 96217938927759) (lf 10939924496) (lf 96217938927759) (lf 96217938927759)) (node (lf 11142112669538808283150) (lf 7084324427007554584600) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 40136939708425) (lf 117659824472116) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 11140726822) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 105564055535656) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 7527046286976412385308) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854107422429315212) (lf 14496784472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693418338862825560) (lf 135255903092846) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 1098987172541661254) (lf 11074084997)) (node (lf 990895282651873428) (lf 14362001475) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516157) (lf 109961766567966) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 7969885227341442498568) (lf 1728667) (lf 1728667))) (node (node (lf 1155085) (lf 3391835) (lf 1153040265150922822) (lf 1155085)) (node (lf 10920940896786378440712) (lf 7527091316375616405520) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 141300197744817) (lf 7527172396562072010796) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 127553281785876) (lf 15906676901) (lf 15906676901))) (node (node (lf 1224988445433233416) (lf 10201096216) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131404458746023) (lf 7379508360984463310872) (lf 131404458746023) (lf 131404458746023)) (node (lf 57730333745161) (lf 7527172407557188288576) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911023) (lf 16510222454) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985504407) (lf 918828892922937388) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638441930791) (lf 7896017197248293535772) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750363153) (lf 1071947981182058534) (lf 53331750363153) (lf 53331750363153)) (node (lf 17181884606) (lf 972874287541846052) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 1099008063262589036) (lf 4764852231)) (node (lf 319523) (lf 83572547584016) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 11677319208) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 8707538819708075819020) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049483) (lf 3375473) (lf 9003074085033454960744) (lf 95118293049483)) (node (lf 59926403964941) (lf 6420169582758764707864) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728707) (lf 7527091332868290822190) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 118757322850326) (lf 15638257831) (lf 15638257831))) (node (node (lf 82814444134824463330082835) (lf 900827138327379996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105564995960976) (lf 8265042148516679974936) (lf 105564995960976) (lf 105564995960976)) (node (lf 8560262138234951729288) (lf 123159664394326) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577880275) (lf 129755526299716) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900678) (lf 11678277678) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091735) (lf 7896125283639350624284) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 81372987424776) (lf 65426780905495) (lf 65426780905495)) (node (lf 3449251) (lf 7969885242734605287460) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 8707691956389057855526) (lf 1106053)) (node (lf 101715094462601) (lf 12214362166) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813337) (lf 7527046288075924013086) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348809) (lf 8707601867903835865096) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 40134926082057) (lf 3227973) (lf 1153049060304551992) (lf 40134926082057)) (node (lf 1026915284114751620) (lf 86871082516496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12684992669) (lf 13422362664) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 1044931879969292300) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204107) (lf 3383707) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304812884109) (lf 783709901133512728) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430052551) (lf 7379562419573154644020) (lf 14430052551) (lf 14430052551)) (node (lf 15638233288) (lf 108862657576996) (lf 15638233288) (lf 15638233288))) (node (node (lf 99516071190675) (lf 918821190502735902) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412501) (lf 810733698323644444) (lf 64324987412501) (lf 64324987412501)) (node (lf 100344827939109294114947084) (lf 11007123492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577650871) (lf 130856380121176) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 872488965) (lf 3359007) (lf 1044936280431722552) (lf 872488965)) (node (lf 1302683) (lf 13423370312) (lf 1302683) (lf 1302683)) (node (lf 4362543129) (lf 7896017198347805163550) (lf 4362543129) (lf 4362543129)) (node (lf 119311374549144) (lf 1098975075229401096) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 900799099506311300) (lf 3457357) (lf 8560262135479863541828) (lf 900799099506311300)) (node (lf 1035927981061849222) (lf 6641611572038928285712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12819226783) (lf 7084360466799689891884) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 1098975075632054286) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671480971) (lf 734172511369134104) (lf 10671480971) (lf 10671480971)) (node (lf 11142328850567594819598) (lf 7895981166252251250712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57730333745223) (lf 105565330604086) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307833233612) (lf 130853024677926) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 47832447000599) (lf 112161125400616) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025317) (lf 6641611578635998052380) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040681615) (lf 16375513115) (lf 16040681615) (lf 16040681615)) (node (lf 1693417238545760312) (lf 17181884534) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13221601413) (lf 3424553) (lf 130853695766608) (lf 13221601413)) (node (lf 10551816850382935736334) (lf 15033983072) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516147) (lf 8265060166213724373022) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 972852292208951304) (lf 6510321741) (lf 6510321741))) (node (node (lf 15944059559941) (lf 3375457) (lf 1098997064119550032) (lf 15944059559941)) (node (lf 3154468875) (lf 7896071233846752313360) (lf 3154468875) (lf 3154468875)) (node (lf 869299194305118384) (lf 112161729380396) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449944167) (lf 17181081620) (lf 7449944167) (lf 7449944167))) (node (node (lf 79724190736521) (lf 711654507528044572) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781442908838841073806) (lf 8264952076524132401176) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147973) (lf 7896125303430559924288) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944145) (lf 12348686392) (lf 7449944145) (lf 7449944145))) (node (node (lf 118209782161559) (lf 11543273516) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 7527091322972686172188) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 1044936279022436408) (lf 1728595) (lf 1728595)) (node (lf 17248813248) (lf 1107982276363206692) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 7305793459875714990136) (lf 9597689991)) (node (lf 1368227) (lf 702640709391581200) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 864790088797028392) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 101164465455116) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743109) (lf 3252619) (lf 1153055660864077932) (lf 95117487743109)) (node (lf 11068532865973856059428) (lf 7379400274593406222360) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 97926681079912863791333380) (lf 7379562416274619760686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 134150485868566) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 10469531676) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 117657945423896) (lf 3557187603) (lf 3557187603)) (node (lf 12175328511995280900106) (lf 828747552714588168) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 2007157) (lf 17181474884) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 1008901984982138926) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669463) (lf 8265105201110486532124) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 11812274184) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 9076770951952484466724) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 891803991053746214) (lf 1597573)) (node (lf 119307280490633) (lf 918839882200645667) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543159) (lf 6715398556030482104350) (lf 4362543159) (lf 4362543159)) (node (lf 5973401625) (lf 6789149491433807593480) (lf 5973401625) (lf 5973401625))) (node (node (lf 79791760605869319544422404) (lf 3162439) (lf 1153055657374416952) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 900799095143464976) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592303) (lf 963882476215304232) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 90169483231246) (lf 1990887) (lf 1990887))) (node (node (lf 9961376916589078724614) (lf 89619861667856) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8707709976289488486540) (lf 900803493189976088) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118210990497927) (lf 8265006135112823734324) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 129753378816036) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190661) (lf 10940039198) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 918820090991149084) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306960629957) (lf 12348489755) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913337) (lf 129757942218856) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 140749837828152) (lf 1409392645)) (node (lf 10478020865789331144716) (lf 13691543628) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288719513) (lf 100066161770526) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 1153022668803866632) (lf 761883) (lf 761883))) (node (node (lf 1138699) (lf 3211601) (lf 8781713136357328388164) (lf 1138699)) (node (lf 57727112241189) (lf 7895990169053459496976) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 82473304375316) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745222791) (lf 783715955561054232) (lf 11745222791) (lf 11745222791)) (node (lf 97318524477583) (lf 7084333434206809341976) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874309) (lf 109963377180726) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307430383788) (lf 13154779204) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 47830836371463) (lf 123156241842216) (lf 47830836371463) (lf 47830836371463)) (node (lf 6936804533563976614036) (lf 7527055294175667142684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15973564558) (lf 2097179) (lf 15973564558) (lf 15973564558)) (node (lf 208914457788476) (lf 7305658340891777351716) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 7231862348606289805445) (lf 3391789) (lf 1098997068146311256) (lf 7231862348606289805445)) (node (lf 86441664369572064459407374) (lf 684626310882066448) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11584834534455200006170) (lf 810742494416699432) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241755165) (lf 8560262102494514708488) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217707533) (lf 3490145) (lf 8707908156658962727000) (lf 42334217707533)) (node (lf 11611234443) (lf 8265042144118633463824) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620096901296) (lf 123156845821996) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927751) (lf 8707908119275567382548) (lf 7449927751) (lf 7449927751))) (node (node (lf 792713258540826760) (lf 774708756574732316) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783085) (lf 8264961083723387158552) (lf 106114751783085) (lf 106114751783085)) (node (lf 128106595147913) (lf 112163608428616) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317522370640) (lf 130854232637496) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 100615985488007) (lf 1008900885470511148) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 7379562406379015110684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309182611) (lf 1044953871208480856) (lf 16309182611) (lf 16309182611)) (node (lf 3219847) (lf 8707691955289546227748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 891813886658396216) (lf 10134610055)) (node (lf 29140078370853) (lf 6715317483540607893520) (lf 29140078370853) (lf 29140078370853)) (node (lf 532541) (lf 1008905279020367912) (lf 532541) (lf 532541)) (node (lf 1585320401457315920) (lf 127552744914956) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 8264843990133075312664) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713432342661) (lf 109962840309806) (lf 112713432342661) (lf 112713432342661)) (node (lf 860263) (lf 8560027923010472411158) (lf 860263) (lf 860263))) (node (node (lf 1220629) (lf 1008895937198424092) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 6346391615862070296604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1925323) (lf 1107970729612066824) (lf 1925323) (lf 1925323)) (node (lf 958517) (lf 129755660517446) (lf 958517) (lf 958517))) (node (node (lf 48932092846103) (lf 864790095440904244) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015642742935) (lf 819741997224230942) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 9127460872) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178765) (lf 1153049058962374692) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 972874287676063782) (lf 90117)) (node (lf 10330428896601853558792) (lf 12080144436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651925142) (lf 963857187447570462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 134149546344456) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 13356032135) (lf 3440961) (lf 8560262128882793775160) (lf 13356032135)) (node (lf 88255274414891845003001860) (lf 711647908646338576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 499757) (lf 1008906378532012072) (lf 499757) (lf 499757)) (node (lf 140752589652184) (lf 6125057699778824273932) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 6346382602072256233604) (lf 3375485) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 6715326495137909162008) (lf 97318390243469) (lf 97318390243469)) (node (lf 1026930679425286276) (lf 117659421818926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047028777) (lf 1071953478404653078) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004465157) (lf 774706001822973982) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308953267) (lf 7379409283991684235292) (lf 16308953267) (lf 16308953267)) (node (lf 51132727140421) (lf 1044920335231418382) (lf 51132727140421) (lf 51132727140421)) (node (lf 16443539636) (lf 15570108496) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 1204363) (lf 3424537) (lf 9003056034351061729318) (lf 1204363)) (node (lf 972878684850667668) (lf 12885450816) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542169) (lf 7895990176750040891422) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210438467608) (lf 828759097586679816) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 110511187370119) (lf 3342663) (lf 9002902928456405270596) (lf 110511187370119)) (node (lf 88859811084653856798556166) (lf 6420241635954756255760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575607) (lf 6641611587432091074604) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 127552879132686) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365063) (lf 918813493921603600) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049810471) (lf 6420241640352802766872) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453701) (lf 112162266251316) (lf 44535120453701) (lf 44535120453701)) (node (lf 893029) (lf 11812519974) (lf 893029) (lf 893029))) (node (node (lf 810731505810817156) (lf 95668450738216) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025331) (lf 6641602571436743295004) (lf 134702591025331) (lf 134702591025331)) (node (lf 990904631520952460) (lf 13288824902) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852597305) (lf 134156257230956) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 108863462965318) (lf 4630814725)) (node (lf 121506572181645) (lf 1008918473160097859) (lf 121506572181645) (lf 121506572181645)) (node (lf 101717040857240) (lf 7896071241543333707806) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810635) (lf 8707745983091911983112) (lf 1810635) (lf 1810635))) (node (node (lf 11476787339) (lf 3539287) (lf 1098987168514834502) (lf 11476787339)) (node (lf 57728185999397) (lf 98965710602256) (lf 57728185999397) (lf 57728185999397)) (node (lf 175926223011896) (lf 7527136367765052981292) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638241445) (lf 108861583835156) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898509) (lf 900803493189935128) (lf 44531361898509) (lf 44531361898509)) (node (lf 96218744414351) (lf 8264925054926368129048) (lf 96218744414351) (lf 96218744414351)) (node (lf 57730333810761) (lf 117659958689846) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943791) (lf 15839133804) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 819749701120606252) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424645268) (lf 7084360458003596869660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395921) (lf 1071946881670430756) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577847487) (lf 1153012775078117412) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 1099005864239333480) (lf 4764803079)) (node (lf 104464276209806) (lf 7084234350616960499728) (lf 104464276209806) (lf 104464276209806)) (node (lf 1564851) (lf 810743593928343592) (lf 1564851) (lf 1564851)) (node (lf 123160135041180) (lf 9003074032256896827400) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 86321394720907) (lf 3309923) (lf 9076897081329353392216) (lf 86321394720907)) (node (lf 8633859947400709554314) (lf 5829873772398985314328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1614019) (lf 98967723868206) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 101165136543766) (lf 16040927463) (lf 16040927463))) (node (node (lf 96766755176584) (lf 864780749122306076) (lf 96766755176584) (lf 96766755176584)) (node (lf 105564995961004) (lf 7527172385566955733016) (lf 105564995961004) (lf 105564995961004)) (node (lf 1044953874296258756) (lf 117661435084876) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577896691) (lf 13153992772) (lf 16577896691) (lf 16577896691))) (node (node (lf 7895918115861830975622) (lf 918829986596020270) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 109961632350236) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 76974940848136) (lf 65426915254343) (lf 65426915254343)) (node (lf 3326211) (lf 7969876235535350530084) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3490067) (lf 140749300875302) (lf 155659)) (node (lf 84122774184073) (lf 918834384642424867) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 6715389548831227346974) (lf 1515577) (lf 1515577)) (node (lf 1108004270018969750) (lf 792723703497785352) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 13745036271621) (lf 3547567) (lf 8707908139066776682552) (lf 13745036271621)) (node (lf 125905692565637) (lf 6715326490739862650896) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559197) (lf 963875879145439272) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 8560027917512914272268) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 7895918115857467949080) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027664485213765386246) (lf 7379517383576880857140) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108541542600) (lf 11812503588) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10182836929063844724740) (lf 819744752982736926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638579237) (lf 8264852999531353325596) (lf 31339638579237) (lf 31339638579237)) (node (lf 59928551661581) (lf 738675561106538518) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880247) (lf 2097232) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3473693) (lf 882806693846089784) (lf 1597587)) (node (lf 253979) (lf 918844288233209928) (lf 253979) (lf 253979)) (node (lf 3825639449) (lf 7379508364282998194206) (lf 3825639449) (lf 3825639449)) (node (lf 123709622395033) (lf 972874285662797832) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110511187435657) (lf 3293515) (lf 1062957271447371844) (lf 110511187435657)) (node (lf 819750800901554310) (lf 7527046280379342618640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12819292335) (lf 7895990184446622285868) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 7969732108252646506510) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671497359) (lf 9664225296) (lf 10671497359) (lf 10671497359)) (node (lf 11142328850567594852390) (lf 7379472332187444281368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933703852103) (lf 123157382692916) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 118758396592166) (lf 7315497005) (lf 7315497005))) (node (node (lf 30238247673875) (lf 109962102112296) (lf 30238247673875) (lf 30238247673875)) (node (lf 103916265447589) (lf 94568469331996) (lf 103916265447589) (lf 103916265447589)) (node (lf 1062970472097415308) (lf 15570526312) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1693418338862825528) (lf 17181818990) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 118759067680848) (lf 13221568645)) (node (lf 990895282651873420) (lf 14362894422) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499763) (lf 8265042151815214858270) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 8560181037701221892104) (lf 1663131) (lf 1663131))) (node (node (lf 15944059559947) (lf 3490139) (lf 8707908146763358076998) (lf 15944059559947)) (node (lf 10920940896786378424328) (lf 100065222246416) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 106115557171377) (lf 109962706092076) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547845) (lf 129752305074196) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225023080250851340) (lf 13087473688) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 131403384938639) (lf 7527082313574408159256) (lf 131403384938639) (lf 131403384938639)) (node (lf 99135754527527676485877828) (lf 109964048269376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1958063) (lf 2097328) (lf 1958063) (lf 1958063))) (node (node (lf 118208171548823) (lf 918828887084392492) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 8264952078723155656732) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436416017) (lf 101166882185272) (lf 5436416017) (lf 5436416017)) (node (lf 17181819070) (lf 1044931881579905060) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 140753327489132) (lf 2617434119)) (node (lf 352291) (lf 7895891089861657165840) (lf 352291) (lf 352291)) (node (lf 1466523) (lf 963865983540641832) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 90169349013516) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093899) (lf 3408241) (lf 9076897090125446414440) (lf 112710479093899)) (node (lf 59927477723173) (lf 6641530511643681980440) (lf 59927477723173) (lf 59927477723173)) (node (lf 1613893) (lf 100067235512366) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 127553416003606) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 918823944650850332) (lf 10134659219) (lf 10134659219)) (node (lf 105564995944592) (lf 112160387203096) (lf 105564995944592) (lf 105564995944592)) (node (lf 1044953874296258696) (lf 10402988040) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577880243) (lf 130855037943876) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 11677491246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505339063) (lf 8265060165114212745244) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 82472499068936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 8560181053094384680996) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 9002839861568947552294) (lf 1138821)) (node (lf 119307280507017) (lf 1008906383028650038) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655861) (lf 94568603549726) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 9002749773083725561864) (lf 6510288983) (lf 6510288983))) (node (node (lf 79790579942186610048679940) (lf 3260741) (lf 9003074058645175894072) (lf 79790579942186610048679940)) (node (lf 1026919682161262724) (lf 783705503087001616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 864795044384964764) (lf 963880277192015912) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876163) (lf 8707691942095406694412) (lf 1876163) (lf 1876163))) (node (node (lf 25840603766799) (lf 734170311808974864) (lf 25840603766799) (lf 25840603766799)) (node (lf 6936768500368374268044) (lf 810731499300388888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15503794375) (lf 7527136372163099492404) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 11006509092) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 918823944785068062) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638464533) (lf 819740897712603164) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827939107644646129676) (lf 11141341222) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1112522164304265398) (lf 134154915053656) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 1062950678941237304) (lf 1409359877)) (node (lf 1269907) (lf 963880277192015939) (lf 1269907) (lf 1269907)) (node (lf 3825541145) (lf 8264952079822667284510) (lf 3825541145) (lf 3825541145)) (node (lf 123159866572952) (lf 140749300629512) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 900803497552822404) (lf 3490125) (lf 9002983993249698086980) (lf 900803497552822404)) (node (lf 8486322024707295297670) (lf 6715398548333900709904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564847) (lf 7527082324569524437036) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 8560117990604973473806) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222795) (lf 734173610880778264) (lf 11745222795) (lf 11745222795)) (node (lf 97318524510375) (lf 8264916047727113371672) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933166964745) (lf 7896071254737473241142) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307833233580) (lf 135251071254566) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 30238650327059) (lf 1335336) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702591025301) (lf 6715398554930970476572) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040648847) (lf 16375832692) (lf 16040648847) (lf 16040648847)) (node (lf 208914994790492) (lf 792724804888477732) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 11074183301) (lf 3457321) (lf 134152230699088) (lf 11074183301)) (node (lf 10551960965571011592206) (lf 1008923975214694486) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516139) (lf 117658348077086) (lf 516139) (lf 516139)) (node (lf 794717) (lf 1044909887320621064) (lf 794717) (lf 794717))) (node (node (lf 24740152582149) (lf 3408225) (lf 1062977062656868432) (lf 24740152582149)) (node (lf 7181033515) (lf 7527172381168909221904) (lf 7181033515) (lf 7181033515)) (node (lf 1153027620231151800) (lf 7896125292435443646508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 7231862348601457147924) (lf 7986815079) (lf 7986815079))) (node (node (lf 97316511015053) (lf 878288799225069596) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715651726) (lf 7084369463003828371480) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 110514274869385) (lf 117660629778496) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726417) (lf 118759604551736) (lf 7315726417) (lf 7315726417))) (node (node (lf 100615985488019) (lf 963864884028997667) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633258023) (lf 100066027552796) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839151123) (lf 1071957876786708536) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 140749300858916) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 882806687403638840) (lf 10134560903)) (node (lf 1400995) (lf 6346382602065745772560) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 918833285130780712) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 107761535320076) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787525) (lf 3375481) (lf 1153056760912593012) (lf 112709673787525)) (node (lf 11068532865973856059404) (lf 7526974227183351070744) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 11953940559313576148996) (lf 7527136368864564609070) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 135249997512726) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (node (lf 7717953587) (lf 123155503644696) (lf 7717953587) (lf 7717953587)) (node (lf 1679563) (lf 972862740790706184) (lf 1679563) (lf 1679563)) (node (lf 958579) (lf 13288210502) (lf 958579) (lf 958579))) (node (node (lf 48929945346069) (lf 1008913530592428078) (lf 48929945346069) (lf 48929945346069)) (node (lf 100617327796375) (lf 774706000279437342) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 101164197019656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211529) (lf 1153040262869221412) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3211543) (lf 1062940778772955174) (lf 1138823)) (node (lf 119309428007061) (lf 918839888039215168) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772715033) (lf 7084333437505344225310) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288969) (lf 8560036922513145774088) (lf 6510288969) (lf 6510288969))) (node (node (lf 79791760605869320014209030) (lf 3211591) (lf 891820483728162884) (lf 79791760605869320014209030)) (node (lf 30239321546759) (lf 918813493921382416) (lf 30239321546759) (lf 30239321546759)) (node (lf 4362592287) (lf 1008918473160097832) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 11812323342) (lf 1892547) (lf 1892547))) (node (node (lf 9961448974183116652550) (lf 774698305241579536) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 918817891967893528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 7527172400960118521908) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 130852890460196) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626117) (lf 10603749406) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 10469310492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121509793800333) (lf 12349300792) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986815065) (lf 130857453863016) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 107763951337540) (lf 2483134469)) (node (lf 10478164980977407000588) (lf 13690830915) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288703129) (lf 8264961087021922041886) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 7305793433487435923464) (lf 778315) (lf 778315))) (node (node (lf 1006739467) (lf 3244369) (lf 9003074065242245660740) (lf 1006739467)) (node (lf 31338833174537) (lf 8264925050528321617936) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047702584) (lf 7084369473998944649260) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 90169885884436) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745353871) (lf 810731499300347928) (lf 11745353871) (lf 11745353871)) (node (lf 131403519221927) (lf 7379481339386699038744) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 13288996934) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 123158389325864) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 95667980976156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15973531790) (lf 2097307) (lf 15973531790) (lf 15973531790)) (node (lf 1711431637323710524) (lf 7969741127546529169444) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1105927) (lf 3457325) (lf 1108004267401068632) (lf 1105927)) (node (lf 105014031999119) (lf 6346364587667236257808) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 819749693805658152) (lf 1564861) (lf 1564861)) (node (lf 761885) (lf 8707836055084459556872) (lf 761885) (lf 761885))) (node (node (lf 24740957888517) (lf 3514795) (lf 9003056061838852423768) (lf 24740957888517)) (node (lf 15772000427) (lf 112159850332176) (lf 15772000427) (lf 15772000427)) (node (lf 565315) (lf 8265105209906579554348) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1153051256911921172) (lf 7449927719) (lf 7449927719))) (node (node (lf 79724123619464) (lf 783715955829489692) (lf 79724123619464) (lf 79724123619464)) (node (lf 97318524526737) (lf 7527136356769936703512) (lf 97318524526737) (lf 97318524526737)) (node (lf 128107668906181) (lf 7896125307828606435400) (lf 128107668906181) (lf 128107668906181)) (node (lf 202317522337872) (lf 134152767569976) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 118208171532423) (lf 810743601377476654) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 7527136358968959959068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089988771729391762) (lf 1071975468972752984) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3227907) (lf 9002839860469435924516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 7969885253729721565240) (lf 11208351879)) (node (lf 29140078338053) (lf 7084252365015470014480) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094074925) (lf 864791188308672552) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098192) (lf 129751768203276) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 711652306692849688) (lf 95119232770189) (lf 95119232770189)) (node (lf 125907571875973) (lf 8265042160611307880494) (lf 125907571875973) (lf 125907571875973)) (node (lf 860261) (lf 9076536757075279380502) (lf 860261) (lf 860261))) (node (node (lf 15944596496403) (lf 1008892084880957468) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282405043) (lf 6420178592157042720796) (lf 12282405043) (lf 12282405043)) (node (lf 1663115) (lf 10403020812) (lf 1663115) (lf 1663115)) (node (lf 16443654372) (lf 134153707094086) (lf 16443654372) (lf 16443654372))) (node (node (lf 31337759285257) (lf 900818886352863267) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505322663) (lf 864777994169024542) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 118756383326216) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 1153051257985663012) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3408145) (lf 1044931881714122790) (lf 155653)) (node (lf 10330573028832560988180) (lf 963869287243235380) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076626847213796245654) (lf 1008893184392364062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108004270019068102) (lf 135249057988616) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 7305658333200028598407) (lf 3473729) (lf 9002983986652628320312) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 6346391609265000529936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 499741) (lf 900825483422728232) (lf 499741) (lf 499741)) (node (lf 17181712604) (lf 7231862344203410636812) (lf 17181712604) (lf 17181712604))) (node (node (lf 7526974222789667537028) (lf 3391869) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 7084261376612771282968) (lf 130304007577765) (lf 130304007577765)) (node (lf 1026932878448541828) (lf 123156980039726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047028777) (lf 8707908120375079010326) (lf 7047028777) (lf 7047028777))) (node (node (lf 83417800140907063963435012) (lf 810734797835231262) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16308920467) (lf 7526983236581629083676) (lf 16308920467) (lf 16308920467)) (node (lf 59928820162629) (lf 10403086356) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023543) (lf 15838576720) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3490073) (lf 1153049059096592422) (lf 1335435)) (node (lf 972878684850667656) (lf 963875879145463872) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543157) (lf 8264925058224903012382) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509769) (lf 882802293115224072) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 84122371432581) (lf 3424585) (lf 1153030369411907652) (lf 84122371432581)) (node (lf 88859811120682653817520134) (lf 6641602564839673528336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575599) (lf 6715398563727063498796) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 129751902421006) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387271) (lf 918841536031588368) (lf 96216999387271) (lf 96216999387271)) (node (lf 61027123585063) (lf 6641602569237720039448) (lf 61027123585063) (lf 61027123585063)) (node (lf 48933166964805) (lf 7896125296833490157620) (lf 48933166964805) (lf 48933166964805)) (node (lf 893005) (lf 101166210285606) (lf 893005) (lf 893005))) (node (node (lf 810733704834072708) (lf 98966985670696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 6715389547731715719196) (lf 99517816152213) (lf 99517816152213)) (node (lf 1062962225558880396) (lf 1269840) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852466233) (lf 135255768875116) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 1044943977013116998) (lf 9463472261)) (node (lf 846763051944411276) (lf 1008918479804039244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105565532897432) (lf 8265006123018195828766) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810587) (lf 1153029265873731592) (lf 1810587) (lf 1810587))) (node (node (lf 13624270987) (lf 3277145) (lf 8560262136579375169606) (lf 13624270987)) (node (lf 57727112224777) (lf 8264952072126085890064) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691389105) (lf 105564659515436) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 9932767252) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898505) (lf 918823944382414872) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384971431) (lf 6715425574329711493144) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933703852041) (lf 123157516910646) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958119) (lf 15973351534) (lf 1958119) (lf 1958119))) (node (node (lf 118207768879251) (lf 864785697394393132) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 828753601303609382) (lf 5436448785) (lf 5436448785)) (node (lf 17181884654) (lf 828759099465728036) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 1543626759) (lf 3277107) (lf 1108013063494090856) (lf 1543626759)) (node (lf 1335331) (lf 7379382255796850196496) (lf 1335331) (lf 1335331)) (node (lf 1564843) (lf 864786790262095912) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 78074720927756) (lf 6510338135) (lf 6510338135))) (node (node (lf 95117487743115) (lf 3342691) (lf 1153055659521900632) (lf 95117487743115)) (node (lf 1417261) (lf 702645107438092312) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 7896017207143898185774) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 108861718052886) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 864776894858919964) (lf 1204243) (lf 1204243)) (node (lf 97318457409680) (lf 109961363914776) (lf 97318457409680) (lf 97318457409680)) (node (lf 972888033719779464) (lf 123158993305676) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443662547) (lf 118760409858116) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900690) (lf 918841538044854318) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669491) (lf 7896107269240841109532) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 8707493781512778776584) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 8560172045895129923620) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3178773) (lf 7231952430489609371686) (lf 548883)) (node (lf 101715094462613) (lf 918834390481076278) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558581) (lf 7084324430306089467934) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 6789140484234552836104) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 22541666230281) (lf 3178821) (lf 9003056044246666379320) (lf 22541666230281)) (node (lf 810742502000967812) (lf 7379409277394614468624) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12685058221) (lf 1008911876090232872) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 8707601870102859120652) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582788) (lf 3506557) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130304812884133) (lf 8264852997332330070040) (lf 130304812884133) (lf 130304812884133)) (node (lf 12027736542807803314182) (lf 100067638165556) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108541542600) (lf 101166076067876) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10182836931263069331460) (lf 864780749256523806) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 29140480991253) (lf 774704900767809564) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827939109294114947140) (lf 1044920335768289302) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781975) (lf 127557845188696) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 101166881570872) (lf 7158066364012550996100)) (node (lf 221203) (lf 13422362659) (lf 221203) (lf 221203)) (node (lf 35737953443865) (lf 7527082316872943042590) (lf 35737953443865) (lf 35737953443865)) (node (lf 123159866687688) (lf 1044931879700856840) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 684626317392527492) (lf 3375437) (lf 1098986069003206724) (lf 684626317392527492)) (node (lf 1035927981531652258) (lf 94567664025616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12819292319) (lf 8264925065921484406828) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 972874286065451022) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745239183) (lf 13087408144) (lf 11745239183) (lf 11745239183)) (node (lf 11142328842320922066958) (lf 7527046284777389129752) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57729796874311) (lf 8265105214304626065460) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307900154029) (lf 127554489745446) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650343447) (lf 109955995164712) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447573) (lf 7895981168451274506268) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040681671) (lf 15838961772) (lf 16040681671) (lf 16040681671)) (node (lf 1693418338862694456) (lf 135256305746036) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 127555160834128) (lf 10000375941)) (node (lf 8117414155484147122316) (lf 15033720928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499755) (lf 112160789856286) (lf 499755) (lf 499755)) (node (lf 120960373571738) (lf 8707754990291166740488) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 24740152582155) (lf 3539291) (lf 1153049061244076102) (lf 24740152582155)) (node (lf 1400875) (lf 8264961079325340647440) (lf 1400875) (lf 1400875)) (node (lf 141300197728433) (lf 7896107278036934131756) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547813) (lf 134150351650836) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080250851336) (lf 1008889885857439768) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 7010555477762724118670) (lf 98966247473176) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 99135164195684672269221896) (lf 8265042170506912530496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976937) (lf 107764488110136) (lf 7449976937) (lf 7449976937))) (node (node (lf 100615582834823) (lf 11543085091) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508519) (lf 7084369465202851627036) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223377) (lf 11812429904) (lf 6510223377) (lf 6510223377)) (node (lf 16510730430) (lf 1062946280089419812) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 1099009162774216814) (lf 4764917767)) (node (lf 417827) (lf 8264825971336519286800) (lf 417827) (lf 417827)) (node (lf 1400987) (lf 1008901980485435432) (lf 1400987) (lf 1400987)) (node (lf 53332690018385) (lf 91268860657676) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552835723) (lf 3457393) (lf 1153055660595642472) (lf 112711552835723)) (node (lf 59926403915789) (lf 6715317487938654404632) (lf 59926403915789) (lf 59926403915789)) (node (lf 11953940561512800755778) (lf 7896026214343152943150) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040911047) (lf 129752439291926) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 918820090991370268) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 7896125281440327368728) (lf 1466419) (lf 1466419)) (node (lf 1044953874296242312) (lf 738675560167014408) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16309182643) (lf 134153572876356) (lf 16309182643) (lf 16309182643))) (node (node (lf 1253401) (lf 963865983540641827) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 117658213859356) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 90169080578056) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3514795) (lf 8560262117887677497380) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 1153022670817132582) (lf 1204357)) (node (lf 119309428007063) (lf 1008913531129298998) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558569) (lf 7895981169550786134046) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348761) (lf 1153011673687425032) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760533807327459983364) (lf 3293509) (lf 1153051259327840312) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 810727101253877776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 1008916274136809512) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1044912086343876620) (lf 1876131) (lf 1876131))) (node (node (lf 25840603750411) (lf 702640711203520528) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488486564) (lf 819738698689347608) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512007) (lf 105565196386356) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 118758262374436) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 918821190502998046) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 864776894657396764) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886871749) (lf 1441819) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913385) (lf 135254426697816) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 1098979475960266808) (lf 2483101701)) (node (lf 1269899) (lf 963880284506996808) (lf 1269899) (lf 1269899)) (node (lf 106115288719541) (lf 7084369466302363254814) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 8560117987306438590472) (lf 778333) (lf 778333))) (node (node (lf 900803498022609030) (lf 3539277) (lf 8707908145663846449220) (lf 900803498022609030)) (node (lf 31338833174565) (lf 7527055287578597376016) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564831) (lf 98967589650476) (lf 1564831) (lf 1564831)) (node (lf 7315693605) (lf 8781478919489890746382) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911367) (lf 89620398538776) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510351) (lf 6641611576436974796824) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729259986953) (lf 8265006136212335362102) (lf 57729259986953) (lf 57729259986953)) (node (lf 1067481769849749676) (lf 17181229094) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47830836371475) (lf 548904) (lf 47830836371475) (lf 47830836371475)) (node (lf 103915996881045) (lf 7084333436405832597532) (lf 103915996881045) (lf 103915996881045)) (node (lf 15973564614) (lf 16509747227) (lf 15973564614) (lf 15973564614)) (node (lf 208914994790460) (lf 6789149506826970382372) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 17181311056) (lf 13221666949)) (node (lf 10551960982613777399830) (lf 5756068777307456864272) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516123) (lf 123155906297886) (lf 516123) (lf 516123)) (node (lf 6510321693) (lf 1062924286098538504) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740957921293) (lf 3440993) (lf 140753058463824) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 109960827043856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1153027620231151792) (lf 8265060173910305767468) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274567) (lf 7969732111551181389844) (lf 7047274567) (lf 7047274567))) (node (node (lf 97316511015049) (lf 89620666974236) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715618958) (lf 7527091320773662916632) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906183) (lf 123158187999296) (lf 128107668906183) (lf 128107668906183)) (node (lf 1657385143260479568) (lf 127555697705016) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 118208171532435) (lf 963864889196724268) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 7896026204447548293148) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 1044943975603830854) (lf 16309215443) (lf 16309215443)) (node (lf 3187075) (lf 7969822192339821985828) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 7969876246530466807864) (lf 11208302727)) (node (lf 1466531) (lf 6420169578360718196752) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 12080021544) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 108861046964236) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 85772107743256) (lf 97318390292645) (lf 97318390292645)) (node (lf 11953940561512599404548) (lf 105564793733166) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 17181098006) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161436819) (lf 963859940924637212) (lf 14161436819) (lf 14161436819)) (node (lf 3691405331) (lf 8265105198911463276568) (lf 3691405331) (lf 3691405331)) (node (lf 15772262603) (lf 1044920334828765192) (lf 15772262603) (lf 15772262603)) (node (lf 7852679221) (lf 118760544075846) (lf 7852679221) (lf 7852679221))) (node (node (lf 31337759301641) (lf 819754099167117364) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968418983) (lf 783713199668396062) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 107761266884616) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293449) (lf 8707908128071660404772) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 8560262118987189125158) (lf 1204359)) (node (lf 119309428007049) (lf 918839882200670272) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655849) (lf 7379481342685233922078) (lf 3825655849) (lf 3825655849)) (node (lf 53332287234073) (lf 8707610875103090622472) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 79791760605869320014209028) (lf 3227975) (lf 7969885260326791331908) (lf 79791760605869320014209028)) (node (lf 56628540153895) (lf 9664004112) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228309039) (lf 14362001448) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 101164599672846) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365067) (lf 810737552788455440) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488437388) (lf 10200875032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430036103) (lf 109963242962996) (lf 14430036103) (lf 14430036103)) (node (lf 1071986469458493610) (lf 134151425392676) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 6641530511650192507012) (lf 13087522846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 963856087935942684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130305886822541) (lf 13153894427) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986815033) (lf 134155988795496) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 1044942877501489220) (lf 4630618117)) (node (lf 10478164998020038606868) (lf 13691805772) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495992472) (lf 7379562407478526738462) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778267) (lf 882780299124572168) (lf 778267) (lf 778267))) (node (node (lf 9597722763) (lf 3359063) (lf 972886377069412422) (lf 9597722763)) (node (lf 57728185999399) (lf 6715425569931664982032) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187619047702584) (lf 7527091331768779194412) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 11812372500) (lf 15906709733) (lf 15906709733))) (node (node (lf 6420178585566483398790) (lf 810737553325326360) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 7527055291976643887128) (lf 105015240155279) (lf 105015240155279)) (node (lf 57730333745221) (lf 112162400469046) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960495) (lf 1441872) (lf 7449960495) (lf 7449960495))) (node (node (lf 84023517438318590189256710) (lf 783720904101576748) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 7895990175650529263644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130855441318030) (lf 747687708499165220) (lf 130855441318030) (lf 130855441318030)) (node (lf 17249001711) (lf 8560036937906308562980) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1006706695) (lf 3522861) (lf 140751985311832) (lf 1006706695)) (node (lf 855771350710796430) (lf 6420151563962208682000) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548467) (lf 918828887084204072) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 8707908112678497615880) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217805837) (lf 3539297) (lf 9076843038133824847960) (lf 42334217805837)) (node (lf 11745452171) (lf 117657408552976) (lf 11745452171) (lf 11745452171)) (node (lf 581699) (lf 6715425586424339398702) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 90170020102166) (lf 7986798663) (lf 7986798663))) (node (node (lf 792713258540826760) (lf 783712101566103580) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783057) (lf 105563317338136) (lf 106114751783057) (lf 106114751783057)) (node (lf 119310502109321) (lf 117661166649416) (lf 119310502109321) (lf 119310502109321)) (node (lf 202317388120144) (lf 135252279214136) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 118209782210711) (lf 819750800632234030) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104703966975552176150) (lf 105563585773596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 1108013062084804712) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 9076626836764408348708) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 9002902921859335503928) (lf 13355835527)) (node (lf 55528894341157) (lf 7379400270195359711248) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074909) (lf 900819985864507432) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474265) (lf 134149814779916) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 112710479093893) (lf 3539321) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125925) (lf 6346391613663047041048) (lf 130303739125925) (lf 130303739125925)) (node (lf 1026932878649893058) (lf 112161863598126) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258153) (lf 792724803948953622) (lf 7047258153) (lf 7047258153))) (node (node (lf 29139004465171) (lf 1008913529384468508) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 6641539521041959993372) (lf 12148170899) (lf 12148170899)) (node (lf 15772246155) (lf 1044920335097200652) (lf 15772246155) (lf 15772246155)) (node (lf 134706416615604) (lf 135253218738246) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 48929945329673) (lf 918833290969448500) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968320663) (lf 900806791724859422) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 127552476479496) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244301) (lf 828759099599945766) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548869) (lf 3457297) (lf 1062946280223637542) (lf 548869)) (node (lf 10330573028832560988168) (lf 864791194952532022) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651826838) (lf 6420241643651337650206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 972895731106496662) (lf 17180983304) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1122313) (lf 3506497) (lf 9076770962947600744504) (lf 1122313)) (node (lf 99517413499013) (lf 6420178585559972954128) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559221) (lf 918839882200645672) (lf 12953559221) (lf 12953559221)) (node (lf 17181712600) (lf 7305649320498383061004) (lf 17181712600) (lf 17181712600))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 7526983234382605828120) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 1153049058022850582) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10182728842672787832836) (lf 810737553727979550) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8929043885775664726162) (lf 86871887822876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388872717) (lf 10403102742) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 16375513168) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 3375389) (lf 1153051258119880742) (lf 1597579)) (node (lf 972878684850651272) (lf 1008911880586788928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339638497305) (lf 6715425577628246376478) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509721) (lf 891809492369981448) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110510650499205) (lf 3457353) (lf 972885277557784644) (lf 110510650499205)) (node (lf 88859811120685952352403462) (lf 6715389541134645952528) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 7527055302971760164908) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 135249460641806) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731956871) (lf 9663963152) (lf 9731956871) (lf 9731956871)) (node (lf 61026049777679) (lf 6715389545532692463640) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259987013) (lf 8265060178308352278580) (lf 57729259987013) (lf 57729259987013)) (node (lf 892973) (lf 108862791794726) (lf 892973) (lf 892973))) (node (node (lf 810733705035423876) (lf 100066497314856) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702322573477) (lf 7084324429206577840156) (lf 134702322573477) (lf 134702322573477)) (node (lf 1062970472097464460) (lf 14496235547) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7047159865) (lf 17181802604) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 1062958375522631750) (lf 10000343173)) (node (lf 990878240020267148) (lf 14362632278) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105565532881048) (lf 7527172388865490616350) (lf 105565532881048) (lf 105565532881048)) (node (lf 1728715) (lf 891787498379329544) (lf 1728715) (lf 1728715))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 9002983994349209714758) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 7084369458605781860368) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197744825) (lf 7896071249239915102252) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 118757188632596) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 10939990040) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384971407) (lf 7084360455804573614104) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729796874249) (lf 8265105215404137693238) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 16376004724) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421443301511) (lf 864785690951942188) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772796967) (lf 98966515908636) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223433) (lf 1044926383417786406) (lf 6510223433) (lf 6510223433)) (node (lf 140753999085758) (lf 891809494249029668) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 140753059053672) (lf 2617368583)) (node (lf 303139) (lf 7526956208386795044880) (lf 303139) (lf 303139)) (node (lf 1564827) (lf 918829986595848232) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 6051198665889813790732) (lf 6510338079) (lf 6510338079))) (node (node (lf 112709673787531) (lf 3285391) (lf 1153056759033544792) (lf 112709673787531)) (node (lf 24741897609229) (lf 6346382606463792283672) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663171) (lf 8264952088618760306734) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 10066984982) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 900805692213452828) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 7896107267041817853976) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1044945627757707400) (lf 8265105227498765598796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662515) (lf 127556503011396) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 11677319203) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 112160655638556) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 78074452492296) (lf 65426915254295) (lf 65426915254295)) (node (lf 3416479) (lf 8707745998485074772004) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 8560118003799113007142) (lf 77978150488493595035746308)) (node (lf 119307280507029) (lf 12215148598) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772813353) (lf 7379472335485979164702) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 8560027915313891016712) (lf 1777753) (lf 1777753))) (node (node (lf 40133852274697) (lf 3195205) (lf 9076843020541638803512) (lf 40133852274697)) (node (lf 1026919682631049378) (lf 7526983229984559317008) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12685058205) (lf 918844280247222312) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 8707610877302113878028) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 774702701744554008) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 8264961099116549947444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638249672) (lf 107763145932836) (lf 15638249672) (lf 15638249672))) (node (node (lf 86321931657363) (lf 900806791725080606) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412517) (lf 783712100156768284) (lf 64324987412517) (lf 64324987412517)) (node (lf 100344237589254090412032012) (lf 140747891458070) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781943) (lf 129756868477016) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1089541) (lf 3522845) (lf 972878686393663544) (lf 1089541)) (node (lf 1286299) (lf 13422362691) (lf 1286299) (lf 1286299)) (node (lf 4362543145) (lf 98966650126366) (lf 4362543145) (lf 4362543145)) (node (lf 123159866687640) (lf 1062946278210371592) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 7379382255801213173892) (lf 3391821) (lf 140750642348100) (lf 7379382255801213173892)) (node (lf 1035923583015338118) (lf 8264916043329066860560) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1564855) (lf 6715425585324827770924) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 1044931880103510030) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911371) (lf 963849490866397200) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328850567594852366) (lf 94568200896536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535120453641) (lf 7527136373262611120182) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497500845) (lf 129753513033766) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836387863) (lf 112155286634531) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 8264916049926136627228) (lf 101716973625493) (lf 101716973625493)) (node (lf 13624729743) (lf 15973179502) (lf 13624729743) (lf 13624729743)) (node (lf 1693418338057388088) (lf 17181868148) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11074117765) (lf 3375401) (lf 129754184122448) (lf 11074117765)) (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (node (lf 499739) (lf 7896125284738862252062) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 1153030365385375752) (lf 1810525) (lf 1810525))) (node (node (lf 24740957888523) (lf 3318163) (lf 1044953867785797712) (lf 24740957888523)) (node (lf 3154485291) (lf 105562780467216) (lf 3154485291) (lf 3154485291)) (node (lf 141300197695665) (lf 8265042159511796252716) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369543845) (lf 135249863294996) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080250834952) (lf 734173611149213724) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8781505959783715651750) (lf 7896017195049270280216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502125765) (lf 112163071557696) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976913) (lf 108863999754296) (lf 7449976913) (lf 7449976913))) (node (node (lf 118207768879239) (lf 11544059948) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508503) (lf 7379517370382741323804) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396644407632368042000) (lf 127555161251944) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248821441) (lf 1098975077108449316) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 140753864360052) (lf 4765048839)) (node (lf 1351843) (lf 5829873768000938803216) (lf 1351843) (lf 1351843)) (node (lf 855787295240175770) (lf 819754091852234792) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 53332555800657) (lf 11812306956) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 86321394720901) (lf 3482023) (lf 1153056760107286632) (lf 86321394720901)) (node (lf 11068316684945203691532) (lf 7084252369413516525592) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 11953832472922519257092) (lf 8264961095818015064110) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911015) (lf 130851950936086) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 10940022812) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 8265060162915189489688) (lf 3691421747) (lf 3691421747)) (node (lf 1663051) (lf 747682759421771784) (lf 1663051) (lf 1663051)) (node (lf 1108019665060905138) (lf 135253084520516) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 13745439023113) (lf 963865983540813870) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 123155772080156) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 91268592222216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 8781623046772594769956) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 8707745999584586399782) (lf 1335429)) (node (lf 101715094446217) (lf 900825483422728227) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 8264916051025648255006) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401673) (lf 792724803009429512) (lf 5973401673) (lf 5973401673))) (node (node (lf 79791760605864921497911300) (lf 3342661) (lf 9076897063737167347768) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 819734300642836496) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 13690830888) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 1153051256375050252) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750407) (lf 878287698908119056) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707655931444491223180) (lf 864774695634141208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127008023060679) (lf 7896071253637961613364) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 127554355527716) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339658901) (lf 918841536971112478) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864341) (lf 900805692213231644) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886871693) (lf 1441947) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913369) (lf 17181638744) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 1107986675215024184) (lf 4630585349)) (node (lf 1286173) (lf 13690830883) (lf 1286173) (lf 1286173)) (node (lf 101717107974297) (lf 7527091324072197799966) (lf 101717107974297) (lf 101717107974297)) (node (lf 761939) (lf 8707691939896383438856) (lf 761939) (lf 761939))) (node (node (lf 900803498022609028) (lf 3178833) (lf 1153049061109858372) (lf 900803498022609028)) (node (lf 22542605918217) (lf 95667175669776) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 7896017206044386557996) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 9002839848374808018958) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671480967) (lf 774708756306296856) (lf 10671480967) (lf 10671480967)) (node (lf 105015240155303) (lf 6715398552731947221016) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933703852101) (lf 7527172402059630149686) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307833036972) (lf 12349472824) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 30238650327047) (lf 123151745089571) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702322458773) (lf 7379481341585722294300) (lf 134702322458773) (lf 134702322458773)) (node (lf 13557612686) (lf 16510050422) (lf 13557612686) (lf 13557612686)) (node (lf 208914994659388) (lf 7231871364596804927524) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 13221798021) (lf 3375405) (lf 1044953872617767000) (lf 13221798021)) (node (lf 10551960982613777399822) (lf 5829855753602429288464) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 417835) (lf 8265105202209998159902) (lf 417835) (lf 417835)) (node (lf 761933) (lf 140746615816200) (lf 761933) (lf 761933))) (node (node (lf 42333143965709) (lf 3473761) (lf 1099008059235991632) (lf 42333143965709)) (node (lf 11745468587) (lf 7896107262643771342864) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231119024) (lf 117659287601196) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274535) (lf 8560027921910960783380) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316510998665) (lf 107212853018652) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959233624260750) (lf 100065759117336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119310502125705) (lf 8265105220901695832128) (lf 119310502125705) (lf 119310502125705)) (node (lf 202317522370664) (lf 129754720993336) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 118209782145171) (lf 963864884029186092) (lf 118209782145171) (lf 118209782145171)) (node (lf 93694038668630720082395158) (lf 8264961085922410414108) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 127553751547984) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 8560118002699601379364) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3473723) (lf 8707746009480191049784) (lf 13355786375)) (node (lf 1351717) (lf 6641530507245635469328) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 963869282075574312) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 9395896332) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 7895909108658213191704) (lf 97318390292621) (lf 97318390292621)) (node (lf 125907840344261) (lf 8265006131814288850990) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 6789140491931134230550) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 963856087936163868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7717969971) (lf 711654505716105244) (lf 7717969971) (lf 7717969971)) (node (lf 13758980235) (lf 1098963530357309448) (lf 13758980235) (lf 13758980235)) (node (lf 958565) (lf 127556637229126) (lf 958565) (lf 958565))) (node (node (lf 48929945346057) (lf 864790088797028387) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968418967) (lf 810734797835272222) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 108860778528776) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326217) (lf 9003056033251550101540) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3293463) (lf 1153040263003439142) (lf 1335431)) (node (lf 828746454143238280) (lf 12885426211) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655833) (lf 7527055295275178770462) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 9002758780282980319240) (lf 6510288921) (lf 6510288921))) (node (node (lf 84122371432583) (lf 3260743) (lf 8560181070686570725444) (lf 84122371432583)) (node (lf 30239724199943) (lf 963849490866176016) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309023) (lf 15033172008) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 108861181181966) (lf 1990891) (lf 1990891))) (node (node (lf 96216999387275) (lf 900799095143686160) (lf 96216999387275) (lf 96216999387275)) (node (lf 1433647) (lf 963853888912687128) (lf 1433647) (lf 1433647)) (node (lf 8486466154191170060422) (lf 7896107282434980642868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 135250937036836) (lf 1941613) (lf 1941613))) (node (node (lf 702645114753925252) (lf 963857187447791646) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101716973740197) (lf 1008892084880736284) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306960629901) (lf 13154607172) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986683961) (lf 135255500439656) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 1062957276011003972) (lf 2483200005)) (node (lf 10478164998020038606860) (lf 963882481382768716) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105565532897460) (lf 7527136360068471586846) (lf 105565532897460) (lf 105565532897460)) (node (lf 12765570287955020955674) (lf 7969876220142187741192) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 11476770955) (lf 3408215) (lf 1044943972181082182) (lf 11476770955)) (node (lf 57727112241161) (lf 7084360451406527102992) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028284) (lf 100067101294636) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 101165002326036) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187857) (lf 819744752580083736) (lf 1187857) (lf 1187857)) (node (lf 131404458762415) (lf 95667712540696) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933166948361) (lf 7896125297933001785398) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927727) (lf 14496956504) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 783720897659125804) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 8264925057125391384604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 828752501791981604) (lf 5436448841) (lf 5436448841)) (node (lf 17249001663) (lf 8707610890496253411364) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 1062977067220303976) (lf 1543577607)) (node (lf 87421510402190) (lf 6641512492847125954576) (lf 87421510402190) (lf 87421510402190)) (node (lf 1548459) (lf 11543085096) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 9003056017858387312648) (lf 15101304989) (lf 15101304989))) (node (node (lf 81000833945388945089052676) (lf 3162467) (lf 1153049062452035672) (lf 81000833945388945089052676)) (node (lf 15772016811) (lf 123154966773776) (lf 15772016811) (lf 15772016811)) (node (lf 614467) (lf 7084360467899201519662) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 91269531746326) (lf 7986798631) (lf 7986798631))) (node (node (lf 96766755192972) (lf 878297595318222876) (lf 96766755192972) (lf 96766755192972)) (node (lf 106114751766673) (lf 7896071238244798824472) (lf 106114751766673) (lf 106114751766673)) (node (lf 128106595131529) (lf 123158724870216) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852679219) (lf 17181376568) (lf 7852679219) (lf 7852679219))) (node (node (lf 118209782145159) (lf 864786796906020910) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730989123407757334) (lf 7896071240443822080028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 1099009161364930670) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293443) (lf 1153022670682914852) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 972878680488017976) (lf 11208417415)) (node (lf 88253503491431971867082756) (lf 7526974222785304559632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 499765) (lf 918834384642424872) (lf 499765) (lf 499765)) (node (lf 140752589652184) (lf 135249326424076) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 6420178589958019465240) (lf 130303739125901) (lf 130303739125901)) (node (lf 918844288368394372) (lf 7896125293534955274286) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 860233) (lf 96767090229270) (lf 860233) (lf 860233))) (node (node (lf 15944596496389) (lf 89620801191966) (lf 15944596496389) (lf 15944596496389)) (node (lf 16308936883) (lf 6715326497336932417564) (lf 16308936883) (lf 16308936883)) (node (lf 1679437) (lf 10403037198) (lf 1679437) (lf 1679437)) (node (lf 16443654324) (lf 17181491270) (lf 16443654324) (lf 16443654324))) (node (node (lf 48932092846101) (lf 12080021539) (lf 48932092846101) (lf 48932092846101)) (node (lf 7010591510958326464662) (lf 918821190502776862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 129751499767816) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162383) (lf 882802295128490022) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p39517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8e36287310e6615fc1d1859d0f7a47bc90d85970cd61e0c6bd86ff08c211b46db879d0fb20c4c1d88dca8fb30e2417283051b4a364490c883d0fb222e42e78235046204fc0a181471afe35ac1a080710279165e36287310e660e8c2ce87bd23de486c23687d10f06165c6db879d1b35486e36292151b554866133803b0d5e0a1290bc55b0e0d485637187088b2f12241d884cf06250e8e36287310e661f042cb91ed07460c2417c846f0ecf1d9c3bd5213801e20ec47f87d28b3f116443f8509922221ca1d1c6c50e62165c8f687c10f7a0e8c39982e50b3e09cc22f82d705fa15cc284521184ce45ec1424905893212ea3f3c9050fce234c33a520f88ee12f2906c78711ef24243d687e98fd223da905c4790f69482632987b28a13168c32e87d10f061dec268843507120ecc8af8699055a1c2431786330bba1484288850889e3136c2784509a4123af479c8f0b1e9239bc79d803909b61ab413386d30a11482673c8f771e5a3c5c7b38f9f09ba09a436f803b0d7614261428509240f20ec902c8ff1131480e7858f4105723c8a900c7011e8147b6322864b0b45167e2cb87c10d8a1cc439991ed0b3d002600480e0a3ff099c14051ed8d8a0c342378767074e1df22cfc313091246b43e845978d8a1cc4399830b0b2e167c6cb91eca3fb01dc2db51fb88fe1ed28fcc0830b6d0e8e36287bd07461dec34c870923ef36dc6d4879b1b550e8e3e086c50e661cc48fb830b0b2e167c17f83110d02193423787d10eca13441d1877ca3ef1f043de86c50e621ccc8f886990ece46ac32e87d1091211bc17c870923e547d626d86ad0a7213c28f9cf3f1e821e6c7a451f18d8a1dea8f7c6c50b2a16648f6c77b23d71d9432651e987261abc01f8282a3cf0b5c061813ca3cb05ac0cf410d896a1f2a084c109002604328f1c5c30295448e2569122a3af475c33a51e18f221f228efc22b093e06b412a51dd893246ea8edc4830e561ee28ecc67723af12fc8eac8d911b6221a8e9c23104c1474616b835906a5473e32b8725222947363e785ef89521f2a26cc669045606bc12981a78bde230441a41a1834200540d344d784de012436683b1052502de26c845b09ad02d605b80110169419602a84fea0b71fcc3ebc00f0fb21f5a82bc35922c1208e47c8822a06f415c818879f20c940be81b902f0f3a416a81bc7a70f3640da8e4c4b30f993c9e36084fc9d3f017c030806300ba016c8e48e9f1dca3cec793833904e2471c7bb91cd0de63df43ce8f4f07da0aaa8e6d1c71eee09c440a82b31e9e0ff43ce8f7ca3971abc14051c9828e017c773814700c2017402d8f3d1d423ca419c86f5238e464c40a8f8307fa3d443ce8f88902b09c41f682b08fc31f8440a51c784e21ba415751c581860d0c09e51c38d7e1c228e0c6f10ec60fc43c951bf870611ba8dec37b080146ee23c84bea373008c0f151b782d6079a8dac6c70b321412407c901101d46ce36780570a0122564678894a363240441e51af8ec61e4a421c16d08dd1f963f28842902f1f9440b40c7846a031a8bfc337066611ba462c8e7118920c68bf8830a35b19748d5c5730b451fbe41c86770fde23728d4c02303d5467e8cf8830a34f0acc37786f30f99469637982b0a34705c40f051a182d60782881c65f2205467e48888d0a33b1a7c3be4b0f86b22c3a8cdc5b31ee546668c18676a32f08c409d8262a2fb08bc8be51958e961f2a8c9c2710dea0aca8c8c48b09a9463e24484d28ffb23c43fe481391ce204a8c6c7630ef5462e32e85a2a313240444751878dea0ac245ec9111179461641488d290b3241c42c5183a222234a8c0c8bd22ff244448148c18fd223028bec6610916092a8bdc895119e21028bcc48922ad44163309104a2ef1de423f87b6a2eb1c54399517390d223e4484517185ae0d3a8b7c6e50e0d1c4638887a10f463d4a388cf550f4a3e32387c70f0d1a1c428b6cf5b1f261e9c7ce516b885209e478651698fda24328b3c0c90e3e455a8b2c9050e4e1f9c475875c91db02346f847eb8fd623b289ec4812279458e888914ea2c31224268514f88fa453a8afc43b220d45762348356a2b703f4125515984e609d4237515785ae0c628aac1d10441454e380875aa2a31e5c3ca8f8ca29f196c8a6c7790f6d449e24b9126a2972204414c9071051452689884baa28f05cc1304867920e219a8a2c4e709d219328a1c0ff050e0c6a8a0c41d1ea5444e889875ca27f1c9c179513d8cb61c9c3dc513b86f644e616b848d08dd44de114865b047944d62128779097644ce3da9131a2222202897c431084a2d22896c48f032e0922895c24b048e123c0d1512985323c8a893c36f07b5449632d87b6a24708c40e48260a2431b2c281511f9076211647f8844a23b044c74d48898fde222246fc7d511be1a2a431c8ef10c5446e19788e910bf244442f511982d600b288bc23104c544563ac87b9222723ac888c9071209443e115849b097e095c886c87f22172444418510981920c62883c48709a144161178101220712441255101893220b623b8229097e0354443823f0fdb1fb441650ff8452035411f90fd829643ee41489071009130e34f8697046209840e581c90f25092611782488983130c22484c0a1f308a432a8477047919ee11586670936095233cc67b0c6a19e287bc417092e130287ac5790b69) (q (ReplayFast.packedGroup 6 0x464a8d9c4e323654dae234846508014da60e0802ca6cf055c05651c1823a00b218ec60323810c5e18b845f06394d9632185b8a6c71b2c6e5536182aa02b29afc15525754d76188846e89e70104279535b8046040a9acc55709ca17e420353578e2a1cc295bc6430b6d44ee36392b686930da489c836a868b12ac89d42b180ea09c491486ef068a0d2415853558712068a9a9c07525b5213643e884ca6a3133c22352f9857a4be29a7c0bb02310ac6158934d87c211ba9a5c5730b4d4d26025855d2529469613883fd23494d1e3eb889aa68b191c306534384e20fbc37982aca68315cc2da533f84e20ac415783e122fd1ce63308738a5b709c496d44f389b61ab4279533da29612e2995c4dd26554cee2bc8730a6730c2c1b5533789b613ca152c26905494be613486d725f14b9638c92e4a66b0fb4222523b8daa48ea929c07f04e20ff492953338d8a4632998c6d50a19461e1389186a65f00cc0fe8098a65b04cc016532b8bca143a8c3c3ed230d4b6e37992daa6531d2c8e45327a4420262992c65d263d4c8e0b381f3037d4c6610b9318a51b0204946532189ca0204301851e909301ac424400b8016046a98fc5730c994c7612781e28fff23fc3ff52f5842a4bd298dc2192633011c05952c58d824b12281c4e300a2140a98bc0b9023521ce488887308b14c56183815aa62712341e043eb84d20f141f58435054e0c7c1b05311a5fe4b9a987d30d01294c0e2f2930281371af404d530d8fee21f4451850b89ba142a981c4dd05761b8498183cb25914b0603792c125914c2e1389186a613082c05952bf80de4afa960d2c110994c1e35f9214a60b138c2815303a55e143a980c50d25ff046c401889ca5fb1afc96ec6e50e11223e447890100de4b7297dc04102ce13cc0df888d103323fc40c52f987960a9297bc6470c094ade2718051256d4bd62fe92f387e20792978c33508dd0eb61d683a108dd4afe95f92af01394bbe2b985b8813b09a404e43eb87ca0fac18352ed8d821c22130c26124ad4a3637384e50aaa4a32975c339238d4ba634d869d00594abe95788a0a56f16742804899a56e2262973c6d90a194b9619a82f901860b8a1fdc063257d0fd61fa83fb08dd238648088e10d154b8e13882b0a5c31b9c2a886c10e194b7e1d98780a5bb226c84b52c3a5860252920c26900c2027636f924081371c5439a40018136000404e52db87de0ac296cc4db006e13ca8dbc20d236d4b1627192c4a54b4a9439852d7825a058296ac82910654b4e16f846ea5a316cc0b05221a442223a967c24103494b3601b92a2a58b015496252cb8dd21c22964c2690dc20a92963c6e910294b162ad8502a5871fdc960c87d1146425a95fc4dd0dba178c28752bd8676471a95dc21d01694ae625a91d2a56f23fc3f88098860f0c1c17b846ea56b462444d52b380220074958c3b303454abe467884a8fab1f5444652ad8616167408352ab8bee1932954c3070482498a953c733254b1a7c3bd52a389b61adc2794dcb89ca154c6e552a18ec61b2c353529f8c661444317529d8d9647ba890c4e322414a0e1ea9282a537137428781bd103a227a94cc6dd0bd2143a94bc0990feb233c3fa5295842601cc05944078de201dc28f4405880a118c2035293808a054492a52918d7e1c328f4c26723d14a0e1349282a51f12a48af480391e2200a946c5fb0a3d4a2e00a801103c14a2600881e2a50f09a415d82a3245a0262942c6a50d320ce403d82aea5071b5c03582a4909309a40b381f107960a940df8849103b239c40e43c38ac202d21dfc3c308ba0efa940c5110c09461e0419186a32b12cc8ca527f88f2120c658527d895e1f2293dc045015a006c08341e983d23afc0fe8f5283d307ec1008ec683cb07a400e81e4a4f310849385277a4ee49e478b82c11ea949e616282c71e1949de6fe8df3058637b293ac26f009e0a32939c49b0cce475a938c433085e2d1a3c1c5730b6d1dfe3c186910efd1ce601180eb22551cde39c868f0e6d49be32e85aaa4db195c06c91db0e5649ae17992699216216e477885a818b16ec2da80c502792176445885ca4cf0b3c19752658d9e0a52931c0bd020549863b1877c84c7118422d8262a4bf04c401642b3895a12c4159525d89560ffa92dc16b03c50a06133803b05da0a0292cc16b0345495e05e813ca4ab02f40835051a2b211bc3b58386a09f413c828874d2099142622c85091205451e11891470c99494e37982b2a4a3197434051d1894a4742927c681249b190c2da524b89c61974282487b88b2222c43d486f91f221ba924c4e30d961412923c315063a0b6408251978962465a125c22f049540de05e8104a05f40bc81b524584e60b6401652439aee1e5c6b9521f80c6487a920c3cd054948fe25284d0a47b049c0b0523b8fe21f563ea88990a19438e00f86a6a12f1b84286c4dd0a1913f627184fca10f425c3d187a1210d425e84b87a721c548e626e806f0a1d48de271804b0a0948d61bd846ea4670f0422350838f321e5c841523180aa067a917c2710dde1a9a916c8450fe148ae0b985f70bb548a63778075055d489e03891e6a44b1de45615223812e20f641e922192021fca45bd205116d487e26e850d012e487644c88ff0fe1486e16b834ca4331d2c09e85b6a3df138c2ae8dcb8096140a3ecc6a70ed219322cbc66b0fa1) (ReplayFast.packedGroup 6 0x276387809d09e62b5c6498c7d0e023c5a649c09d1db931f663e938f1632324c0d78bfc98fb2c6464981b118f94ac622d84089fcb3f9408d51cb80961b042804ad789e618c456b4ef98d8247ba56bcf13256201dc8ad937889e72b5c8e58ef909e60274387804527464d849be53a3843a4e8a9d0c48b04914e7e253825c95af027477c91cb15ae13cc9b0c1571e152b5e789913f15ae4e9c2e68d60a39701dc203915b239608749b08f0ca70f0304082537b86fa05da8e5c07722b6101c9bd4ef99e263be48e5537d80ea02c277ccef909e601143c184fea50f0e040bb4ef989e601149be4ef7a50e3f12279ce6b1e2602749cf84f3043a472c77b8f0f0b0e4adc8d58d589def01dc203915b22da101477b8f0d1e2e3be478451cba3963c442918f0ea39701dc8ad8f0f0a723c5a7f2c8030fb513ce2798e989df74ad428744f39e2613cc9ca939f1fca027478893a51ab91f5601e93770daa1f52279c4f3042e3c4c9818efb273e3f9404e85bb15ae3c3404f815f24da4e8478444f3a73e3bec78993031fca02742dd8ad509e6057c7eec33b245122a645488909df74e7c04e8077080e45b47ee4ef987960af463e4ef79df23bdc3ce8efa9fbb13cc10b8fdc89e73b7478a80651e2e3aec7878e6b1e1213cc0b3803909b602ec13493869fcb472c03b915b1fca3f8c29c8feca753019c1348ebb1cd63b740b3803901761f5a56bcad7274f3c449d2cf150bca3b729cfd397273d4e8e7848f0d27434e841e58edca7434e8415e8f16a7434b04788539f80964adc98284ff273b1b1c9a5539b9e2e1e9c78653999faa3fb415e8fbaa72f012c9bec07726f94e5603b915aa7271b8c2dd53918d824c129c7c4ad04b94e3647185baa71715dc06353898fbe212a9c2c58709e1027604e9384a6eb1af4385537380e6469a04ec09d26e601149ba8f12813b01cc04e915b26e6012c00a8f132396084c8d353878fa6223204ec09d270b01cc9b99383802a469a04ecf1326e600540258045013a4dd60528ad526073a640a18e6a9fbb4c0c7ee409d80e63f949ba932122da469c10882131faa02747f65375a6ea3fac29c8fe09fcb150c29b8fe4a703442c12a537f8dda147a9bec51f0d1a4c129b9d37300e602cc1088f0ca6f73c5c78a879b1e3d4de678b85431e293f767ea8fdd0f363f5a957d2af25914dde2c391f4a6eb14b42918fe4a6e701cc78980b3252a082c981915b0b764ac4371870b1d76102c35f83bf1e3a0e5c68e53678b0e13ba94cd299212d4d8678b879d1e3d4c0e78a87a71e2d4bee32385b6a5633c542958f10a553038c016512b82d644ac92d52a18cbe123c125529b8cbe091a94cc8a3109a0a8a943cfcb057a3eca93cd3650d0149b619d92178dde0aba8e5d1cb1fd2148c7f151cb8a6e14ac7f0409d9f760af404e4eab896a445a450c813001d02767558fed1f763fc403388a10139469e0f1912b83ce12b488b48a18dae019c42588a122563fa4296850ca2db1bd428f515b8dce147a89fd2b70d0144ae990879d1fe1449e0f992faa1ff01b494d508380c24a1a488c22f2255241e24090fe920301bc98148ff890649b21d1c715074523e613891a691e3120c89f47118e2245b2477c04526cd239e038936091cb086c95848e38dc61c2a46dc6bd0e1123660a992a8919f138c95048cd89ba4a62465c4b724f123263ca9082918f099c8e548bb8d82485a11ec22904790946115825084af08ac12b48b38cc2456a142c267050909fe133827e8507099c141423f845208fa11cc229047108ee114823a89db136c27644ef89b613ba27ac4db09e9222e206912684b308ac12c425584560952129c22b04a50a9e13482a68a1f137428742a384d20a8a279c53d09e521c644588709073222c41c482f911620ba404c88b101121d646d887482d3236c0b448b191b6236243ec8db1165209646d88248fc721f43f147f790fa1fda42ac8cf10a91f7e46787de9143233c450481f919e207a457c8ef1161229e47788a690a723bc429480791de201a452c8f9114921a647c886890a323e44284865920e21923eec9070fb922ae48388ae90ef244443b486b922221aa1bcc8e706f115c64788570915323c445d47fb92021fea3e9c8ff0fa51a2e472868a90f3238c345463f919a18fa43bc8c70c7d21d6465863e90cb232431f4571915215c242ac8ab0ae1116643c8458901721dc22c47dd90ea11621bcc86506f10b5642a82d482d3202c0b4400f8fba003a3edc7db001d1f4e3e9800e8fbf1f7c00747e38fc6003a953c6c5254d4dc634f8732a5cf01a497352b384364aca9b7c65f0d014db610e83c2a59301bc964440789ca101a1fdc53307f50ace13882b2a4cb09bc932522984e248a2140c6b5050148ae274922aa12f01bc84b51e9858647a2832c4e320c9415e2529056a36b138c8da4f2789c63c9a40ac07f1029471603d91c4a20708bc8814177846605da171c27305c50abe13882ae855b09c41564245845e0912123c22f048d0936117824c852b09bc14a429384de0a4a147c26f051d0a461378290855709c415544ff89c613fa282c4e30a09147e272851e870f09d41c345db89d2176a146c26f0519097e118825e84bb08c412e5125890a4492280c4e30a01469603f91a4a6431bc499052c780fe4b1a972c27325c94bae03d92eaa3c312bc8f051938106))) (q (ReplayFast.packedGroup 6 0x1aec74352cf809a4b3a7f0c6cf00ae3f829f2c0530d9a0edc14953e3917e17aa2cdc59b27c3014427f53df8a9e13fa9eec6cf00ae141238dc71b05c54f6e01b8098a7b305bc2ed53d78bf6153c8b653d587620a4a9e9c6cf00ae4c129e8c5f50c994f3e1008000a79b0bec23753cb80ae3f8a9e4c05522414f1e2a89304a78b16bc32653c38d864f061d78292a77b0e549de53bf8d7613c29dec6b905054e1635d93848db31b640188147243d15d62ba871ca7770dec20153b98a421c3a9dbc6db05454ed664987f0a767020c99f522d8db601840a28327012e48b415153b18dce1c362aa870ca75f01fc7f153ad87d211129d4d3a7267e1a341498291073e0bd48bf846f07ce0aaa9d3c30107560a329d2c6f5055d131617a846e867b0cf42628368a73701749739399a43a02529c7c07501654de63e987f901c10f2e1e58b14a6cf01041c98282a69f01ac1e582a4a68f1b34149532b86f612ac201531d8d1a0a42981c6c30ab24be6373870ca56703e42d25217838a05da8fac1c3248947060398211016543fe02480751fc53fc636182909fdf1b046e54fed80861aec99b83931fd7225c3f282829fd31aec8ff917b266d3f8e37486c31fc34b8c1578293068a0a427eac6cf05253f4636782909f8f3f742dd4fc5809613fa7ddc30305213ee6039821101593ede26e93470fa93b76024828c9da746c420982829d3301dc2ac80b09d17012c2af80b09d13065c247866104913a1e021935505053a1636b82bf05453a0e3f987f12362211414191ff05460a9423d838d059e12743ee886d07b516ae03082bf265d131e3e884c70f9916962d286430b55362602084ee95c31bd409682ae95a305ac8e0925a953f0d2c90b48e5805a074c09e47d580da4caa38cc43909a1000e0018e9885ff0bfc38c84ec8dbb19d443288d289d70dec1dc43eb8de60aba16fc2df0d4d027632385b88007000c04e8f1309d61f549a98f1f07d6158478a8797109e3c721f5c0690a424d4c78f86dd0a1a226c8c480751e2e0fac78a855d043a3c3c2798e6b11de3c2a3eac4eb1e26141c04e8f0d11ca158478a879f0fa923967868f170f3a4eba427c6bf2595178632585b68b071a5c39845818e3613b605f82e289d7027427684ea87d70fac78b44ed813a000c2768fc70ab23f2c3d3879b1f8a4d4c7e844ed800601d493684ed0b7602742ac8f1689db000c37b83eba7361e6c9a98f1e82cb129c88b41118dc6236a001cf0b1d323c2404e80030ac23c5404e85211e26059484b889b2312000c2af811102ae3c3c735803d26cd04462c1809d0a42059484b889b2312000c2af85590ac23b4c1f585811e1e3b749d381111d76178478f86e51e261c2435486bd09da161478c45e18f2e3c7479083b326a1044637084dd00ce09a40b381f302211606769809d0abe15642b086f70a42021c2c08f0e8b07027400185611e2a027405581ed0a42059484b889b0dc2137403382690006157c2ac85610dee021c4728211042e3c3c2c08ebb1dba4e9c0b3811180821f5c08890fe8b03102c2c08613271e2a7a2c0cf13116e2a742c185810596213c56885e50bc2177c6c4887695a344fc57048e5813a000c2ac83eb87d61f569d28f2087d71e7c3cb8fdb260e16ea0b2c09d000615647884003813a4ec400181650faa3c2478a8f17013a15742908f13212e228c426889b0dc201a426e8ad1027e050c9818f0f1dba3a0c02288ef25f2007478688e507d52b4604e855d0a423c4c84b889b23123c3c2798ad102ae39aa568c09d0a423c4c84b889b231201a4451884d0aba3c3c27986e109ba2b447868e85008e02b495983eb9b2239ac78e87951e3e3c8426783ea9d0b3c4c741d18927523aec02091f50afe16149d64ad78b0a47d2568c2bd2582107c52c47d59e1201a429090971146213478a821d26f23c5a275c4eb1e29059604e816509d7155c7884165a7623c52001d3b1013a148478980731faa23bc9818e8700d22b440018fbd0faa3a0a001c09d09d601a478984dd00e623bc981852104d21b8484b889b113a228c8c48803109a3a2c0b286ad0232000c99b4ad195a23eec2ae8fb695a301a428384dd00e623bc29082690dc2425c44d889d1146200c4268e8b15a215747428165269d2b4656b8ad127313a1e7438fb90aae3eea743cfe11faa01cc13480671d12155c7438fea9d13019c1348fed263a3a227f0cfe30aae3f827f1cfe90aa63f8a7eac21304223fb47ea879d1fe63fc43de87511fdd4ec678b8f130f364ebe78f8f210f7a1d4478d53a5a74a16ea45bd097116e173a9d6cf19061649ea9c1c31f06c93b4e039938287d711141f584469ccf12bc2374165a312019c134824f03c6079492d8165078a0a9c08a87d71da63a140208e669da713cc01c8ed29dab133c1b44e87a63a3a1a568c073042223bc74480bb0232093c0f1925b02ca4eb476a4a9f953e2b4416588511daf220c2604e8b80e623bc74580bb0232093c0f1925b02ca3b5c9d6c0390fc54eae41490f8a74b1ef478f43e387c6079a9d1c06b25f14e3e2678f20a63b136c05d84f3007a4c744465383a70602b298ec7ff0fa604640b2931ca6f33c3497c8edc9fc315747f053778f7a16ea9b0c041266d324e902909698fb19742d04ad79fd23eec74480670176050c84b92c1113a0f1440181e5049e0462279c03d26ed) (q (ReplayFast.packedGroup 6 0xd6c38492e9055e55f46c8554d846608d4aa655498c92157c2ae95490aa6181c138957d0005560611982350d421a8c016557f80ee365c47385e0aafb364c15c8daaaaf7365ca69c30529a555e6910932ea7ab1b349ea5577911a0c7c42282a2aaeb1b0c3855573907a47a2ab8caa501ba2b0288fd11f23fd55be294850caadb0114058556b846608d41388083005955a693685b8a4471aec021922323fd559e3258235046204f41a085b4aacb192c1178645046a042408180510b41000616381f50001558e3738708aab30ce403d926d2ab1558615b8096aabf01540d255358a5e54d2aaecd93057e36aaaadc6f10a3d556632593a50b69555e0a38d7aaaab11dc32a9272aaa7196c24287b8aaa3443425e53a581064e9236cc52f0db12286450818a920314cc480554f83ee1794a03554d8d261a54016554b89ca16d2aa4c233046a138c025802caa8f1fec07055458c96550e08885b489df4624277516fa2de1822aa0c6970e0d0a560298294a60302ec980553f8a9e147a287c0630a1d0ede1db81a4a45f1c549175399846608bc0cf48cda7322332a9ec233046217ec0f1553b850e0c4aa9cc2bb04020262974c233046a4ba2a9bc6e70b6954d62a385b31ba954ce2789221012d542e333950aaa63126c25e552f835e094a7f0c6f501063f82a96c3b1051d54ae06e823eaa53194ca41486f897a21bc44155278caa50eaa92c1d503b600b214ac3b70529548e27184e70b415486046814eaa3f12b40ee91d28f031a643468780aa3b12b40e4825caa37072c12f55198396474aa8bc4ad03b20972a8ac6552a0d544e32a9507230a19d2a88c6552a0e543e8c286769013202446e550d81fa0932a85c2572a13467c33a5345a68a16f2a83c48101aa08faa82d0a91ca614a485f55038a7614e473050afa15e39142a390b6aa034f442db54f388ea126ca7954ff832e0efa8cec6c5233a1cca14ac6cd052953f628e85bc86ab1d2c1a8c35508ca0d42a6ac48f29a9476e328944323b5536e3c894daa9f7073c11254f98cbe44b2a5ec77909061c9c3da8909121621a442d94bca9ef03240bc929aa9eb03dc12354f38e4e44d2a78c4a90f9e5382a39c36f28e553be37982aca9db032412254eb8ca645daa74c2cf11fd539e2eb8176a9cb14743c154e38c821822a3bc65f0916092425487cf28ee134aa10c42928415386243843b09a5537e03d82aaa9bb4c848b68400a9b7074420154d98af6031aa6bc4a506ba1342a6ac1970489534e3648290a9a3196c39394b70f71514e0bc9452a9631294a5854cf8cae1ee2a66c7690bb5532e47b9124a9931f3c34254c790e6215c17854c58cbe1a12a61c07f05555306364828ea97f0a641945173a2e60e6aa5ec27905e2115c1cd54b38e0252caa5dc1790c1e089aa5cc36f08260e6aa5bc2cf1206242c42f885b0fd60cac17882b90ead52d607b917ca967023473054b186ba457aa57c2cf05e552b639586570f7552ae32b91daa95315cc2d054a7897611441ce54a5a86e2202a51c78707b552462bd9490a9430aa492e549f8fbe21e238cc4a30e31527647987aea9371de4a3a5499916223eaa31c49101ea09140c781952832190c04f802d248a518c0aa80c6a92703c4a49549785ae0d6c096874b09660d4aa4ac4210975524e072802ca9230484063548f86f60ef2a46c6c72609522e43a890ca9131e1c4455487a2921edaa42c725290712eca40d1310f7121f643e858ca8ff03e40b1547d8e021ebaa3cc65f28f151ee0d48220a8f3440c124804d01d2063c016547784361a0aa3ac36f28b711fca2d5473893e19a40dd878704b20f6c4378834a8e30694110546f855a464c3a285baa8db1bbc156546b8cbe0922a32c49128c951a615b9004a8cf222447e54658cbe5062a31c0f5048a0c64189819528bd5186189945f8d920a4aa2ec70105324092a2dc39d10d224243db54598e021d72a2bc4850cb61c7c3dc5455832e0ef2a17c48906b250baa29c7710779514614c83d8a89f189c341544d8c4e1a02a25c07b0059512639287b2a88f1de468e54458e021de4214908ca88724344588670a8831c9c89e943fa4d20bc2405c36f0532202c431832aa84b12c4a12543d8c2619e2a1dc181047950e68b9839ca86f44448bb5295a5164a52a1ac3c1286711a418a543189521f3c26a542f894a1352a16c4a506a550ae32f93a0a85306c41ed542786de21caa0fd41f0b1d50960949116a8471ba415654218f561fa4484541f915e20aa43ec87d12195076366828ea837242c4578590a83303d412554178d8e5056189941385b61cc2a08c6c50efa1a7c3985107894610d4883540f80a60a32a06c6c3051d502e32f824aa813128c21c84d2a3c70364089825723c6201c41b540780c214cc3708099243a143aa02c20b24b5500e361940180920a429ffd3950ab2074405953958ab24e529fec1fb26ce20f400053fb80864ef48bd92a2848701340d2822f0486193288cc07922314fe637082a2a7ef1c6c23753f58d5e00d43f987f12362211446382831d0a11ec16793f49d3f026474f8000a7eb1b5c0308e85054a0dbc24e93f3865e218c40553e78b8a4f9a993d32725454fc62ad9304a7df04fc90f4a9f80f62a7a9f6c6c324294b3e02692cf034a456495453eb806614fc99b53e9809e0a429f3c88f09e14f0e02993c29d0f) (ReplayFast.packedGroup 6 0x533e39294ceab37196ca8355998e760caaacbc5150b75565689e865b22d2541aac9c42d098156463938fa6ab1f11a418d558d874a0c6aac5c31706360b5c1b4558986da0ef2ab7c32f10be21faa9cc48f0491478e25091e2a7cf172c9f35441890a5102a31d55928c53a1601f8e84aa5311e4a9453b380c254e29cec6f527654c4603493108e73004c39c4dd58ae64e7235cc6b91ba954be031956ea9b712bca6d54bd8cd254baa2ac429297950ee2479454a70b11f4a1d4e9f80623a7a2d5c5490b552b860418ae0a55b00ec9c24fe980863fa21f1c17107c508b602892ac82d308b40b4437984da0de216ac26b05a915c626f857090ab137c42a5587890254aa94bc485252d54f632e934aa77f010c9df53f980de4fe2a56c0812a794b3629f92cca5470104951540580e65012a0cc48329594f5e2489418a26b02049eb48d9809a2362843c4792269421684387950f3a1e6c84248b3845e22caac2c6cb1bb955ae272956a9fa3015c7e851cb8abe472a8b6c08322d9499602b9264ab07129ca8c55818ca2170433b552b8cb254aaabdc65508fa187c33a91852a4d514e242865b1052444411e9453224955a623a84b8a1c719648715567896204ec12e555d8de217fc28f539da73a168aa3cc49128f1556607a94d4aa931f448ca55438cca195433a552d8862130233fc65d0cfd069e0d38254914302ec01c88a0a89719a40d78254a86704ac0ad53fd86be13529b3c12b222d4cde25a87c8a5d3072425683fea54b0d3c1a980bd28954a66246943307754a5e32d823e9d0f3a1c2dc524380aa5232903c661049545be3f78256a1c7035c11f4e87a4ae01f42da45998ca219da1efc5950b3219321eec3df08a20f72159c2b323a53a161cc818a9bc301847424ddfa3623a1a6eec0550a09376e02186bb266d3766039816b0416079a6ebc6c5254937561cc82829b871aec6e14dd38d76010c6e94dc180de37026e1c0431b85374e95183991fd5374602193bf0afe4a926e4c02121c5370e278917b23fd368e6d181fb252e21026e0c6e1253136fe39880ff0e6536f635d93fc9b471aec9b34d8b8d8e01442ce85048a1b481c2864d818d5a13c26bcd1990f71002e0058d969ae3013c6d1400b9b5a002c2338d791ae21cec3e64d7d9b220adc6c94d798d7a4b726b8c11125f235c435e91f91b92370c6ed8de105760c146e9952d0f2e377a6bbc05329a535ce02b94d29ae335c435e87090d321dea6b8c73523f21af496e92431af1002e6d691f90e6a35c400586c9060a54b46be955d1aea35cc3d08d769afb36b40058d7129a6004423392db103349b43e6400b8016560a1fdc07b2a91002e39a8dc71b7a002c008807b1b020fec09f814122de35f21fdd1f91ae21cd46e38dbf1b1636f46ec800b010637542f285331b8200d40fb805f261d002e8fc8d710e6a371c6df8d8b1b7a370401a8dd903ee017c32492db1bba18246e8800b0fe20254290853322da3752005c5e703ee017c90287ff10320fec6ea93a526160c7c19c83c51b02002c0df4dd18e6a371c6de813f2a9236040a28dd69b7f08cc324823100fe46941f691870c0a07aa6dec2c51b2135c639a8dbd1ae2559c6e84d719ae255ec6ba4dbd8e6a534c6b7801124da56026b7cdbf1aea35bc15e8d709adb36f46b68d6f056a35c28fcc7350c964ba48fc86bd2a854ba6325864529a60c14027805725d147e63258dc72ab255a432591f91b8d45be117823522dd370e6e482b71b85550e9d89542ab03192caac85b8a73301549cc4dc79b8e56046ba4d8d8f2210226c1c12d009a056a6c0cd83058a36026c5cd8d058a362aac1c7351ad555f62678dba9b8b366c1638daa9b7f55f4ac14dbd9b7e0b0415d8dbc9b7f371415b8dbe9ba337441628dbeaacf0b1cab34dc7ab0a371c15b8dc0ab0b0afc1628dbcab07374415f8dc4ab0335bc15c8d6caaff1b1c27e557d858e0aec6e3557b85860b1c6b655679aea0b046e0554d8dd24dd2aa4c23504620ce409e5545841602b28b7c30b0205368e364830f05211cd68b7873525f2364a39ac7351b360ad46d151f7a3ee0b0c15e8dbca3ef36fc15c8dc4a2df1cd46cd8dab0586368e6c88db31b2d1cd639a821d1b4645bc96d91f725f31af4965516f8e6a084410e86492a8a4be435e855922de4e52aa2d54525f14c060aa8d969b4701c403a80771b464be66cb957d1b6636426d1c64b1b451cd639a8d969b4704442de47359b661cd411982311b0e01cc0f181e107e20fb46c88da32af936ce02494d29b471c3c32485590ac2181239ac735005e012c0248045008e368c347869725f20b943968d7b1b22367c35d8da50b0e36cc1428841112a4efc27985210e1636aa6d9cd8507120e64a088db2a5f34be439a4da38e6a368c97cc64b0096191402292e98b461cda919c6bd25f1368e39a80111b2e011c024864525d255246d184cf285e1a1415780b51b2255342b0957c9b4702d42908011008a365c023804900960da418f8d7b246655342ab85611b4636acab38da500da1b546bf8143260155366c28da903e6369453485cd16e548ce325846108d6462c91955498d1a1cd4022804b23da1cc2974c735008a365c025864b0c8a0d7c2d18735008e0124230846b24671cc436292328e6b06a432586452af6365c473957f016623bc05692e92b0255242d1954d0e6a)))) (q (q (ReplayFast.packedGroup 6 0x37ccb56d28b00e602b2b3ac5db0c99052694b90fb02914ba697482c105763c22974cdef056a37b27c8cf91057a0aec6fe4f919e5a0b1c6f7429dadfa04fc118829d06f60ffc97481dd2d922f5e246837b2ce21004269878f0f7a456423782f505f20eec3178bd7238649da5ebcb2113763284ada86190d7e14367c78f910e9a3e3214ec2312dfa0a74b3a9707142a284cb5691d317ae1c040e381c1090a5994ad08d410a1a5aaab83d5832dca341c20e87010f0e3d747aa97018dca1e4c3488708aceb0a744dc89bb04625ab48e99117173e071c0e095d52cca04dc286c469091a0a1cb2a80ff06361b143b3429d85ca0e2409f9675168631b4677808d083637cc79280b523a60a7414d85212d9201cc1be80ad2de600bc143804b1e1a3d3428886bb050a14347a75675ae02327cb728b59011a10cc6f955d5890a08dcaea91692ce95c161d2846eae070df42375701ae025b946a2570199062c8409f80b50a421234172841f23a601cc05688ef050e011c02582451ce23c347a696ff973e035c6e156fd827e0da2b72c2992dc95b2624680732d9202b2b7bc37b03925bdc97456fba02a38841608fc2ad57474cb559116adf30b0c78456f788061bcc157807b04b95b2614396c8adeb1234143819b07710fee1fd8d7eade701cc0f356f18e9645c26b7cd6f05121c22b77c4a909a55996246846f2cca0664922529985124a62b76d46d29de1f1ab75c01503cd5ba61a9834d0dde5b9e03a92e2adcb1074792564b81d2592ab71c01b02095b860478dc2adbf12dcb3455418d7a550439856dd9a020a646a056dba5163ee2b6cc1ad07b55b5e32b85890f714d1603f9344adab0404b1556d3a5f6181ab68d4ef23260aac03f860aad9f385415c8e60ad9b06b47705603a26e44940bc9602ad970ca422b83d6ad93011c1dc56c7ad76079ab62d6c5085a105c64156c596b2105459056c386761002b60c7d11ebd5afe25a88f8ad7b22048ee56bb86fa05ac1dc56b988d20f02b5bc10f065d5ad623c87b6ad671e443e6568b88c65a2ab58c64b0e39563e246958f07715abe3a391c8ad5b12d4a6a91d3222e03ecb55c1c1026d5aa62e28d66ad4f1cec3ab56a58e9e052ab51c6ff0f615a863c287ccad3f15e43a0871cad3b14442b2569b82260f42b4cd63921c55a5e23a96958cd2443ab49d3292bfe1bcc1a756918de656eab47c1790472035466c473d8f0a4ca2169c2d30e7a0cbab46c113221d5a2e1be966aad1311dc871568798da044c6025685842a474ab40d681182d5a0e3e88f4aad0356545c5567fab2a2f5a0c6c5110b7506260e785190c1500160c68005031159f632086470b5159ee1778277077d59e621784c0acef09d4b065675a99e326ab39d169252d583e3a5960eace30b6c23743d18456442c42f83d110e54da60e39368acdf01c4058566d8e4e0b3c178566b826e445ab02c1012c0959a609f95aaaccf58e489b55a9896a56a2b32c48d08de0ee41439244a4bf097c09bc13724bd598e23187cc87b3196c3dc432388ae0c8c1ec56618942095ab2fd1110f714cb609c932cacbb08cc1be9138acb7196c242964d047959663148224acaf1f443e241358fa24cda097c135025d59561438199077d54360cd950caca7106cb2755af82261284ad7546fa9be51bab28ce9d29be3c92b27c2991e4959368b491249057216c415564b81f600b2b24c77b0775591e03f82aeac8b22248ee56438ef60ef2b20c193033600b2b1fc22f0ae61984afe85b4ac7b1dec1df563ba21a0942b1cd14b097d58de88684beac6b126c2189551289558ce8868256ac63126424d8c2491f323e403d9116ac5f12bc3e6562d8bb64c7ab15c661269558a60649296ac4f0a6420a8ffcac4b2dd40dd8b0cac4711a422f83ba825f04bc01656218d2a1a4c234845f05ba0ef41dd80532c3f0644016561da3a6451c0f3561b96b2351c0d78c3aac330dfc3b7561787760ef4b0ac053052120964128886ac271c9c66a56118cae196c5f5560f896656ec16b813b2ace46941ab560d86fa00b2b05c6571ac90f4619483d104a15826241865b2b3645a43dc56079206442c12b56058cc20932b01c771078156d63c795b4ac03064c01655ff869e57bc1a955fb891e08bc1bd95faabfb472432686f10ed217fc3c955658c8a192cab285a6abf712cc3c7878b05bd57e6028856c85bf456416f846eabef126c24b8c3aabeb013c7f855f387e21f32af8c04f24c5578624c95e0abdf01ec97155ed849609240269254abd7566caf4d14b0981579e74d8c8d19ee34d4a6f9128abcb39bc79e81431d35578e48788890981578624b8ceeabbf0dfc23755dd83760942aedc6910d1a1e4aaecd58f0781575e237915905b61a9aaa5c4e72a95575664d90e3173d574e1448316898b12341cf84c4aba3008c0f355c38fa2570aae7d0971efd57363928fa6ab9737c479195c980ea0aaaae3c457065556ae3e895aaab8b0d9c7a555c386d63d2aae0c0c305c556ae8ca95aaab7f0a1c18b55bd873e11baaddc4b50f9956e63938f42ab6f1d1c35355b58f161a9a2bac2db0ae956ce24b9148ab63222425e55af8cd2095aad6c49b04ad56ae1b48f4aab53043c88b55a788f252ac47f890f08a6222425f55a5895a11ba7ddc04f1f75568e0dd866904a9568639285c52b3f444ca67559d911254b22d0c6470b41) (q (ReplayFast.packedGroup 6 0x80e046820290af355411497250116121cb3d972109020b3cb8f885706da0dec167967f093a21cab3dd5951959215e06a84810116209c42b968f2cf55c7e06a848101160eec1de82772e3e5a3ab99d131097d5cc692b801124c55cbe8989124ae5b16149df572b811a31b2b92d72517dd5ca637f875cae4f10cc1035725ae421dc4b265723a74a16eab90c08b19b1416e82d8098ac9b5934acd571f90560bbab8ec4a722bd386eb3f8cc09c330b0c802414981aa0522704ce191c120b0c70d571798c22e7c6028483059e5c5cacd571b84c20fac201571981aa2e7ab8bc3d1104d3e467c88df31e4a0afc7aa4a298dc628a2b71c5fd0f99069e33481a6a1f743ec0a75469a4ae004481b4fcba6760114b714fb3838e097a705ce0b1f9651a47164e0b9c160afc1628fb2ae2b144430356c5ad8a5bc4646571385723c92b85c2772e155c4618183b88e931d24971834cae130734a5043a788d20e9c18a56ff9c66402c15b8fd29c17382c15c8e16adfb129c26956f1883a10cc5ac56cf8f961f243a095b4ad9b044cb28c299083a5942b58c2992ca15a1e07480c6ac971214871408badbe022c2548d54ac07121489b429b8a2616ea045c29b2a92022aaffc74b06ad36be1d782448537022c1ac829b086a36bc16b95e78e964ca437995fea41b149c7234daf81160d64b78808a8537415c045426186f60ffa045d6df01160a6c13093cd241a0a6c130934311f20fb46d795baa79b0a5c21d84352b920aaca6f807f11f25b3cae58e9b2d0e044c0468b0ca41b33dc6468c450226123409f95e71b2e3a6c1bd843708de2d8491388ec84c3022c7a582610fa1479e242960284c30a6c21a843b011609848f38a15a41a5b3450a80711d365a1c08991291875483603980792799479e2468435087604fcb58964b241a0c4c18b91e72dfa5b366778b432d9a3092b7ed6651d3604449019686a41b04fc92b933b241a5b3e6368cef1686309404681ad1bd5592e21d84352d6204fc14380ad2c96285650a8b2119065b3460256b1827e4a2c0f080ad004604f49e6d64b241b2854b438e9a84c327cc1304a15a25223b45ac49f3a3a601e488b42618462022c14d843513e6123421d813f142a48349e696c922b211bc9228193048a0984b6489f32d615b26246819b01f60912b58c2d9027e1234aea92452a4a064c3178f231be23c2c75e8f3f056e07f459055d5815a4cec0238244a79b123414d83af279a0912906d1d32baa2854118808b053610d44f9848d0876102c17283892d624564237920d002a00bc0f38f231be23c2c15b827f164220ec0478c93192a144479d520d85b21234922952502d60f043b88f231be23af478582b71642320c5cf8ca103fa483489256b185ca0e2409f80b5015a148400a802f0096079c2888f231e163ce479d90970d76226c8d88284accb3c8c74d83271e89592e63688ed1685575609f829b08760a1c0568a150462022c246846f05f6573e6f88e6f028e3cf250ac08b053610d44f9848d04ea11a41be839f062a0c4cb258a1484c308c4130825c942b27cc88b80bd2b9d27ce4f98a15225226eaae7c02d01fe573c34686971b7d573e46d92032baa2e7a99dc045015947d62b985bc9b8b16dc3c1933a97af48543848a298dca1f32473d1e724ae0c62427c5110b692066234831285375b7c045829b091a134467b8a29027e323479b8d9710320dec237884f08061bcc157807b2a2e3a6c0898c44909f3cdc40c837b00fe0abc3748f4105860b1c7858df1050e47d4b644819852e0ab4ae586e9058e3d0214dc48d09a20a6c67b47c7808a02ba14dc48d09a228a409f8c8d22523cdc6cb8f231a6a0aec1bd83ff1be201ccb6481c32cc9022e14d808b2dfa4d0c21a84cf28da1f1a1fdd6cf1c41022e045829b027e0da42678dbb07f50ff635e86bf2bb10fee2678f35098a3c8415c82b71f42381c387855f0ab23e2c7b88f7f0d76010c9f3408b85365b7c24682e50712323421d84cf16423cd46dd84c51e420fec703808f011609fc41d920510325a1c754909707fa1f2a40cd117021a16ccae743fd8b663dfa1fdc13f016a14841fd8fb911ce474cb438ea887f7011c022804b1d020914b7f8f7085375bf414d8bd707f60dec138848d09a60ff420186f30f7a0abc010807510320eec427927690330dec246828905ea0c14ada96b108dd0ff603f83fd103135be6e28d6a87f70dec09f8c6d1ade5a1c60284a1052e12341fd846f059a0be48e283291d4a21843929453193644145cf4daf953e097a6b7d1d3222e0ff454f95ba97af0a6c14ed46d29de1f3214dd6fd091a04fc14e829b193e134c1bd83ff08021ef43c7878b17ae07340e18daf13e227ccb328701046a36ac01687090d7e59525ebc37b08021e443c783ff2d922f5c6b78d6c9b5f0dec1ff848d039a070c6d7966508de1a4c17a877b2c4536be11a8d931b5e04f41938d7e85370a7464f829b027e5c246778c3b16b2044c04684331d3a37ccb87c0710c4602b2b84c13f083a5c247928299168602340d68df31dc601cc8d196c8ae1b1c2490a86e50f8d5c2e0bc83b88537327c14d8d44918b01c40588623802604f214dc1ed2dca10743808f251eaa0a6c38785212e16177428886291e9e3d4c285889f118a188ab85cd070f0e5c047ae56a18e765a82b84d6e518495c1e20d81ad1dc6) (ReplayFast.packedGroup 6 0x58162489604af830afc80557bf894e474abdec18117dd103e207964eaedf11ec173839507165dbabddc2791e151ed639387b4af7311cc1ce57b78e4e421abdac10f0b715ece43f973aaf6303f412357af86160d9a677cce7081a33babd6c51d01095eae23c87b89f6704dc7d9802caf531bc43ec57a7859e11ec3ee47b58ef21ed23ddc47f0f755e9688887b5071f21643ee838f05e15e8e393848322225e8c31c87b8af470b3c24188590fba0e2cb3656138e4a584abd0c22f22b219844598573228e59aabcfc4232bd24e12437c40d10dd5e76012801f02795e6e39f86f90eb55bbe22b836d2dde0ca20dfc81d037d0f6e20883daaf331dfc7a357978e3e0c5aa13c49d284d5e5635395b50e8a1f32ba6c4852e995e4e22e8318af231db42eb8386af1f1034ba85775af1e5dd468c578f884a104c69a578d87061002bc5c38508dd04160118104af1311dc25f57878a2215aab4cc4772d315e1623f94ceaf07108c99e9384ad7b1c6cb5e577188ae0db4bb85781808a0412bbfc48909a95d6e32d975aaefb1e44994577b835e0812bbcc2e910e5420e29986e121055ddea8e8b20ad6712bcb5957758832343aa95d4af105654aa9fcc1a11d790bbe1c682eea71301bc9c493f8acbf477488788810c6a597abb9c49b2e75222e21284bc8e3712144454347868e1c6abb8c401052e0caabb7c87b121e1ed28cec7271e8646747a3576d893612fabb1c6c92ec55dae18a9769809e5d9e3618292aecb0b14818576380920a4a198d0992e4a4242196c33108a60cb2bb0c6bf0e121a643be575f8d860c5abaec82f121e453abadd713229d5d3e214843316a1222e4149111226e0e5c892486f90de222a8b3c4850cb620a48889166833b011c0ce574dac9645a4a6755a3893e568aba2c7792c99459e94b91670f713f5602b8fd4ae4b1afc3be5721859a21cab89c90d0fda4e12b83c015003a02b2b78c319062a5bae0279346adb75c4c7aa5681809e01341dc567f828a37c2b10c1492dd6041aafdc47505e51c5e38b85bca7d300440cf4e1b877a014c1dd414980360044083408b8292465c0454a45891e4fa24bed5b700920ee2045c08b2e0d23fe29093be8117052470d84ab06f6022c2438435220e25f4bae822f25a645fc237972504c2100416687910c5e336447f8a450e4e57ec7ab8f2f1f1e1b34a028dff04020aec590497d890e386c21a81490956441c1bd808b27d25d14b90974f0e025654393897d00164b4c237917f2e4a4dac1308f992b6a073435f9620a7d3065c9f494d49c375c1c6a28c55029259fc0458e1b2ebe1c9cb7884cf2eb63d0a70dc08b1c36022cb3f968108760524baf974f232a133cb6d974caebf022c21d814916663184b6d84cf23295d0eba18df0adb704fc0d6808d1dc25b6c6f857078fa25bc68ca8148acff59fc0a496f101165c1c66c87271eae5d6e39b963f8e9658fab83d6812eb65c1ab3fd75f01163304b3f8c8309063a2438095a11a815d7e045975d1d121cdc66c8c9f083a1c9c7ab575dae425d6eaca8beeaeb31a643845707ae0e3302ba0c357261647d2b83c13f16663184ba09706aeaf1cdc7d3574593b256544bc4e21857a3882b92d7452e495d5609d97538ae61d2c2dc5751892e12e2ba7d595173d5d36aca8af8ae971b0c35f83beada71444b695749836206b462b57478d3e1a5c3c957458d8a1cca438c87111f95cae3798792a9b30b74a6c571984e609c41a7571789061c9c47892690f695bc6b788c83083e2c82adbc3b90d9a0a423a1c7432b6d4f3635e870922531a5c3994def83b2074c0164ded8e9223e603f834c8e931d241a948578dde4b8a0a4c857027e052421a95aa8293022c09f814907430d9cb4141498742022c42b813f090e0d947378149048a45f41d787371e163d0c1768cd8829312a409f808b10ae0d941d08e6f08764f3470d8ded1d56043c0a491292e3223e26f6c13f06ca386cb40849f1cde3cf4682814322525c5a50acdfd1bde0ae46f64149995a2efcb9581488743022c09f83a106ce5a0c1d0c08b027e0d9425488570876121c0458d9722b25d14ba388b30cc203ac1248193074211bc17186a10d2e00b4156966b14295d1e42b843b011604fc39b927b1e8637c43939740ae8b215c21d808b027e5d0c6f897412b2a5d12b95d72b16851c6e061871a915322a4956574595f202345cf5743a676011400d8102ae832ccc0468c6091f3129c6608c6111f244a2a86c661091e5432b9fcb610c32355aa14c78728515cf62eb864cacd74514b35573b88ea12fab77c29707fd215eb7788570fa15a6e41a88230409215e42b822f091e12a48ac8d052e420b3c47f969b148a27cc6b29601891e08bc3308e8911661ce4b00569bae42341442b84a918aa1c9c16788ff0906123c117811309425cec481890b2216217cb4d885b04a20ca447881a9052e0324130917d1a811a3e347877aae7708ac24187b90f6a18d43b88257106621643ee836d2e695806b009538948b08bc8a2866114894fa636693e907715bbe04596ef2e751b361dc86cd07795cee09f95c4ae7312b4200573789060bcc93487baab4b0decad256ef90ae123cb775735877611bc13b82cd05e15c961dd86c92c2d5c7e064917ca93f011c0cf485797de5b7c42b42a185420a7ca4f568f88660234104567b80e202b2931c05124c5))) (q (ReplayFast.packedGroup 6 0x52aac43c49b28954426a29929708d24422907c49b241d2ae655c8a86acc3044cb305885ab0a588ac41c0810a3d620600d80110205399673286768e3b469430242e185c21c72c3fd5d909fd6186c2f8e3f30c23962c3ec68d0a3d61ee240823cb0f3118c22d83bab0ef475426058758046005408358738b1639dac38c16f033d48fe243923eb0df186c30f8a64b0db37c47a082bf1e4561ae2a090a6ab4b08c4ad25869a7a60c0c2d2586781fe57642d25865a8a6234ac31c477047d617ec2f90b10a524312c30c5271c91617e29a8541213961763288cfcb0b71b2c3b352178bae485ac2cc61b176d615e0e88260a0075d2c80158558bb254aac29d4ab150961468d984fd20ca1b2c1df584f9c520aec800584d8d7e1b0c1dd583fb07e13fac25cb5d0c2a354aaecc0572bb161263098c52874f12341d358478ca228f2c1fc48f033601441225003852260fa7e4cfc920060adc71558458caa2a02b3ac37d06fe59d2c21c4eb03d561062479677077a0eec1379640b07f56dc3b383beb07b11e4a98583b83526062929c4a130310ace3799253056560e606b8b78b06f03cc016583586f660ce25783fea8031b24a00521786fa485aa84c6131711094e333950904a52ae655995a31571607e03d981eadb75b6c7864fed9d8a3c4c7b18fed1ea104f60098011027960c6add84b52642474aaebc48d2bad60be3299732b05b4ba479b582b8baa1e2430458298386087ac13c45b0f99609630d8be2b04720a4ac35821a17a433c29a8e50b03f51bc1f5962ea86b1234a1a561f808e587c059581d808e0f02bc6c4af0f165e32c0dc19900b1466633391989bcf379cc0d981d1ced3f5e30f8fd6b03b05046fc581b828605146f1567f80ee01240584e65a33e09526f3cea11cca051c6f34e9b9d3659fc79e58198cce542412a581781b203545c25815893658caaded5b50f993f5e3098b709f7b0eacade4e0f86f6399a706d5db23192c5658a8419162d38267078fbd1c1a0ae41628e089f7b383c16382bd1c11383670682bf1f69383e7078fbd056a0b047044fbda01e0adc71a4e0f9fae3ef415d8e0eb02706640c88136b023187c30d8b18b01f1d8cc06c6cb0ef55766246805100aa57627c3cf831ea21e8c7c34e17b01a3ff480282c71c2d6036c068e2d057a388ac06c2bf057640c2c05c6131aa5602628f86990bb55ae60c881992659491e36186bf248e0c5c18a804d2d71601e1be98068bff17fc9e25807832205da0e5c1cb0c52181ac02cf471e6e1e8c7a05803856a3c2a5d3c0d7174d6006a4084beafff194cb5a57fd891e08bcb06d1592c1a11babfdc667093611e48ec57f98c362b52bfbc47924e55fd634c868d0ef5592613782752c915fce30f8b08afdf1dc4b99c4792e665ad2bf6c0f7240d592635286952c9146ee885887f23755f2688894aaaf8f199c12b574f891e08bc34f95c12bbd5cde30f8b5cae53554412b57258942542ab76c61b1a95514624e94508b7b191c2de56dd877a1d8ca955643916219e2ae8c61f0f5d36be33291d68c3b123c6d7454d8c3a023c2e4854caa571b34b2154d18cca17aaa63c01b2ba15176095951aa7fb16fcb94514bab0e452cb9d53f7895a4d9a89bc12b1d55202e06e87292a550cc68ca85ef0e76531cbf5833118f2339c61984a1226e32e44058bcb296a349cb098483296e533a89bc4a927f9202ebf58c33232a339c24084a118f217bc39d94d086634654a6384a906625bb440594b523220d7c39b877f2e925b72405c4a9298e4ff48ca94c72fd60cc489b97c9232a12a42f7873b0662531cbf597cd226e5cdc250945d0d225bb440593f719825c943bc829920515176b76970d27ef202ca2e8cc0901711fc167880b2f8d44de6028b9f1906318489b8c6c866346542f78741298e12a43e48331045e122c8c8940909a60d7c1f293f708de160417182450026068a198d4c709524ff419849bb8942512a198d1950bde1d043a294c72fd612a43e4878b137610a48ca85ef0e821d14a6397eb09521f243c589bb2e9e1c0421c8330af935154656574fa8aa5fbc5d75737af92305a4ddd7cd23c230144dd89b9173e31846368ca109421a9c23e82cf2e9e10e4b9b574f980a5d3cbf68b20a7fb12249fe43318ef20cc2bf8c31900a6517abcbc439016d0f66242882922224a5c1ec80c92f2d5fbebad8b32afdb0604bb7c619035e5a6ca2554c7afca2b7a89bc2cf08fa08ac24e836f0cb61c9c43994c7104e240c3dd8399226d5cde3bc865b227a1c9cbf6890b2e6e216cbb7966cafdb1de439390990d8a4252bf5c4a726cd5c4e32d971322795fa693a940f04895b7681490f10e4a5b7464d574fae9e31e42158b20ac4b1dfcba4906eac375894b0d57e581165f92bf3c479221d5f963bf8faf2e931de46954da3806e368a8e2d1c507e93726bce8dc90d4d188e0388623015d5896ba49624a7ef008c1c093f6a0ab1d4c82a57e381f65f860ca8244afa70fdcbe9486f892e21babefc21123a55dfe254977eafbb1b0cb8656f3ae0e5bcabedc04901595f6631497148fb345143ec57d7856a3c4a6e4cdc9004e04f2beac5b30ac51cd639a831aafa705c4be8c76b070d5f3e14c841d2b8e5142ae4c2ab2b9201fc10f57cd845208ac5c557b18cc20654bd857cba2622412be4d45518095f1ea2a8c82af8b45f4be1c0c92e2d) (q (ReplayFast.packedGroup 6 0x13a67c0920d14a23bec3098f8b0f7a13a4c828a34af13126cbc449258b822492bfdc479299d4436c43910d2a61009e32a8026a433194cbfd402788ee630a010c4e50042139c01392190b6962ce2e098b2b27314d471e5937915e235a8ead1d50979608ec1188d2b26b126425f593388321302c98c62f1f2d50dea1b88d2ac87590c486592f8caa241a8cfc2b71e2519ce8cf8672b25b08bc3309144b1531284c54592b886a134ac94d19f3161649e3bc90f0ab6310943bc847922ee516c48784512b6164963bc8f46b24703dc2d15441859e5102c90d1312a61647ea3387b0b23b121cc8b591b896a5462a7ac66129e90a9e36f82a6a90f11e4a4359198156089ac8bc37b086a0ef2c8ac37b086a128c1ff5913a30a19e2515c5c1145524962e68924b21b1c04ae8590b8782086c1dd59079c0e0adc79a59038b9a19dac80d2e9317545e61ac917892d300644b458ebb1de3ba2c62c43b247d486e252921a8d07197c341585fb0be14cc2a4853f213d622629285311c8113d602184f489d3139427486049ccb14f472549178b9a642c48b4a3d8cce127c732497386be1342350d20d00321a843498a5112e619843988a3d2a471c942e08f84a41b006490684e709d225cc32f864ca41b08bc4b94efb89ca3becc75401989c645a47b1801922d23bec90685271f0548368b484e51ee545a600c916909ca138c9068f610a5a3d9a906c5230a723dda8b4c0191df7148434d86930e0d27962a0920c932f265cb9289e4949745a4b014a31b112561a4a5c26b04da1f72496c4a13189072e32d887d2aa500660e58a5132020064015cda5321a3e2a00cc23700560064518892d09ca138c2b280ab033e158cc8399011f02252c34d84e51d8a3dcc0ff81f31ea23b9c46d92c71f0a3ca4359806f0dc2186477d9360925b548c51e974d125926761ae91068b17121c1bd843528a5072ec808a310cb6162c33c86770cce199427284e9133a292c0e599028b17162c51e84e311a620a488892972aa6032438f85a48b17641cc8988d31052444494b858b2aa5644ec808a310d361a4c27284e30cf2183cc88c7090ac5507e06b941eb20f6404c83590f82f2580ac83c4e31ec564065189901320e64142718a511ee2367cc86c67d2289642e27284e73215641ec82860f0cb6139427399070b865b5c46986750cce2674496990b825616dac83d9050cb6641c469990cb20f138cc8359019462641432d84e33202642c528990d11a6641e4149111320d643630784e509ce19d4333899d0b6e04ac2e6892cb21728f4a91c65d2a4564262c48f68b20f4a5caa980c90e3e169451e590589c613942b1869b0d261c22b6bc48510524444b6b9296b207187c4a559018b0e1614b395169a2d2554ac7fc77102f2596aa91c4e709c6548c2d198fd8e3e0324b39d6732aa557e602295f8a69b0f9c9a658fb83022e6ac7cc075263163de02e81450a8e025ac7ac05f006a07d41608098919b017c46658f389061c9c32987b8b1e3012c89058d38d66634ac75d8eb1f1a3e042968f74b1df63bc77285e71ef963be2f285e31de5484e0b39212b1db3cfc7a087a71e6d63aec758f830a623dcac75c5430a563dda447c523111e5cb2471c55f0d82238ac74c7010dfe3252c73c6f1119d55ae02b956b1fc163962ad93d2b1c703e40af5149890a4524aa958e1843a02caaa2c0732a894cc60349330b1a700f4c6958dfa40a637636a952eb1b7018c01981fb01314f0602993c0a4830aec92053db80be07d49ed4ad7806e2b5ac6cd30d01314b66356854125b106ae0d587d6a65f4ed499752afa55e48e2c6bc04f060649560a99254af531394bd443b780ae0edac6ac031028e025ac69c58b09e14f6e2a093dab1a317043928d78b19f122c12258cd8d860c1414758cb899e0d8ac64ca15058a0afc78458c7893212fc226832eb18b173408996fab187126c33391d8b183120c3938d78adf7199c329916eab7b12acade56eb88325d4227ac6bb09e94c261d896ea907b01cc0239308812720f49de40098012024a70ad6fb05760ad470a5561806a5582c5fc3031fa157d618195f4a4731b8491c58bd8b8e16fc64d58bb9e1a3c9415b8df2b173010c14258b7ac7243e2c5ac45b08ba4c848b683feaadb6204ab65211a422384471b82b51c39484690882c105763efa908cfd9056e404227ad21109e962ce2e385cd15a54fa600e93e8b163187c33c58af835a127cc0c58ad8cb619c48c19124b157580c96a8254b1534e1496a944ab14f1c0420e87b0b14b5ad43cc84bcb14723dcb5a58a189623aac8e981c1025d520623c872729025ceac4fc4bd23aa19e2445c473111562763808f54b13719943098674b13311f411e589780f6471ab08c28d051e004434692e28e7308bc39c55dd893e5772a93c6532c211ae601f86b8a9b311f4a93413382665362b8cc0351e253a0e01f8e82a7eb0afc9fa52a5ae324a926e8c6c51ba13ede0368fb695a301e456848e580f22392893c4db224d35e63298d78a9bb0204a6e500188ee4002bc5c2332f1562560958160a5331afc94c58938bf6620ac47d88f021538fe71f85391cb1624624187b6b11f008c0cf588d8b7215ec085533d890208fa90bc287303540ae00d80110215400699e823e9fff064490b4e299c520adc8004e259c4a3ffc15d902ab117044cb925889a2d2) (ReplayFast.packedGroup 6 0x66ee09f83c533733cdccdbc2711e4609bc78582712406005c00f82b71be23ee49b680b1015a3a647458ee11e7e148410b8f3b1e7201ac2f28ebd0d76449acdad9b712b2035c4e48f09827e005c00f826f04e24ba40648f09027e005c00f826f04e24ba406482b5058666d479659b781b20354cdb896ab00709c413798031e4566de09f8017003e09bc13892e9019266dc784cf09057a3c5ccdace991d1666d42d259b7802e09bc13892e9056a0b0c1768f2d1e5e3a64cdac111268166be25b99b1027e005c00f80ad335d66ce09f801f091e5354aea99aeb3630324138826f010e023497498bb086e24c449b848f049603643308944b35f0dac6f855eb934203544aa5157804a007c00b82732ffa04fc081827104de39c47358e6d086e02b46f182b7134257ac4aa49319262035449b43db86de0f6a1a9c4ab05ae0d4c117849108de0e041c1915701d203ec01659ad80f2020495b522f8e4e1c94555434d86a648bc1a659aba6163ff2404c14d101219da71dd8891c7566a62888782b34f554412a598b80360044cc559a586f610dc1de59a39eba3d4c3cd8f54ab3b567446e59a1835e1854c0c599f8256097a12ec4b102520972ccec4b51d5604dc2b99146b337194424d99998e566002ccbc8dd11125cea2ccc5c30b3166562e186513185664e2589976b323044ccc7c1a904a16636ace890eb3174da4091825ea3a31d2c8e857c9af92234acc4c8090299661e30a8674b30b047400c59818916197ca0599810491660e3c687890d4d6606bdf996902c965fe1c787baacc3199cb30580188f26002c89c4a72f41455e16b834d22ae644c189597d8f9e12a43e4597b82f220a4b0148258412209425e5979a21619eac9bd9370b1965de88b801923a55a6e24d969b04a965d6218997388f24432c51c779084a628a2d4d3d30b5165c63a287410d4d65be29d9220a23f00d415b8061223e0a92186c2fd061a11bacb6c0a9014600b2cb5c7310e660c2c8d55533806e14ec0309532b2d302f40268018a79f14fc9e75967a22e116c12554019fa250042d25507abd2541a9bac6e326e965967c48ea7028a3812cb1c4792ed92286b0188a1252d6586413890332b9656e32d900132b64522cafc4f901fa168acaed2972aa6656e06499598e3e54f2cabc65d0d0965560e181cd2551654e2bc87410b716546377833b269a0ab288cce0f0f25006600c9118ab7b0064ade58a180326282c20c0193081575e00c95d6acef0064b3b58138032604ab5cc0192d71583600c960caffb0064bfe561f8032587ab20c0192c8137be00c8dee9f6700647d9536980324da2bcac0192f29497e00c925e8e8700643a1560180325802b55c0192d555a2e00c968aad9f0064b67532d80324cb209bc019026d04be00c812e85bf006416f55b5803256d2952c019254948be00c922ea8f30064a3c552580325492967c019259d524e00c9492a8c70064a314ad180322b42472c01911c9491600c92448d4f0064353402d803200b2ca7c53b2e593b4e36b8061058200d4ca782a51da6107c04c4ed38d5e3b4c3f9594f80c21abc1608035108e212c8d887f5050610ac04c525586164952ca6c06127ea5582ca5c145243d3f8e0298fe2aaf355e49f543eb87d6100c15548498dae2122ca4c7270e4a32ca841c2012105651e0259304b28b01d498d5221a55a4884c6a556180c2558295dc1572575650ebd38880b28305bc8a3845b049164fe2b9874b239258fc97785b50f1e1e44c9ec1390a3d648e32f80f7324653d2c9dc2310cbe4dbc95591d2b25b126c23b86552c7358e411f59238ae6490e2d39243235547662e691d8b06f11a422f83b8a62302ec98852a98032039cc1b4c71803203bc9544b179dc637cc0f78ebe962731c458b8425162531c6215843118e163eec7d8c74ae7f612cb9f591380321b249175289802a4a22c88c65508ee475ac83c5e91ee952562399494b20b11dcb75584782525472b32c43130ee62c2aa5c5cd0cf14eae9d588d29b470b046d154ff895e1f2a906c10f2cc945c63c291449c9f128c7275169886a46f28a2c4a90f993ff6252835922e13de67998fa9064e3a9a788c0f506253bde0d68a3c9ceb243445898b09c9f10d49dd4e4587f60adc16290249c33641c79044e79dee139c15a8e189c5339d478882ed1ef1294621d94fe9457194c8bb86132885265e096835092bf194ca2198f292a7120c32987e70f71249630f8674922f122c38c40198032552a350c52d0a8e38ea34dc0f90b4513a67148f1289cf3ff415c903089cb644ca6c431585260c52271ce450d42393a010c5870b0a39ea00cc01922d24834528801909c62494010992d122d138e9068a510032265c271891709ca254a271c4e709c61a6a272d20d14a213a430784e509ce138c3a58783325a043c4af84a12a16193c5154997a41a294400c84e90c1e1394273874b0b6e44dcc23810f0b82265a350c5271cc1006600c822f0d424512c39c10f01920572015c35f28610066274802b0031255e23b993480331cec274801914a2183c33c88d70fd6454c4ab5431891250c2a81cf6330e63e1290dc0f923593bee0558160946b540c857480b8902202a4b4c35924351a6e33099228d27122c26844e989d21a6c34984e509c6644477d992d12d128ae2d1914502a6365a274d20d14a23bec27499051455))))) (q (q (q (ReplayFast.packedGroup 6 0x20a494b836b0d3a1a541388017003e09bc38480ad1c1657ac48c43618052007c0f184b713aa24cc205983306c124ce32d84771266243c3db8a3f0392126c8869783140924ce23b8889105e54c4b0189330302261a4eac9f52c0605e44ea8771224a243c44484c10052007c0f1865b04e2102cc1a93811316123421893bc93eb00a400f81e3096e09c4417890f2aa657a42059835270212344fa49d584de0efca33840b13aa126c4c0962dabc644f24eac65b08ee4ef425e88812222275488694811301275689e89d4928f09044a3965aa8cf09d41379312a77b520449b53898ee22204cbd83bea70309d413783bb31fe0ee299cd12313314ba6c3b989aa4c3194c903c479084a64848bb51578ca65ffc88ed1833135270e39389c293eb1c9c4fa4f09b37a39eccdc8e6e9cfb199c8ef4d8dae5e12f23d6c6190f0e1eb24b5c23112d50776256827104ea07746c64e6da22253aa4c5c49b092e262a735c6670c3e399e3298674906b186441a496b896a45624a3c94712d62802173c2e710e524fe49f84bc9bc717e42dd493fa8ce1eba1b0c361127d27d64e28937082e270a49fc9f5140e108c49f4d9589066342284c2cf0a1126ae25489aa94a71de44fa4a3f8ef2261a50ac7270e4a27224d5c6950d4a66cc243877d04823d1a4bcc69d0d2a1c224bacfcf20120adc718496b830225ba4acc271003e00a413a81e32e72079a4a7c90b121e216c44495fb08a612ea4a0d4cf13250e56c648a151e5a0adc78b43939e423d7c1c98394926b1c9c4ac493190524444cae4395872a596a41ac669035e5a6a1ccc47d2f050d861b08411081a25021b0c93d082e27e21a7c87f0c6a4e02132c3671e8d09063bc8a0083931de449e40cd819a04fc1388017003e09bc01281c9134209042058265020639ac73699bb056e378ccdf80ac84cb04fc06681c90482268400b8273003e00941e2834f336e0d8425599bf2ffa111a120c9a104e2005c00f826f004a20d408181070cc20904b6d98bb1e6e0d3c74593392951090600b80250206041c4d08271003e09bc974834f26762714744842113810726066827304ea253c0e48d7b048226a4251846f090e24c2120c0cd039204fc25b836b1cdd07264a78265027e1a7434a8271002e09cc00f86a504ea09bc0128103045e07247868f37069e0d8425582df08025ff412089a51d7e0e644d541c9827e005c0128103045e253c132869d0d2a09cc00f86a504ea09bc1a789a912d63c2c4bc81c912ea12ac16f97fd048226941c98ebc8393005c139801f004a12b40e497fd126a108c4d24975934604fc4ba4979827e09c413a83ff24ba12b44d18975af3a44744bf496b802e0094081834f13520d84117896b091e10944d2496b895645624a7c265019a04fc00b8025106a040c117894f335e0daa4a7d8031e6d20d6138826f1cd639b415a8e7084cb033409f83c5106a35ec13299b733820daa132c265134612ac066840b129e10d48ab89a8929f033441a8931934a1a54352877d0ef239f241ac13f0d2a005c352802502060d3c41a848f126226943be89458ef20dac7a34931827e005c0128103069e0f141b599b6906b04fc00b802502060d3c117869d0d2a1a9413a83c5126266dc41a8360926308bc132869d0d2a1a9413a89a3106b12ac16f434f845e66ba132c0cd027e005c1398275004a0c7c1328103045e0d3c251848b08dd0d3e09f8017004a033418f8265020608bc167840b04e609d41e28361336e36544d48475093255a443f88731cce09bc7858241091e3af41c689a484cb35ec73799c106c1033609f826f126225e406c80cd2bd6481c4d1848b091e0d844d489a53372126484340cd895625e406c8945126209c413991950e965df41ab834f021e03342669206819b4ca43c2919701aa036406480290d4a0334132896b12ea253c41a899292eb1364333866914a625d451f8e29b27e18ac928496b80521a944b18a1b106b08bc330962c89b360542604265a32e24cc71496971281034e23a910e819b465c18f80d301aa033406c80c904e2099400f802903da078c714896b297a06bc41a8edf118218640d7866909b213842e993890be525ae8cb894f12d6264a714c97512d628fa4d5d2611eb525164a28979926226824a2c40b126209c413a83c51e1266c420083ff336a09bc06980c9027e005c00f8945015e4c8471487270d3a09c41378f191e5e37fc964884723624ef47d192911f3214d44d54945928a25e2cdecf4333730bb478549798e4e3e124a2c0d501b2032409f827304ea051ccde846f128a16944b587270b9a37fc4bc855d24a125ae00b8029337125164b58945091e122c4fe8423143566f6117956512d566e63308910b36b1a8c34a8732b367365c8ac59b181b224c422d9207819257ac90389b09e133c2406a896eb06709c413a98329e130324117840b04e209d406c80290d4a28e4330824b08b60ffc0e8962c9263032409f8271002e007c137893125d266d405694d51e1266c406c8a38b36308bc4e08421138a66be251848b22b124c609f83c53372273c351869504de24c478682ed0e663d5a498c13f337a24c28cfd19f1e5124c606c813f002e007c05699af088e128c2658931011a35ac8ac4931819224c48be8944b35f035406499b1086a66bccd98962b383128c2659158b37f04fccdec43906d5) (q (ReplayFast.packedGroup 6 0x324c7be425b9e9255147cf8e8b1c0a0adc01a80610d82579caf485510ab63df47ca954f1de64cbc767805502d64ce42ee92af2472501c1e288a303da46843fb825b31aa39fc46c85052f42067a99ccf492a8a3e7c7458e05056e00d4af485511efa156c7ca954f1de6579c9978ecf02d601846db95eb0fe2635404c8e7f03da4ce446c925b03ce12b48ac55eb9e9255147cf8e8b1c0a57a42a88f7d2bce324a997cf492a8a3e7c7458e05056e3e54030932eabd355147cf8f491d16381415b95e70d822a640a385031cfd579e360852f0a8a3df49d88f949d1701c40aa8e8aaa8b3d24aa28e7f017a054c11687531f4955160878db52a8a38142a381470ea26532aa2cf4900e205543a88fa9068255142ae8f951e921e9c7ae8ed51f61551602580b0aa674a74a51c7a31f59519e2a980b0a8530b1c702474d9fba3ea47ae82c31e3e36cc3a68fa4a7eb1e9c7ca53db8f4e3d729ded2211b4639fc9c4d9691d9d4e0603c807d31dd4ce60fe81f71d9e65a477948f78ca61de447b9176a64f00dc29f9326a663005400881e6a533120caf187b8869f126cb9d834f29014a0e21289a6a3c711dc43f8881221620a433d81f304794756330995ea2d314ccc444fab858e4f6a4f2c53913c93cc633391e29e23011caa24dc5894645a26dec5613289363629693308aeb1aecc5c447b8e5a15d21c7c47b071d0a8613482a087a312741e84a5393e65872526c06127e9291e24e97ce94731144b774a2788a25dc2509c2312cd513be02084ee941f531cb104a0d8966579a503d57f30fd11ae2359674940b0c14c3447b588f61ed2437c47310dd2806257979493fb107ca1449f9890659b2191c49d064527d61608dbc93d31af494c49db84ea5a2a4eac4af2d9d1dbecc187c887070e0c3b749aba3a6661475549a7a3aa19d2385c41329451b7e1398275095211ba0eec48d03b9167e2488f10879b477444091110b3e0f347c5459f8c9e194c3428a4c879b1a7434a97ab0ea61c247d0433f84e636ec13a846f04de122c24389ab12b6276c265839283c312cc4f44029867e3eac01484c9135500a619f82711e62116c00f8029096612d425787bf1f52167c36f83cd07aa3d6477781e1041a092432f87d08dbf0cfc24a845b140e11e425f8f4511024444a678a0d220a5fb41b3459f867e12bc25987d104e23cc40e489df140e0a644d4433f8f823d2c19f84a906c60cfc3e18fb1095e12d425486df1f4209bc24a845b04e61c2c18d836904de3c841388f351b72055c0a98e071d520adc2cf470b84de3c841388f350d3a1a544d382b706d21c2c703855902aa37124d3c6a30d2a1cc47d882711e6a36e4cab89a9134e25fc2cf83cd13a91b7e7a5826f1e4209c479a82b9092a0cfc25484b5095e1f0c7d889f51c0e1b7c09f979d1d5205147c549f586d23ec41388f351b720554754859f9352268c4d3832107a611e42cf91dc8dbf09bc79086df003e00a4030803513ea025c90f87f11efe2114941879b1dea3e5c2fd81ea93eb151c7c549dd8d7654ca4eac4c110fe442c26c82510cce0f5450949c988ee126c3338027097e050cb1949b98cce59842e687ee934b12cc237499988ee62da4c9c4752d19262e23e90e2928f1894340493988e66652490c69d0992116c34a827104e609bc1ad8921063603d40ab80f9127212d449e8709072924f64d4897f12aa26e449989b09273072434e869504e2277c4d48a1b095e281c38482990e4a1c0481049218616248435187c10d2a16ec9b2815b1b9665aa49bc4770cb208f2499c5c1004d2486264849508b605540a9827304de0c6c49b810f025624844998954926f1a8c34a91050e6124ce34e827104de236c1ca49218e3e1a8c34a95530cb61cc4481910b12421a74138826f3002289c4d491ad24a222ec1ca4921b0025f1c4c6491d83ba27e248cc4cf1e69244e21d96488ef71844aa141dd940207244b78a4d0482109432a8477229e49846c6890d1332125c4588a0f3136077452341c983921dec4898695002e00a4352826f033e58f2489c1c9128e25ba3bdc1c912de251c0e4896f0d2a005c01486a504ea09bc0cf877b0782102c246962d139d07260e4891312de246421b891d0816189c23b86950d4a1dec32d84bd110220a411e817928ce273c51892511471247624a951913152466205824108ee363424a849b2a322662489c1c91226189c34a86a50efa1a743848710922709c40e4964908b6615ca8c898b12de09bc32d8477097e4e24b99436184e209d43c881d1081107260e4836112dd1e4e4f08993022624821b0c3610f26244c24d84971232578caa949198e4e270c89189809227196c23b9149097a52043928881126227223c9c36108ee1e4c8a484bd0e4a2204414911132ba28e23c9c49b0f264ce44c547938932125c24a869d0d2a1a9413a823122463aacaeb879313ba1df452995bb06823d1a1b0c40b0cb610bc21283611226268c24c948086c30d84489c9a1134a12349c043618cb60d84aca891886c350944bf849b290107264b7865b06c225ac48e81c9084a24f42468937277a565424c8913284a24e20e4c91d12de0d844b5865b126607242468937226e541c4894933abc6449248ec96f06c225ac218975b126612344ea913712392756bad974d098227f44c3c931110124ce4b78361086212dc89b84c11102) (ReplayFast.packedGroup 6 0x659495e8f4880af3e2401a803f00023e7c9628f952a9e1b8477993391d4e01e412d400180023e2414093dd1e3d000602b8f330a1e3df40818521010e00fc27b8f8905023c7c0a093c100f601fc7ae8ea732ca3bcc6c6921d00010a0602b8f330a1e3df436a82c5006a4ce4753807b0281015e081828109ee0a5401f805727823c7a02bcf890502015c3f888451bc20c7c3f991b1052a0afc0438035118e55147a482e50ea63ec47d284cf0b3a056c1b34281857e040c01f95851f5a1e847ca854f27ba3df47c482811e3d015e0818521010e015c78f95611f125514cb24057852a015c01f4295857e040c290803f1eba3b4c7a48f1f076e16ac73f8303052a528a1dbc03f0fe221149d187a31de63eb40b59585052a44141db45ab80c2148495d450f810605067c4814103571d447d44141a4da3d22081c03f27923eb43d181411eba06ac7028c930206324219ec7a11f290a0636b8035242506ae1338103007e0154c7c91c12632085c7998ef300b601c403b80b51d4e3df47a484dd02ae3e2473f852d1b1a02ec01d8b19113606ac9604103807e040c7ae80571e3e0b1415c8e0531f23cca02bc6cf278100fe19e8f9f007e3d74140805702070b0c0a04057807e3d7419e8f9f29460a0402b8f7d007e3d74081833d1f3e3b3c94e8e0527a614d4c6d95731e3d0a0602b8f7d007e3d74081833d1f3e3b3c290855d1c0a0b1c031850e80af040c2a7805702834f4c78f4057820600fc7ae833d1f3e015ca998e0480af00fc7ae833d1f3e015c7998e831da5015e01f8f5d1d9e0cf47cf91e910821fd408191351de6324cc7a403f9e920cf47cf803f0daa1b447be403f82063d2419e8f9f1d9e36dc1408f330b56381401f80331e3e015c36793a71fc24ea47dd82911efa01ec03f8e7f05ea14d47538ef332a205040f7938c807f040c1408f331e9216ac702833d1f3e48ec19e8f9f058a3b3c01f807b01063a9c7be93391f1116ae025855d043a4e3a140c33d1f3e3b3c13485ab1e3e0ae444f89ad1c0a018436c80511cfe0a0435c8fac85031b640288e7f04d216ac78f833d1f3e0ae444f89ad1c0a018495d833d1f3e3b3c01f87f32362231c1408a4d85ca20ee9538fa48db309a42d58f1f067a3e7c15c889f135a38140308ecf007e040c6da883b1cfe4c8c7d686cb260a153c7be8f890db24ce452698d4a647018419e8f9f05723b3c35cc6b910821fd495dd8d51f1120ee13485ab1e3e0cf47cf82b9113e26b470280611e923b3c95d8fad0d7220ec42088450fea0a8cab0831f027e3ec426797af030b06147d252bb867a3e7c15c8ecf007e040c36593050a9e3e247be9213aa8a4ce475349ad9d9e00fc0818f490096157494e935f043a4d2405992bb135a3eb47538ef300b639fc35c80bb2425227e081833d1f3e3a0c702804b113d3a0e19e8c931f3d227e290821d016601dc7c4852d1ef916ae7a4805729a63e9419e84d79f3e06163a98f8882070cf47cf8f95113e3d7426b833d1f3e3d240c28f7d113e3d743688f950206381476780331b6a1abc16293231e6601842d58e830fe61fc40d491b1108a088414182a507120f1422084cf1f614c8e19e8f9f1e9206147be8083247749b47dccfa91f6f1d447c446d18dae1b447998fa9010649b244fc33d27ea3e7a0c2cecf1f2a040c702833d1f3e152403181851eba0b1c287d23b31b5061619e8f9f1d9e3e540818e051e92061426bcf1f00ae4f549c041858816018c36a850703fa15240198db50d5e0b1404c87f30fe23ec48d89205099e0a0c28787d5071263bc7418f3307da10fa081cf951e920cf47cf8ecf0096135c78f86af27264d8c7be86d50f4e3d747d88fb9099e226c44f88a3101e46c440e884d2736040c7798211266a111479983c505724b22081c03f04ce059c03681f30bca4c8c7db83c50172111421f80ab07120a140c282e5019e08dc0818e7ea7373e5419e8f9f0f4263c47d64fb9867a3e7c36a804b1e921f547798fb902aa3e246c68ea6a6c73e5419e93631f3d4e4e19e8f9f0a863e2226bc33d1f3e3e549ed84d727014d8e9b193818f423eb2649c5471f110cf67a4833d19264e049c988baa71b4e6c7d453818d824ec299cc52f3295324e19e8c931c0a4b0e7f786c10abe4e32649cf95067a3b3c01981fd19263a9c0438f8932ca151495e92e11ef94af602e80950fe2481484b939b1e664af47d44c939d9e3e540fe8033067a3a9c02e808719263bcc040807f1efa3ccc29999652585324e7678f9503fa00cc19e8087035208840438f95107e3c7c5358f33010a0adc2a88b190a8a3e22535cea700ba021c0418f7d31de6594299930e907f021c7ca8ea72bea39fc0a0932f0c1663bc0ad8a6a867b3b3c41f801100f201c403e807b1de638147be8f3303de00cc6498f1f1e923fc4bb392331f2a4e04299833d243a48e2919c55b0e1d20fe41f8f1f246663947ca52339b6e20fc78f932f1efa4f2c79980571d9e48cc702803303fa14cc7a48ff12ece4ed419ec0611b6e4ecc04a8f5d027e0cf4262532f8aa24f4a919c55f27a520fe76792331e6609fe9758f48801309fc41f88410ffa1fd40045233a65e3df42a885b31f523e243a792331f494cbe01f8f8904b71b847a48e8b1c0a0adc12d852f27dd324e7a48e8b1c0a0adc01a86c1002201e403e8ef31efa553c9f88f9491b3))) (q (ReplayFast.packedGroup 6 0x1b0c01f8f3300023dbc7c492151f52425c44d874f23121c247d292a30d3247c47d6405380ae014c78f80011ede14842948f7d0dce55d202bc03f1e660aec03080011ede00dc02b888d112e1fdc9d980991f2a07d4779928d11b1015e0298f1f00023dbc7c48f492bea39fc2c398d31b123e946bb8ece80a7014c02b87f300eb462403a409ba12e3df203ac0011bb63dba036cf331f523de49db406980023dbc9df857f007e3ccc7a48061006e4884ca78e7f1f4a013404d92551f5248b47534057807e3ccc03080011ede014c6d18ecf0576102c01b8087276663d404c80971f2a3bcc0f6816b251a3df47c49965277a005c4ac8ddf0bba226c91c405380023dbc020c53b1f1100fe7a4803f1d9e00047b780531c0a3e2429d806d00ae3d744fa8f1f00d2010497595f51d4e39fc02e8587012a13bc3f9406d84fe659202bc0531c0a4b1c779805f00023dbc29d8069007e3b3c02080950fe646249518fad00da39fc98480571e3d01b60008f6f255a3c7c1d8877e80d3014c702803f1d9e07ec0f78f5d258e3bca029c0011ede00fc76780411b6e43fc03a8f1f238e0c7c0298e7f04fe3a9c05d8f890b0e050c7a48fdd1f5201a407082ed1f4a5534290855926223df2034c7fd11221d3c9568fa50a425532029c0011ede36dc87f8f1f0d7601d48e386e92dce12ac1e2803f1d9e011402992eb153e0d0c0a892a51d324df40568f7d0a4215840e18f951de601b405c40539d4e01147c4805300d23df42ac870e80d33bcc03280011ede36dc87f8f1f0d761ba4b7383c500ea00fc76785070a4602e47ca856131c201a405940b9b1de449a034c03f1d9e1ba411180690ac24a447d64053808a00047b78db721fe3c7c35d86e92dce01d401f8ecf27fe3df4291805326c101a60008f6f0a464a8c029c88d240a3d249738fdd1f5100fe3748271007e17740298e051b7a01d4b738047272a3e548e384ab31de082c788940515a2445a029cf8900023dbc6db8087006e14ec0298ef300be01a478f93c31fc64f947ae807b1f5a07d4cb286b7012a1fcc8c484f1012716142c38fa51ae239fa034c0531de63e2404386e91b6e01a47ae8f4925d602e415683e707c23ec4c6593151da901a60008f6f0d7614ec01b82c100b663d47d687f3231246c4ca78a4d23fd014e7c486e904e236dc0b592c700fe591c7ae8fe3063e014c78f80691efa4a347ca820102d200047b7853b006e01740a2996f013239fc3f8804d0ffe4c5c01640699b6e01fc7f18f1f258e3d74374964700a605ac0008f6f1f1214ec01b808704e2141c031996f277a39fc7539965009a01a404b85650fe6083c6ef405bb1ea0b04049403f80023dbc01f93c31e3e3e2408191c7274a016c03a8f7d1c0a14a4285889b2312015eca7805682073e247a480b986763ea43a7805680d33e240a2810f00023dbc29d808715320584aa6833b1f4a1d3c7d4403f8e1e00fc7028f5d1b6e14840348f7d0aaa020c9d28f951fc6014c78f827f00023dbc9fd8fad1c0a3e24753996500ba4f3c91187f305ca4624ca7883a80d314840008f6f007e381401b8f5d0dd2018c03498972c8e3bcc0fa9965261d01a613f8f5d007e3814029852100d1014e6db82c11e3e3d240298ff12ece0cdc1d2913880d3381403180011ede00dccb2930d012d00fe1388075008e471c18f803f107a05ac78885210ab200b409f811f1efa02e4753806925fe142a01fc075238e1ba4b7384ab1b6e43fc78f8ef32656100c01f85210ab23e247be806d020505a613f8ea6820700047b7850b11364624b968057a5f23e9201fc04704e201d437496e7070200b423491c7095636dc9be92cf2921000601f8f9f000238147a48e8b258500fe02b8f7d0002381401f81030a4205a478f825b113a200c7a482811d4e01a414a807304163c44477813f1cfe02ec08c824f280a46842ee83c503563ccc15c92ae835700047028f8903563d2214ac0011c0a015c1408f49052a3f1c799429580ae000470281030aba3e54c778ef304b6228c42681691e3e14847be803f05724e8c95787a11eba0f147d682170766110a140c1691e3e00047028f891e92551479981ab9fba06aa12dc0011c0a040c7c4855d1f2a148402b8f7d0daa00fc3ea8d8d1de63a9c78881551e9105a601f816927ca3eb20b4c103000238142ae833c80af00047028fef0aa6040c7cf400180023e7c02b8f1f02d24cbc7be4169807e00047cf80571e3e4f0c7ae8db700aa096c77993af1e660aec0308269258a3e54100826f02f236d426e853305023a9ccb480191cfe02e40188e9f20b6420ca0387f30fe2177c3fd884525920f241e3816927ba15fc7c4814701be038424082cf08b10a0602b8f1f00023e7c6db803f00aa096c77993af1e661b849e18f5d05763d24afa8e7f1f1200c499c425b807e00047cf92c51f2a015c78f93c31eba08040438db70352089412d8f7d12023ccc7f1807b107e3d2212dc03f00023e7c96280571e3e4f0c7ca8f5d0aa24f240a0c7a51f59015e01f80011f3e1b0402a8057278e3df202bc035007e00047cf92c51f2a021c2998057056e0b047a48f331eba4bac9638ea71de665940fb8a6b2579015e01f80011f3e4b147ca853300c6141c01a80571de663bc0fb98d880af015c799803f00023e7c9628f950a6600d404392c700fe3d74100827f1d4e) (q (ReplayFast.packedGroup 6 0x5c06689290d461a7434a86a5045e124488287310052286c392915912d612cc4c68dc913be044c7524029802e1a5435191050e62024c0648491045e24a40b4847912d6456424a8029097e22044429111100e533c4a089e10f265a94b2f4169802e12441178168829f0334494814f040207244b1974d32ae286a100d7e503c317347c5414f819a005c3518695045e12448828731029e0f340f09158829f573450d4017802e273a081c909121e21a444494a6804b109423c908723f61144a1c40178d2a033408186a504e600941b384b3003e005cbfe877d0e4e1a8c39982411f45040e06683671252040c0e4814e8207040c0a7c9c52b2a258a081c96f2b2a27642e68027029d033606684890916121c26684cb0d2a1a8c399826f1f4e1c9c49a83931381033636f80cd2afa08c44bf869d0d2a09c4352826f23ee040c3848a3f0efa3e720a7d1971301033634a86a3029e0d6439984a9125203348ac8dbb1b5a133c39389c31b3610744d0414f849e12a449486a30d3a1a543528dc9029e044c6bf9158835718ac340414f8d461a54138827304de0cfc26781ab13e2194c2e686670cee630446988d7137a444440389a33202021c0a780c906361c7c3989553220a256a0d5c7cf067d06163e88fa682d31a7434a86a504ea12cc16f41439b5a45620a0cdad0dbd040e1388017003e09bc36f8913015a35b205cc4291fb5026e2129486812709cc1378491063501d6329980080c311e4329861f24e5015e985871c80830a1cb3b403f87f20fcc237400580ca02ec7f2400180023dbc0028f9f007e14e47c4403f80023dbc0028f9f0082381401b8f491f1200fc3f991891b022b5c279857f1f4a39fc1858736807f01d47ae80050002010401f85671f123d247b78e05006e015c7cf98f71f563a9c779809300c23ccc37a83392c8d024e002803f000201042b3856d1c0a01d47ae8f6f1f3e3eac77985fb006e015c7c498f71d4e0264c6a81ed03f639fc4ac938880eb01047028005007e00042b380931f123dbc7cf87511f5201d4002803f000201042b38f6f1c0a00dc02b80970b66659203ac0b90fe501067a480051f3e06146d98f1f00ea3ea47ee8f33008200147cf803f02063eb43d08f950aae026a081c71500023dbc02b86c522ea1cc4172857f1b8501d60028fb71f3d015e0028f9f00ae3e947dc80051f3e3d2403a8f33057e0ae47028db31e3d01d67a480051f3e36dc08180751fba3c7c1628e04820700147cf8f5d0e9a50a203ac6c9060a534c147801300220eac1cf933f22fe1a5c171934d055500fe01f8e05000a3e7c0008f6f00ea02e68c492d880eb00147cf870100e9024e030805f1e66461c77940758fe600147cf86f900ea3df47dc80011ede00fc7028037000a3e7c2d98ea731ee3e2203ac89b00023dbc01f952f1c0900fe01f8f331e9200147cf8fdd1f7101b61c094e680d3011c41e802d02de182201fc03f1e3e015c7d28db31e91015e00284d6807f00147cf8185000a3e7c15c8f49007e3df403b80570e3e01a47ca87a71eba3ec42678c85098211e48994069800a3e7c15c8f49007e3df403b807500ae3eb4423829726363b3c0348f5d26be3a9c033806d07463ec2034c0051f3e00047b791e9108222546e8405780023dbc0028f9f0f42374c7ca931b1d9d01060008f6f113646246ed403f9f123d240008f6f008600147cf82b90d5a4f9c54c815702aa39fc75384f3256a3632002c03f1e66010478f93b9000a38140008f6f1bb62234902870f0ab2026a020c0051c0a01047ca80538ac21c3a020c0531d9e4f0c02040539f12001470293031efa4ee401f8f3300023dbc84b889b2312024c6c440419eba4f940a0400580023dbc020803f1e6600047b78057000a014c767806927da3c7a034c0610d760adcabc4053800a015c0298f5d007e3ccc9e18f1f260e01a40888fa480d30adc0008f6f0d76018401b8fad259a4c9c7f4889703da07dc17687e51de639fc141816b009a4d52002c05700a63d7401f8f3300c200047b780051f4a3d2403480b927861a5435f8f1f1f5a0adc96693271fd222340fb82ed108a3bcc73f996900d902e67d480051f4a1c4c0008f6f0d6600fc79986db00ae014c7ae8061006e09a426d8db500d24f0c78f82b701723eb496693271fd2223444b81f7108a237c3f282a3054a1d7c14183252f4e21b41ed40b980a63d74034975925bd01a601f8f3300ae00047b780051f4a1acc76793eb00c255e415b8f1f2bea39fc01b81fd112e1fdc04a81471f11001602b80531eba00fc799806100023dbc01b8069056e3c7c7a493c31ae263341828ecf1cfe0e241d881fd1f5a4a8c449889710261fdc002809501aa04fc597843b06d501a602b80531eba00fc799806100023dbc0348f1f27863b3cabc86b71f5a0ec4c668f4880d33ea47c48057007e3ccc03080011ede1aecabc8ecf1e921b6c01b9221245a39fc753830b02a601a4abb836480af00fc799806100023dbc01b8f9500ae3c7c15b8f491f12488473f80b91f5248b4753815302064ec47be8dc1111e0c7c7d2830b06c9040e01f8f330db60adc0008f6f0d7600dc13484db0d7a1afc7d28fad329e1c4c446889711be1f943ba828281733e5401f8f3300ae3c7c7c480011ede04447d2870f329e155446c888c80af3e5436193b11efa014c7ae93c31d9e) (ReplayFast.packedGroup 6 0x27f22f8c92b12b6183c312862b126a17c423c85eb09c213744cd89711292292425a8431257227cc0d484c110fe220445e91110bda533c31a8a3b22ee100c50149358c5617c432d893d0462252449a84312eb6541c50189d1130e25aa49ac935147525fe26d84df0b8a25e6392887d299d25beac58701011a09dc165496ba3ba64144f583451421258e1bd843729b5256e2f5899b12b617c4495823124a228ecad39689105220bc440890f23ba64148a78a1113a227ac1a28a0292b74dbc4b849598c82181a4aac6412e2917c62f8892b127a5fac5114941a9561cac48588af0b2517c651185f12992197c4b8493d8bd6266a2f8d97d0f0a1f3c2f594c90d0e197430786250be222fe0d492b9133517c627084dd147629242f888bf1052592a49ac4db09be171444b492989b6137cb448659283d2486218983c913b195c48e48398e3e45e22f5c89d107217ac343490188f208ac27084df10ee21fc48195310f4a5ad22f5c5eb120220e4340864f0c861904928849b11de290448ec7253001244ebd587251475240641c86810c9e126c23c822b09c2137c334887710fe240cb5a87a5097923be42787bd250123962ea86d891bf1e4430548d98156056a2f5c5eb1072137452488cf8a223dd2465c51112ed231e32d865712d9227644e87cf1445230e3929552913b20e434348978e4a072a2f5c6690456138426e84df112e219445f85eb0f0a08ac26f84e110ea24344328881113a11e424d98a4913b65f451148978c9e1a0441cc62b1292189444e8a490c1e19a444b88c31072621c463864f2992288a463c6690456211a44ec625113a227e3348a48913b22fc3078a49112f138426e81af0bd92256243923491270bec7de4891a122398415d9024911f223c85b85292199223e2a08535214922364658b1290db1274a5f484789be138443248458a0e1e0a41fc4851af120f620c841f08262d1a41dcf4d1eaa149c7a743cf88f256ccb5a43619ea60f3c774402186c20082409c18f0d65200e025855f272104160268105033d09c627991d28087010c13847ff87121de43bf8f5a8ff71fac42988070e020234a90843328b20bb416547f78ae6198409b87e5845e650432647d98916644a3eace330576402a3c9c2dd018d1df6248824a8eeb118c8ae476f8b82444a3afc5cd2a211d3615a8ff28e8734745b2818117c51c5e38a871680d3054499d4017802e01a239ac0170edd1c7600b89aa8e27005ccb446f9802e662a36fc01732d91b6e00b99548db3005ccb846d1802e660a367c01733391aee00b99928d73005ccbb4353802e0d4a35bc01733011ace00b8c708d5b005c95446a7802e639a00cc01700311a9600b95bc8d47005cc50469d802e1f6234bc01730251a5600b96b88bbf005cb0f45ab802e5902287c0172f5113ce00b8dee89df005c7d944d7802e4da2230c0171401116600b925e88a3005c3a14403802e58021fdc0172d550fe600b8a1287e7005c4ea43e1802e4cb209bc017026d04be00b812e87b7005cada43cd802e54921e4c01729250ede00b94628757005ca3c43a5802e2b421c9c01711c90cfe00b88ce852b005c353402d802e00b2148c30d052109c66ed86bb1fd509be3a7875320c1005e4bc8017136609c4137920284eb0914139c45b23a50906707844483bb155c95b416988ee19543098dae8287187c8eb4093891e5fb2010c0211ce5007e8578a3521aa150472b40178126050c00f8017135105060959966802f005c3518695079a268c1ad81408287024c00f80170d461a541af814193421cccac840938282007c00b8143012624841ad89a9134612640b4871f048226a44aa865b300105a607c827304de07240ee831a8127005c14a81690286005c0a086950d461ccc0e4809282d3050c00b81410d2a1a8c39981c912de271439381692aa5072607b962a82d3243c444814302d227148ee89bc82d31a5435187330286050424181692a7a1f420b4c90f1112242c42d80c905e652bc22984bf13bd050e0a0801f002e1a8c34a835d06be133426494b51342268c399816912aa1c9c24182cf2696554c064926a8283007c00b827502860d7c26681c90281050e00b8143067e2484120433f802e0a541b14143802e44dc00f8142852b04b414a42758d461a543984143828626a20e4c9b10e5226820a1c1c91279007e00b86a30d2a0cfc1d28157003e0d7c26684c90e6605a49a58a150285007e00b83a502ae007c1db8392803f0cfc1d2801f04e90d86a818021321109d600b815504ea0d821c9c017074a05541b0c29506c509d600b892104ea055434e86950d4a0eacaeb891d0e121df4a22401f802e0e940ab8155067e1a7434a86a504ea133c14a839306c60edcaeb801702aa0a541c984cf0d3a007c3e89351087e02ac10e83610a3e44fa1dbc27304de118439a43ab852a0e4c12083628727005c2648392874b09c4137897907290e4e49083628687385480a8fdf056e38e219fc27104de25e4790833d9f420ae479a4337856a4092192c42924e10b7e848901505723f7a152c48329561caca1f42a39c8a0fec7e182bf1ff10a561388273096657fa140c727222909fe26091310f69096e87b81ad2c750906117849122b105a63229158829f1734c6040cda94a1302014c48d1c1d005e00b814f019a00a4049c1c90fa100a60668a20802f)))) (q (q (ReplayFast.packedGroup 6 0x193409081270bae00b207ec91509b1001e003897081d703ac07e802c84eb1474303400784ea001c2c7c61f1291061e3939298801b12d438e40078ca609d426d84df128215fc4c094d50192001c485866d115e08ac6ce858f133625dcc1f400784ea26040cb897b29aa25042bf81ed0ca608bc00393dd14a2244c5114007871209d426d800d000e1a247608f6d030e1f8442087970f4a3dc4a5580011e9a274414287bf11263c3a4bdc275130253540648197071225042bf81ed09b6003400386890ee225ec6ce8ec1030e1f84420866d2ffe506451189d1050a12a4787830322bd19b632984db09c2137c481890b10ee22bc336858e93031dfc32984e109be280c4b691770ef2646c4868db11336199c43a497b80a249224a0c96d32362504333899a9283646c0f6865309c2137c51d89811406266c4a0917692ef170c49580ab333e50cc0e381c10d6525b63098a4892cf53d407b86612f62063c0914965881a0f3a4a0c22b2915227e0cb8fff29aa1acc0e7809f04411156a1b867484eb115413a889e92471e44b5985ad0c19227e44f8a48923744dc497489f9342227c4d08965133644dc32984db09be4ae47558967019202f41e680fd01f6248c4a0891a92cf3aac95c81d52a3e646c09b865312ce633c122848f08822524501842b0ffd259e0bc819b12922844501842b293525964d0899b0ca625948bb890d1162552a4b2d91b096a194c26d84df13e617344a48a03080628ecc588725326d113e22781410fa1113e26e844f25712586b64813692bb1f443e440cd8ca61094066495189c2137c11586670db9245608799a89197227c4cf954b11a62374888888931e647744eb960f13dd22febe594aa915b175c0ea819326f5229633c88a511a911560a0897b08aa254444fc6671355115613a814112f611542e685c10b8e24544b689670256232c3c1445588aa259413a8977028225ec33c88d111ba217c4448eab021e04ec4ae84c1318e1cecb59841912c111561278165257212dc13a8977028225ec26e889f0b9a466c8a285fd0c063dd2227d3370bfa180c864427592e222fc22a8275132a26c445689a10cca113c49185c109b6137c33891db11a626a448d444f8cca265426d84df089e28742e1867123b6234c4e389a991561244a76858e889f199427084dd1cce113c46888d3117a4444a6887992ffd22b64d089b1319e265433280c909b6138426e84df125628ec2e1858f115a22f443b85ed045626a24d8c141149e06544ca84db09c2137426f86650dba369c6ce93df1b4126560a086530cae290a4c1c1c3039a1aca13ac8bf08aa26c413a8653134109d613a818f032a266c08e8eaa84eb050427084dd149e266c51d86651306091413a8491035227442f691812955260e06480ef01c603d44c184d7333d260e26d84df130625044ca4123b2ce0476091811d0059115622a88be935708ac4d54455934219944d8899b1d125ec4501847f08aa26cc51144558ca6138426f86dd08aa475a4d9c4a707f526c64d0822b0cca26ae26f84e10ca61b7245fc8bf129123060919516889f138426f8675135623442278876917f23040d788be935b194c88e91769357138426f89a708aa1b724d4c1a92f7e266a460c9a109ba138433285ed1182235473349a18282293a4bfc07726fd247e0bc94f48d0706a495c45eb85320f720a0c141144665f43c2868312e2196c2548229134253c450185eb145e25fc52484e109ba1dfc30b87791352266c334891e935325fc52485eb145e185c26e896b2246431c5089685082641f24d0c7cf0bd625fc4c6c6310d0d1a0e4bf85eb0f9e51dc318868292ff25fc4c697eb1341268e1af9106931b266c4c68627129225fc26e997d0f9e47842fe85f9142206b477249a1925626342f58627145e1bfc4a4808f027e02d43878dfc931b25e44bfc141144525e63e78686913f24544b297eb12a1050644f81411475227e44f860f24a122ee44096ea913f22ec4cd897f113d22ee2f5896b268217ac4b589790dfe136c26e9251226e1d1449585cb213622ec85f496b9d5616ccc18489f8cba138426f8971133608a432d996112d6513444f887692ff25fc218842514062606744894892ff11e424d910512f21bfc26d84dd12fe1ebc3c29531110a229c3f5854b0b96274439387570e761f3422d97ed125525fe88285eb11fa22244829569327e26fa4bcc5eb145d25ae24d995b0862252249ed2ab24a124a6bd884b507f51aee248910301d2092407d86ba923f211c9f148c78ef2109432b9486912f13fc27e801130f902be0258077015d05060a086b9893622722c9c6573001072e32f8491220603a412480fb096a1ae20a0c897039617ac26d84df0e4a195c23c94cf127a242c457858d0b2616fc0648967123e197c0a048978bd6136c26f898f0b7e25aa43ec4db09be225a0e5c8c7125212bc11b857f0bd61c9443e893d03964d9c48f49298bd6282439281ca918f196424b891c90fb17ac4bc88c708f217ac26d84df1252259c4b694cf0e4a16fc43e4929925247744409111122524a624d948112fe1c944e589e3292e24a4491497f893660020e5c4db09be16fc0e5497989b6137c4c7899512a216fc44b45f1a2225fea2f5c5eb133644dc2f8496b88f2195c4bc495ba29e1094af1493d88f2195c4bf49299476171449449358896) (q (ReplayFast.packedGroup 6 0x24b460149d7894e001c56e89d722465afc79e8f8b1e52133c7a889eb13c627bc15a82bd1e263e0c4f8c6c317ad27be64c974d173927ae39b896f1f09278e253867f07f5277e0cb822293b32ef44968b8893af1734b54496f8e4a1c9c669467f832a03ecc67425b8936096a003c007135219fc56e896f16da11e44eb89d91616126c25f8881222224c457b910513c62cc24ecc96f2eaa2db24ebcadd12de2db423c8b410932477444089d716165a3431a893115ee277ca408b3093af47744408829093225bc5b684b513ae2cc4167959b15ee27cc2018b4f0e4e0e3a4ebc96f16da44144ec8af692df25bc35c8b0a92df569c598878f16821aecba68af68f1f195c43e40078cfe001c3c789d712de335ca9688812222278e2b9874b0b72043c23c87272f5618d48878c528f1f26a433f800713ae278c3a591c908f61e3c352872f0cba4d049778681027254fca5449e38e9612dc22284311b3619742b995fd2681275e33f896f13ad27860bb802c93af2b7423c89c51387126c62795a10e02300a4b7d197000d1aee32f86ba800f001c33f896f1a062b7466b872713ae314a4b7c00712de2b744d489e1195656544e18bbc93c319fc4b789a913b22fb44e1c4b50ae619743f289c323aa0fe2003c9a912de19fc0039105177a24c4440952c93bf4774440911108f25b5438f97ab0c6a5a3462940078cfe25bc4d4800713b3261c8ee400792de44145f64005800e0012450c00711410a8600382a08fb7001c3ed400f800e003a3f1c0070fc51f4e00387d290f3001c43c48e1800e2382345c0070d151f7e00387de8faf001c3eb49d597d2569c5d6496f8cfe2b7425b89a912de1cdc1b389d493af11e4089965e93ab275432b87252b4e600424c8caa93ab56e4669496f92de27044e7c9c51393126c24c8c2292df196c56e84b713925d348ee979f0932221469298010862214c246871f200203244b78c98938327044e2c479097e220488894cf1ac5270624c8497177a33b44cdc49104e119fe5b889c10cfe354a34ed35b03c519fe4d489cf138a27543e7865d239a65f43a287410cfe314c2b9869d07e6375427b899a8d3b576c0f2869d1b1e06b46a1467f9352273c3e786310cfd2756bdf8165094e19742b9813113aa0324b39871f295201448a3813693ab49442b9865d235a294c27984f90c612746a9e948d235900860109502939f27144e5cd632e9a2b724e4d74d19fd271eba68c4e938b26a44e286dd1351271656e8be9138a2e248e687cf232a1cec5de8113089927160b2810f239a1f3c39d844d232a2ef2226c7250b8a473c3ac844d0892446a4e0c9c11aa5270e31892509383232c4d449bfa7c2419494d46398cb64e121c7d1112f56482c31c838e937b125c676457b8af65a1a4dac499059e55bcab441e7acba0d140f349b189325cea4d4c9a91ad126ae3bf8f9293532b747eb862f0b9a3e024d0c61f085623da4cfd5df2231266ec7e94a8932b11fcc68498f939264b24c0c08b1a5a336ca2a8ca092ef3f5c4bb497ba2ee2f224bbc62f1e7d25c61bd945292db0324a004951a2ee31da4a4d6dd1c9d2506333892d029e32aa49fd6610b9a64a2497c1130942187ca85492b8aae16ea48dc653286e39aa48ad17719c924068078a290e121af435f86c10d864044809900d1f6a13d6392877909e9026e3bc809a919f537c155807f273d232e32f94c8895b44f4898956884e3197ca058249009a12b413880bd222d229eb6494d5017a135a452d6c9225a53540cb864101d2135c8e9846302ee13ba415d14b0e520374ac38453105657ea43ec499123921d614396552b1e0ee43978766908f1224707843507b60a24b1146dd8cba532231fc88132c5163e03281150a9b20a488884e08a9721fc4688903097a399c3d297fe89cb1f3c8ca44e1800e121432d9603047e533c0b3803926f1137ec11958089b76194735444f90d6217c24b82992d95050635997e0800f05044d0896d000d05064d080070a9a12d448a40079342137c33284db000e2894227854c800f268426f8665000e232c2724007800e26840a084db0a9a12d44ae879109c219e446e8889320a2842270c14109b6153425a895d0f22001c4d0878508ee284420c84972a521d4c49f44df800e268432a822909c2137c36e44e59236153226ec4af0f22257226dc4a909ca001c4d086550452136c27084df0b1e1b7433284dd2b06211c7558a4102560fec49785cd0a9628cc27c8f6289bb2684003865509c2137c114858f0dba1994272863f09ba267c2a5898f0c52233a2a5c9a109b6137437f85c7114a152a2c7c4e50c7e163cac1899a8b1f25b44d044e58b1e153442384e48a9b18fc4cd44e5afd624ac4a489a1000e195427084df04521b7433284db09ba292451d97550b9a27ac27286791406234c46b88292222229cb0191250a9a05e43b88a2f323a66a428889b529be284414c9018908f268400385c110f91c763c88e4e8c7f001c4d0865512a2268433380070caa08a427084df090a18fc43a8847105e2434469823f0cee03244808a230b1e2684003913d0b9a171c4e8892b0e3a28ba480c0071342195433389008b1f163c4d047358e821cd248ad5190b1d244e23b81bb0cd2669a3c5c4af0f161f323f0c5d52c311c76055835f02c51a262889340800f001c4d0466d8cc208bc2b999a923aa) (ReplayFast.packedGroup 6 0x1b62491c5b725f6248a78fc5bb25f63b4a0ebc511256d01b60eb806c9e1f16ec2db87bd25ed3bce34f8dbe9da71ef430641d5a3a6075409b4ecfaed60c62753d84f205938e6805906705723f4a4a8d6db12a20af4b7c49519e2e0ad479643378096492216fc2df066e0af41618fc2912322444a88e39057e405219bc3371ff13a967038e81028e3e2a6bcc35905ae1224a3091788a2f182c30485171af13a7e7c18f51057a3ca20f4c1e91bd237cc0ff8dfa8b071a342c14e158c923852745c5b33355210e11988429d07505418b4e7fa326537ca3682ab29de4d12339cc691802199c33996609ce752348d54e57ae220912722cb110fde2bea71ec3190d920c4a710c0732ba93856bc8846e8f7745cc3dd4e058a9214f471e4def8e765ed26f0c563009615aa6efc48d2285376e6bf83e08b4319042d04dd3892e12645594dd1a4ae0c6a6e4c6f10dca15aa503c4fd0d96281a6d8c7bd1b61370e33595489b7b1d1436c8a4f2ba536de3198f809b6b591446e4db188f61b426d7c7910809369e32a8bdc9b4706846848ed09b43170c3f74d9d8cce19d26c7c499111536362d693d09b131c3c7d04d7f84665cf26bcc5d5149d35de0258055044135b62b985b51baa1b626a3c1d111bd350e9c385b69a132a0453481811585341e9e9948d063533fe2b585650d8214124d2c2d7134933b624889cf248a065412646a9a44a3d6a142c38905ca1aa41448f21050a15d401a8f710aba381a655c66722dd3266634892d180120f641e8c22992719acad54b45a2ee30a241ec83d1689077e0ef81d7005931de3bf866b17e231c63e88fae968b10c42128b4498d745dc6914c57953e294a611c83d16a610ac6844bf18ef234525e4c41f18f52d0630f8a6695af1dfc91290e495a3187c5344a998efe48947d74a6b88d25632529c37b0811293e397872d05292936bb38fd50ad125464a888909493662433c4a43aa0a2794c9c909a948303a4520488fa78a181a271c88f09c5290607d83cc947f190c06345bd8b7a181a51dc90f1112658a51ac5d5250128ce239978e945f2374444888a9437073c50d49cf81d2273a3bec4910c82175c3be824901f6068a0c4c6290311289614c83d6944751b4a77914494431cec8b84a1d9452236a50dc1c5005928560e2818f044522b631488ac92c3491423748ad805a1b7ca7d457b86260c5c35e941288b325840b241db915a5b2422c813703b60f34922857a92c322b44b04a13803a00440d14a119fae35a2504d2632951280e2188425169d280637f991e93eb007428f49f19fae64c24ebc4772c7127561c0830685df21642398499059e0bbcbd349cf81f600b213ec27b04fa275a45ac6511ac5207640e800e90bb11d42e6865101b21ca44ea95810c76164445a888910ba273a4eac47511a6237442c8889139f273c229973a939f036439482f293973f5c317905c90f30b5c43c49c987ea1dacb9549c78382474a4e1c47d047d1666b30910b11a2199c2cc49bd8d224dc2145d4112de1001e14589bd0dba001a4dec9cb051626f400349c18dfe56824dec8cb17d9001e1458007137a2b748cb8d531386270449888812f1213042178c02938727044e3849b139127064e08e2917d927064e08b890d722fa24e0d4f908f2270c44e89c093935a646b149c193e2195c6b149bd93ea0a2c0038d5315ba270423c8bed137a27244e749bd95ba27045f68479224626f44e7c987097d27064ea89cf13825d346b149f58516001ca7c877f13d60da47a3428bab5612dc14549eb8ef234a24eac9eb13aa25bcb3949f1813634924dec4991379276625a83fb13031244bf14971a27a250693488f081d703ac8be428b8516250456e89711302022c696877906b25e624b8cadd0b9a27648cb8c530cce194c33b88d3222225c24ecc00715ba12241ac89d9232e27c42e6865313ea459c46986770cf2199cc2449f58ca62e248cc897a93e30d64c6249d986b20b5c003891710f31d2c5068ffc90ab215443c49d78fbe21e24b8d8f319ad2506aa4828a922b194cbe48676873720a4884428b93ae001c6a9828b15ba24540458d072fca34b43bc89410736336a4a0d595059e5f145f8439b95ba022c696877908fe315c6838113094244145f8914f2cb6240c484890d02f2442c43487e90fda094494b81a901920e6c21c82231942183c1e8c70108521ec21cdc4891a0e351c1e8836f08260b341cd82770626133cb588ca0922b2b7448a894118463054167959531e62e24485917d10b603244784915891207b456e910513b2314c4f884390b9a194c333892d0cee234c8888971122927c62e686530cce24b433b89ed19da234c24f8a3d10524444b7d81b70366453c45049efa5aa54524a8c2c71c410a2e1458d6890eb64044f88f9085172b7443a828b03c121d656e88058b9a3cf2145c00715ba133c26683650fb2129c755810f22465afc4f785cd1d560fec0878875100a3274c808f9105162f5a402c653010e02a4024814d0e1e2014403911111ae44944a886790f4a5b6a43ac0ff0d2e21d24f7cbbd17aa59445ce430185ea0c0423749eb93d6036406b8bac93d7334c06a8be88fdf199c3f7966093af001c56e8d5313ae12a44fa89eb2fca27bc62949f5a2be1dfc7a38c5313de5d224f5c4cf13d6314c4f7808b1a5a10a43ff49ef925a340a4f5cca118d6))) (q (ReplayFast.packedGroup 6 0xd402d4f9f8cbe06aa7cac05d000d3e262a99396815f154c057406980e201a27c3c359247d213682b82d7094a0d646cb84891099253e23a894e9edf126ccd347ad883e1eb25b1c5c716c53b4e24c849b183d1d2632987489c8b353c3eac5c10fa936d6c0c950b0352043c7224da38e4a5eaa588c6550ca22ee2491c51112451f5676987d51b6a2c4424d8da29623199cc2e867711ba2224c1e842f162136d63298ed30faa199c6da86769ea7059c00247d59da61f547a98f6e9efb39d4a674f6facca2bfa7a9ced30faa2c2424c8da29e5722244d84f1f8e4a01d2769c66b09ba3c7c7694cbba95632ea78fc6530cce19dc468910b16ba3c3e8ef8d309da71f546204ead891a11141cd4e9f922a52ac395863b28353a2e5ad891516511f5689b87d4955303745544dd1891a0e6a6d1c4791a13187c218989e95af230c5744a999646561c5744a4988ea5baa51fc7290eb12416102841f086631ea1e6c3cd23a522fe23a8904914711e445f48418906473a0cdc48f033609123eac05d0f930d9c2cb8f4a8afb445c2328a3f32cd0b862be82e08efb11fc93f474988f2269a13ac4a506b20b5c13a86071d161d2202ecc93149201721cdd11107351d36420986c8ce7421486d42858efe48947c9405d992619cc254828529c2017454c46ef9d3e133c79e467399260a1433984c914463df4b5986410c8e192454f95008ce7324c02e82852b062a7425484890ce6144431486ef09a221d4051877d12a21d34181857311451df651487090d861af478792271ba11d3664984a909121bbc268805d153a2544182830327ba008456d46ef850a324c02e84cf08761dfc9128f468ce7324c02e8285153a12a4244870f2ff21bbc268887512a219cc02493d3060a0c0cb3f80b1039e1d348fa967d1da51d36c598e9e8ddf133c79f821d30d90f0e24298d087471f5481c42df894664aa142c3a300ba324c24482851cfe128c2698459086a1df46d14285874601742ee866b15a22a7479a8f970c664a7c2908f7f2472226c8d883a31b76324c25491e12efe1f2c16f83c3050a110a22cce7f274a4d0c1f6860c85bf01741d18c93091247843e487cb1ede0f0cb8386ef05be1162377c2f50512414222ccad115ae407c84482890e990e8e1d193a500ba324c51196b30f221bbcb238ed31c9e1dfc3be8d088747324c254805d09122b4454e8f1f09a20e8c05a8f3f26da480cbed807100e639121d1cc930952122402e8ad1153a3c7c268986d0e1e28a446d85110e121b0c1d186c10d7e25d422c91050d123ab4a5480ff0f7a50d432091e50c19116635f86c30e1e102c02e865315a2324c2449225220e491ca1a845902f22a44333867511a2235488588231e5606a4722810f2a16127c2508ab29e57095410284a114b93c7e25484cf10ea02d42888f2b0ac22544bed807100e63c7a795c0b50a223d4c7958f0f056a59ec0248f149efb39fc9d296b30dde591c769439ba8ae0e6a7bcc55b0b492586be889609d5b441402e8d099a1206849128ecc9c573ab40a28e2a8e6b144439a4f6fa3c2288c44897dd06853db67d08de79c0e0afc79a4db7a33e37e2572ca1b2fb125a6922831290f31b141e047358c5201ea02ec05d03c10f0e25487348083031c020831a85bf0d0c1e182de86a70d6443c42a986b225a4154835280bb324c02e8a4986b25df443c48e78ef230ba426cfbd06252106bed9202900b1e446e2450b95ca5d3458d44c9a74a351cb6843a38d7a5d7a062c46902ee491203dc56b0aca1b0490a405d9082017464984c900f6031403884892b0602a4913925711ce0c4c947945e818b01ec42084c900e2324c244866b00d202b4bed813d008e0c5c18984a71b6e11a416d84d107821b1436883a3098d01ee42084c900e201ec02e85111926133c285884d2b0603142e688049147144447786410bab17546b648059d3e4fb4402484d80e201ecbed85cd100b3ca4beb8f508a17324c2678841099201c4043807b021e017428885210a16560c06285cd1ee63ca45248f51257e1ef4000450b80e2148405697db0096011c2e68fec89932014420807b1926133c26488750a1501eea6f951f00f5142e64984c9099e210402e85cd1ea214842ee8df90a223dcc031850b114621344248ec51e524904370934f000217f477348419926059402e85110b7666a42448f0f0c52379c2b08e4500e617f4b56933b2fb657942678fdd26d60c6c2e688409c8b144478f4de78a223c3c314816525f616ec29085dd1d36379c26783030f7a1d14329860d2c8e64042e68e451ee63d44794841f255d3d76320860c9d8b14442b5969d14524bb2750d3dd310936de25395832a3e110c268407ba74a2a7c03d80c480bb173402e8f3c90932a7cc0f46ab883e10ac6374673918a560c05a405d99261324267805d0d5623142e6870f099e3d447c18df9058e194c3d386729083375c7c346ab8e1e324cac189f323a6547c05a82ab1f221734c088f511f063e042fe80998f3a000202ecc930e1e133c2ee805d016a173404c821304323b9c76286ab0feb3f74b9146ab9f063d447948e9f109102667c18f510f4e3e0202ec70f099e0b946f38303061649dc2e68ea11f063e146fc8f130d560174b8c91ff10821fd46db81ed0dfe02626dbc66b302236da7a4c48909521342799d17717613cb6b598791146a) (q (ReplayFast.packedGroup 6 0x25ec4d1848d086a194430a86650cea234c888837b1fe63fe4ad288f905ea0eec3b894489ba310cc7d448f9886a37442e088f914e1374632886150cca19d46e888d29ff3514c5374ff38cca19447f7d9a1089263424bdc455089a268c56e43e589120d646cb89a520ae0f949944973a92e2b7222ac44d08aa25cc4bd8fef095e102c7f6843315393fb61af869292f73fac2158d1692e711544bd8973085634527f0c4f3257125ce20584af091225cc7f2497b889a3f844bd4455889a3fb422a8fef8c2a19ac5f8862f13552d1632886650c2a19d44699111168a2e944d68cde88ab2b7468b8455226e310a22ac61f0ca2199c22a4fed889a3fac7f486510c2a199433a84af0b823ea454e4fe98cd63fa27f5c66b15ba3fa61af89769fcb194433286150cea234c88889ad118629da455d78511553f8656e97eb1f6f2f7cbad8d1692f73f944698829222225ec61894d9171125ee3338651078625ea7d4c8d50fd2235c3f5870122a65a84ae84f0f8dd6267a77bc2dd1e1d3a9607a84912d9209144608193248a569274fc6650932050a512c41b14490d560d883549bdf393c6e2928900fe496cadb4ded8c2a5dea6dacc431dee34ca5eac4a701ea0d7cc67869313e620068db91d28faf1f5c40048f9886640b20f3c8f903cd28f63288bd5035a170451e4bd587862f5212ec1291bda09723acc1270eb12e9625099a096c7194ca40444d8276370c22649a7892e126c61b41f98ca662bc69741f188ee1954333849b03f219d44d381f13031063613c87271f9904ee2b7818d089a2d8c02e8a67165a053c333813b160d2d8e0c68ba50ade11347f48b62974b15bc0c68ba5165a1134a128b070cce63021aac08d0836081a0c6c44d232e063402e856f06aa30445478b418c3e282a1aac18d16821734333818d00ba15bcc5888d122163a941aa4b418ade11343298b41315e5df45644355829e37ba0c6c44d031a12941ae8693025a05841aa935326510636226812d0ade3a7c3a591d11b6a30447d8818c9d3f1134096861f0ade194c333867511a64444c57844d2efa2f448e8913d19793a2e60f8e6a9bdf30448ef8cbc94932e149c28c2c9247248c5d4491594922982300c497113904eeab3977d265204ec2fe860100ae0d540b2836a9157230c5e145bd88ea11cc552456f889a465c2de856f16110636c79890d116206323acc0a102c116f62b785bd0b82199c48a805d165d16f62b785bd0b822e9432886670cee234c8888da31d1516f65d28737089a0d743928f428b23170c48a456f8b22170c74f85bd00ba15bc60945918ade16f402e85c13162234c88898528adf199c32885910b8619dc46b87eb100e234c455856f089a16f402e85912efa199c32885c30cee234488591df197d16462e085bd0cce24547f0456f81b21ca42c8814b0eb215bc6f74f0f895648d22dec5bd124b1704b3245bd8b7a31043288667124a1704b3285bd1d4a209e33388d122163c3a0fcc4771f6e3ea4a98882703f265e27dbd0f908ee3ea40ff9530831b04b43a58679031a3eda7f4c74b1b693f962e098b09fc75dcc5d14841808a02ca40acb13084e49c22dec8411d4a11341ae84a50d2619ac09693290e960d543c68db52616205431985bc9d4b5df4226484d8b821ca4a2c459f86ba0b5c426859e9b6b04b40c6484d81ea21325d2d497089922be21a8f8690831134a4b861f06ba21042e0867890832344469910b222252aca7588c316f22e8c33391df220e2e9231dc5c123b516360af8161008a042a208d007143a4012021c65109521704392861f1b6a304c16788412956476c39d890b054a18ec3e688af0fd616343c2875d27fa1c040218c39082223da6dac35f01ea1a4cc678c39185e102c0bc949a9a6f06a4c55459f891603d42cf97f1319d346e1a390f52b81307e46984e1a22263ca226c44d16d61384226861f15b601746688a0b8b9a590cc794923a70a32ca3ead70f1d491386270985d089a1f54bf584e1183e199c59e861f315e19d467488d3222253ac7d98ce089c3194c270844d0faa5fac62644e189c211345b544e18c3e62bc333867511a64444414925303525c9408b8115021e128409f844d0faa63cc7f185c71246282c65e8d37095213841af8db523222f42491d11129d6248c38e8d1a9fc74444c79844d0faa3f947f18cbc9fcb4444a7598f3035211343ea87911c9e32cc7f1c35f1e793f4e6709385177111362e0844d1fa63a7e06c86511d3d3f4e2268fd31fc511362268fd300ba32a2226c7d51fa63f94a748fe500ba1cdc22687ef8c3e2cba226c7ef094e059408791d30e4a11347c7873b2dc51fbe32887ef18253f967f08fe3a95624344588ad10cf13f8602e8aac9fbf49641224fdb81b260e27bec4851ef93f4e3ea8f3d06be3f0e39b87251f093ee608781a92da52b5e3338ad723be230c5d94fb78c3631227dacf510f3a3e0a7d9c4a90f225acc402843527763eb63a296469f57230c5c34e458cce137a649c61f0c362d923eace450faa324c7698fab0ca63eb27d8c5c7188d3eb630f843108f2269c3338c4c992744dc6494fab8faa2daa0f8c1f12755113e20a844e9227127c4894141802a05024eec2b713b90a4636482909f5319548f147d58afe1f52355c4330d550ed61da970493bf10ec4ef4a6b891a29aa446c4b711192256251889480b7) (ReplayFast.packedGroup 6 0x1be370806f0a6a0afc04b87f30e4223824e5c65315ae234c8888829186e2f44aa98ba5252e1c7c67480c922f23a2c65e49739a7e187cc578b949183069c31b98ae89b71e1c47b4349896a08c424598cf08de0b8c2c08972855306c40d78c3683f307e461f40c389b60aa4457844d0186066c1bd822f095e19ac1a487d11395066e95c88c11d56074c359819b023922d62e68ab481870aa426d822f1d56122c457837b086a22540618fe12d02066a457c44d0cd618bc021861f0ca61dfc7c989eb15ae234c8888c6a85530aa4021844d115e313c61f8653147922be33388af0ca622d2560c4752c6922d6cd0849b1a9d22be6a888b50b150aa60218c4d0086136c15484af086a2b045ea88af0e6e2344885944b09421854226866b171218bc11784af091e0dec969874b0d4a61342864b899d16329a457c847115e1dc45c44bd58ca62b5a5c4c8d111a6442c888944b08921284c2e87b69583113433580071fda187c317896f0e6e3e3a41cd8750292078a154c653089a010c26d8b890552313456b88d12216010c335954910710aa65c4865315ae234c88888d122162b04cd08ba5297a112408787b9135a65241548ce09713313c48d8d24958326b46164a4997ce060469149239aa207c462744db8086113432984db1ac62b5c46888d311ba442c888888912462f6cc438b8504622e24c7991dd17520d145dc49238ca6113402184db1ac62b5c33289231492234c8888a710b1663cc6614a7186f62f7c2468c569493194c226804309b6358c56b88d310524e1451e8d129247194c226804309b6358c242866b2a922b5c468910b0cca20e461f8ed3028520e6c438ba519e5162e30f8a7089b7194c021844d09b62b5c46988390b162f9a41cc8390ca6113402184db15ae234c41484af17124e14bf58ac10b9a374463948398ca6113402184db15ae234c888883912462e14c798ba5175222bc5dc492386f610d4243986515ad20e6329844d0086136c56b88d3222220a452499a1174a11247e98bd5047e0324c7987b91072248a5eac0431711136e0038be9172a199cabd8d25090e10d41bd84da976b173454741a7893e1e1c0d34b95afd6313a5c4c9ad17892d16026988e849b16ac1264ad78cca661a55cc475124b1704c614043924a010a3b5c49101ea1daa538d59d0ce928f621892e8944b525c5414935892e24d4b7549a388f23a7a482c48d2b49010e02185c3089a19ac4d186151209268e09f89a293fb12245ef89f1886a13aa4d1c44d000d25ee0469726920b18bc7c048f9915e0d4a413c5c1288511561a38972874706c40d78a8a850b19ac4f840438086079e39b952280871154021828503ce2b3c246844d01ea0e8c3b5d2b91d564cc41d2824487471134c2583a311f11d8e24e8a24874719443328675104e31020f3c45500860a140f38ace852b0bd4c1b41e792f612d42468651089a187c0f3835b2d7e111414a86650cea234446a83a310d6208c3f481b10ed6319424e87ad0ec624123b5c41b040e021c43a4295991617046e898b083cf25ec25a8231089a0a5416b812903ce097a3b1c9fd02f21dc4ac443a39f5231ea14ac97b2d7e113430f86510cd61f4499b810d2e8e576c375829502561d8c3b5825f1346199433a88d3091a111451e83bd1bb20e8a51ecead172925ee22694970ca23df447cc6510b8236d23a6c4451dc50a16246844d0cd612a4142822f0b3e1d3475596c9257227cca6380192cee0914455c30712ed1d363288add0c2a199433a88d122161d341a98ab88e9b1854332867511aa1fa45d28a8b0f0e107cae887011505167e2268fe8850b1134142859f2c1e1134142859f0ca22b7430a86650cea23543f4882311a64444468886b11f206c43a6933712f61e1420d83dd1156081a3a6d6bf09521d34267897b25725bcc43a474dad7e1d324b9d7472b751d364bd84a912e627cc3a6497b918629c24b9c48d1452236c923870891f3230c53c48ab857e57422cfc65115ba1854332867511a644447f988c314dd0a16bf59497050a194430a86650cea234c8888a3d0b3e06c4226835f03ca3b822cfc8c316fd0a16bf5844d11f225ec5c4404388aa113402182850b3e2b3c45594971689167e1428add0b3e22ae07a849125724cc47ef459f9a6619443358c432e7e62ba142c6511f6e199430a867511a64444455404380860a144b9859f2c1e194433286150cea234c8888ff32f0a2a224b9c2851fca509432886651fde2b5a142c44d12e5010e22a844d176a3fac02186150cd618bc14240438ca21854332867511aa208c24484a91fda2f5407a840b048a05e46f6804318412ed622684551fd63f942268feb147a5fac56bc6510c2a199433a88d322223eaa51ec6510c2a199433a88d3222223448858ba515ad23e63338a3c88ab115447c88af159e0d141ad8d9691f3115422688f9176a354c56786511d4a3df25dac8f908aa11345da89a29f5317046e84f7d98822e9467a4bb58ca21854332867511a644441bd848d176a2f7c5ee8c57a22220a48f34bb58ca2230c5da4bdf891a569416c84af06f608c4b388289050e0f6c27995bb18ae097a5dacbb5174a2e024d1cbdf12f717047be48f988aa25ec47c88470ee2194430a86650cea234c8889448908f12bc246837b045e11bc16c9671086a5bd442398411c9e01fc8de48f988aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2e63d838b057a0b1c70e438ba0420aec72e424bac261cdc6308c79193630146369785090608ac16784a10ef2240c15288730716092a670cce119d20b041618e5c99d338dc162908a99c33f647fa82c71c2132f65228592994f329c7028324994f14dc2a185451c8131ee8458e37057e40420fbcec71d7207dc6f44c6b9ca660842988e4698cb38fc728405b9eae37fc7768fa300b63c6262bcf851f3214e47b44c25a74a21242dd42ef982e0bbc6194b95814e02840164b8982aa4d642dd4b6fae92426251ec16b246117a607895be87ff0fac1ff45e3a7ba008208cc1ed1479019e03387d7023108162f185e904092dae111821f015618b2306ca1b0c192cf60558162966b0d7c38c4b1b814a135a581c97d043d2bee6bf86ac959331e41b78c82953310d41bd984d0e124b2c3728dc494cf0d8c0af4a45899e0cc251ec61914210bbe13c8c04847320a41778238906b04b4ba9426d884a09b23fcc4311069037e3fc80de8cdb03dc2b9866d248526464d380a513210dfe0559658869b11a41bf834c9477087c2fe8226943334ec0dd8d6093d708c475584b5266e0434ae08f0e8b27164c6b248e1853223824ebc64f013509761ad82d704b9272e093802c935f04b477d49a7a6ce667c23281c1038e135c1e494909323667c09581c1038e0f240ac49738cb2275a49ac0190449164e2c98d549247054c9b2491585b65a7a40eca2710e5164e40e87250b2523863e88f3484bb611c258825c8b27525c89b8593184a301423c8657093210bca4148ab88f2195ca4145938936164a446c09f005921e61bd8a44903b584c39b81848fc7049cbd647e1895e46f49dd8fad0f991f56087998f04411eb60c8819900591dae36887e08e2b0b64a4846d78c525b4a35dc419122509b62178c7884d709ac13688728d6365f43e785fd0d0d1806288924d128d17ce242848315cd167e23f848515d5162e143802c8a7f4d949bf92b68a17251c31286410c8623bc343424b8efe424a0c9c48f2a72064c359824a881b1264206836f328622fa269c6573331115640e81bc882b0f6c3e643dd86f60f021d3c1250e96565a1a4c6252d390cf61d396f0864b42a4867853f1ca50b8ec30985f1c7509c62b686e70ac9094e1928b1280df01bc5b9419b8efe3e8a0c3c779085240d2037c06f030e1cdc0cd87cf2b222cb20cdc06f030e1cdc3e795cc830f1f3c0c3802b03362c1c24484a7285e2cf426997bf02ca2c6c8e6997d153e0fc479a829916a9066e3e788cb049e299ca178b3d02263aa4a3487d4830f232c39287cf1f4e36ec0158489239a12a4a18871509a60c1417c873132a23c8435e833d0a1629620bfc4452c9d030e741846910f101be5ae80c316de01bc487888923ba55245a140c381862daa0bdc1671141030e5ae80c302f61ae40bf82530cae11e4a67889d121a12643f68a9916462bfc0cd8187084a2cd2129c657284a2bf40c3842f15f505fea4b8479299e243c44491dd27ee2bfa0bdcb5d018611e4a67890f1112477451d817b2dd62cda0bdd42516065d4420a8afa8187030c5b54143845e12444d240c388f2533c486890f0fda22248ee86b9018605ec0a18aff14ba5a244cd8ae882f711e4a67890d0fda195c0bd8a5714b6561c0c38a55084a09c42478a5e82f711e4a67890f111224343f696892b4e2b9c57e84c104e210942478b2482871ae40a1960f14ad050e16b8479299e243c444890d0fda5a24260888d00521234ad2822f15c5030e23c94cf121e22248ee80c302f605fc0a18601166d05fe3008b2682f7569c48a414388f2533c48687ed0e4a195c35d9801092e2984b448aec8187180458140898e964ca4340812d1bc501bebfd8b60801b010c061866b089a00344d4806f0112194c56b88dd111243dc6a7408995921734b328d2e80df22bc254866b089a0034061806f0462022475592b913e6531c99880192cee633c4558a0e811319ac226800d1352010c061806f0286194c56b88d5104618540448a7f06aa2e62044c04301860034335844d135201bc0a1841f0c2a194c56b88d5104606c410388d322224494aa986b11052580c0bd929700721fa4468886b02fe0d540658089135e1f8c39087870ee6574434586d707b905fe54d87873219050e3298ad711aa208c30a8665159231fc04685cd1012043c12f81a912f501be335844d001a26a4061804300de194c30a98af189901be1548615186e194c5d28e6b04a633a4469810f222247440bf400d915e030c021844d00de00346b18143096a1dac95c8eab284a27cca6393312ffa07e622a82e28287194c0a1400d80de030c021844d0cd6167c329861f0c5e25cc56b88d3222205fc0d88ee903ca531c9988eab284a003408e8171069105fec798cbc80df04fc0618043089a05fc47081f9083e06c43298ad711ba222446a87e91046234c88888d1117a21ac30a8665040a081c01987ad126a1e1c5ed8a190be657441ee95530ee61ddc03741f98086030c329817f089a2384332858b1a5d050e30a866503f211e44d3814291c319ac69f8be91aa2121487b8923083e125c44184b5229234243f4895d0f0a1d4cae8417fafd6194c2268043018625cc56b88d50fd2208c46991111052234445e886b0c2a199409f82a9139662bc4c88b85090a580c3db95530f0e107c0bf87730eee0f742f995d1040e) (q (ReplayFast.packedGroup 6 0x457c75588a513661a5c1439655052a0ee43b395db0d8a56ec6ef85b108d504361c9814103f2646c00388a51b4e19acc4d88d110be123425a82310fa225740868745133e11a41e9951d086e1a5cb6e43d3896a08c4246895d021a1d144cf82cd0e7634c424e96b71d550c8e3c38322872707e425a8393078f0d948af43758e020dd21c9c1f90282448c335991b07260d9cc0584b5046219ac4ae87d12e8e576c086905d0e66463436c8eab0c5a5a1483787690d2e16c481c83bf0c9a1e8caf886631ef2419a1c9c4b5091e0dde89189b683f344dc0fc42b38e020dda0fcc901056607e21bbc787083a17ac43887ae86eb1e1c20e832329390ace159837500ba121c7ca837706f610d4169437785664ae402e96bf2de612d4335862f1fae0a1458e8f3f099e21d21baceab026212d44f992b900ba121c33596c90b5657543178fd72ffa13ccc6796bf05ee0bec7e48b1c85670acc2438375096a5e8400642b39f2a18547558131096a27cc95c805d05ca121c335800d0afe100c1bb843517be27f40e987e1153218bc788923105663e446fd8f152dc23d921bbd2b91d5619ac99896f3003218bc0f48285099e25da1bad8451f2a2b5c469837514e22a021bacf95308a2b5c468886b159606c420f87870bd62a72169c6651fae194c33a88d328a62bd2150c41d28f907e648082311d564ae4087813109de0e4c34781f914aa296c53098f30be608a4167849d12062424485885f10e61fa442d82d306520ddc1ba83c713f223c41e9803b019e0a8437d87770f5507e6277984504623aac95c8131072612d44f984870cd62a043c589a9266207e456b89db30c91e2e24282291d56043c25a81d515a22ab401782cf159663cc393849d083e240c487967310f6217c067837706ea0b4c19482a107a61ddca65468f920213bc5398bae8727121c1bd8435112a0e4c70d83472b821e2c3474a738c3e29ca564c48706ca1352277ceab026212d44f9848702765e842d584ef086a2b225d7cc5f0fde56545d74a73896a17345398dd10cf1317e5739595165d2b9e5058ae694e7282c62f446b8cc611aa480c14114e60174335890094e729cc1b3866b12ed29ce95c8367096a19acb9b8f3f0bfa2572436c5c731810c8e435885f083a291c191886c8afb32ec69744ef894e1a4c243816523a627cc09885ab319e635c27596c68277644c09d41c7b1e629ca0a0d13703c104ae0959367333e116c0e081c70d6605042be84ee96374d9c232999f2866524458d4c6d967e18546814baf8c3e2bd2564c4b513e64ae499896771d56123cba781f92a55019e06780668f93184c5f64763ab8e1d8a195c2d9271509a6a2e812b333e07040e387830d5a4bbc46c937e80cf0cac197826900cd07863e48ab7096e19ac3e881e090c33e5455247c990c21f22513c6131ccd27aec22991123ae11d453949e18c26001a4dbc95d0fa25d1c4f548619f2a1264329866508f22182480c7d105091f2625b87c890c3184c8eb45d38ba6062a0fcc23107c607e4237481da96a09f439b8fcc8e7f196cbd991492ef2400213ec48b2fd104a6052821713c1016e094827d00b65fac619405b84fa04a41ae8ce706be32e402d94b5179644f4485885b13f209dc4818c790e4e002c11482cf090612a425094b710e61cec1b683310ae6309426684cf0b7211bc190c15525ca484213ec1292fd604a4254835d00b652d41af8321021e05541988849099e21d460289b718c22e7c13e8c6c8643016c09494b52f9a12a41af873f066215cc26785b90e761ef41908c0518c22e7c23f84a1059e1c9c89e8373120621844398a2715910c86094833100b615cc2dc87bd0e760d742db93a50e7e52d41af84cf2f9a12a423f9455182e2ebc63d84a1229e1c0421489031202217c14c8321103a330263dc4cf0ef21c042148eb71d664c1c75a473f82520d741af8cad28aa31b21b9c47f2f4904a60948d5484fb12841678727045611fc32d913d2ce6033c63d8903121620cc430887310b60944933832905a60dcc1b889f900d61cfc13e4c7b88fe4444cbf49679b96056a2c7c49b23ba21fc440910b04ae163c12a46398936113e32d9480825304a46954421a92209b64e5815a8253016c094910504da13044408829084218e45f7442198f604a4260887f06b64ae40d48b7322463aac087827f993e34142278d44825331ec13f84210846259c09497772ee9259e211805b197a259c5a18cd5166532f665e8cad2d7a2eba65ec423197a335624c91dd2f46220265eccef22462d0a13fc27f19b131ee65e835b2c62016c65e8c7b0fa203e41f989d71ba931eebba8c7a997b016c41a836298f71f4421f8f5e8cdb1984336424b8496384c7fb82bf1f810e3e1c7888098cb3fec2678fd88b27329c63242bd88ba4ac215cc015002207aa15ac1551d55016e89b805a8497092c15c82c51c3d092e81182b71cbd016e2c9835f06ba1cdcb098cbd0496016c76e8157057a0a348e58cd519c20ad4747901718f6406a670d6130e6e3a347898c7b1fcd3356b0987371d26420483b8c7b8b0e3354a2a8d26857b3f74612428d851a0af416182b520410af67fa82bd1f7d0a368458fd90572404202dc59306be0a34a068cbd0e6e584c1ae92110dd2591c38792cb0a421afc02d428d997a164c1af96130e6e0d741258ce1051e0a343468011055e) (ReplayFast.packedGroup 6 0x43c08a88d309e60194333844d03da17cc0d989631a6117ce32a867511a620a450f88a089e704fccd484f32222285c2f5d13d0a99152e33587d10942199c32998192a1619d40d4810f11a2442c26e8bcd1cfa2bbc36b8bd909e7171c7c54031821a314c086841f074213bc6208499006213cc78f8c4c89e75fcc30d84f28063126433587d1006211342a58477097e221c45886790b823ec43148f968a973c7c5c24031893219ac3e88031170e11dc25f8887116219e42e384f398920b4605587350d1100c62bf8499027e19ac8ee8f971e9621fc443885f116219e42e38573253e18cc42787831efe1cec087815302aa0cb4933832f1d02381c91c82d10062551c44d44ef8a96199c27984ef012655640068b6d16be560446e88892cf22c7a2a5c54b18a517564d884e189c222022a5c4f309df556427744f38cd61f441b18f4a89df024c22644c38ae666a4288864d2e6217521d0c66b000e01741d0444981f22cf220fc14b19c50faec8c80ab02f234dc11243c782f20c8a1cdc5c1116906de24f86670ca619d4c0c950b11a606dc414854d01764a5a1c9c37b091e065ca6a898316050dd627c802c856702ac21d8375335218a40cc81211269052e0a582b3021a30841cd83930cce10ec32983c71776121465498f3318224342e387ed116233e411e8675015652ea1e3c35518d10e6e086814b056630841cd8f950ca6626c468910b2b46234c21d848707d60f1c5dd43eba8a60dec67543c799d60c060cb822f0876121c251837b122e0c04275439b821a30843338ca9029e2ada1c9c35f251d0dd63149918856704340a58c210cce194c67a849b08f2152c885867b04ae0dd430982b308f207b45dd89e71a0605ec4b18829117633aa159c6130c1e340c44f89631f2a2adc65495a7056633f21bac4790cce126c2a5910b0cf6095c329822b029607b433a874911a6102c20c88292222252c0bd97ff0ee22eec2478197291e33aa0bdc06502f608f21aac43b090e12a4268835f032e633c43c95c902ae21d2191c43b090e095412b81a9021e087c581809f014a11a49c596768567199c30d8cf519d633e420c80fc8297338c086814b167e0acc0068c21296a199c30f84870ca662bc33a88d306460d7c675843507362eea191c61f0cce194c33a88d3315e121c191837b086a514c7458ba085670e4c24382b300ba3e54636866506aa0dd452e8ae90b9a550cc5688d111a61dc488588292b46580c59b8179322d0dd61aa8393056601746368f95090e06bc1ba837b086a39ac46988d51046514c53a897b171d0dd61e381af03ca2acc2e68ee686ab0e4c1598f950cca01746368aff150e2dec2e6954b315a234c46a87711052208cb018bf502f20d54c8e8c188567121c159866707d6187c3298e6b315e234c191837b086a514c1ba8a7487270e4c02e8f9518da1994329867511a2234c88591111842568c6758b3f0ca6668422487b70ee2211a1c9c2b30cce0e4c1f5ca5d029e2c8a1e3c1af0c3e23021c9c2b31d1632a21c3c22f112a5acc2c0917c86473a2c65242b395fe2a1c5a08c0685430facc8a414b821a33d459f80611841050632997f6821b44dc08681410566052c66f958319ca0c8c5d88655313623543f4861318c6448c66e878705410c8e08681410566052c66f89e302820434159814b19be560c6728ab119460c8c5d886552a2a20a4469989a8647050408682b30296337c24584a7138e328cac18ce50462448c95c81f919ba11bc3c397d3070e1c9c4de8fa482970e4c67a84a72b06001c21d83c7114a5bdc4678b11064619942538eab021e052c55a8613104e230a0a5c5cd0cee202446b8087100e21d40a580d718cd0f1e25383c6872733d42539583000e10ec8918e8906465afc3328ab70caa3aac08785cd1012021c43a8c688647199453a8b8f1766173430987870ca61c0420e83228567050408682b32fd633d2191c67129321eba159c10d19c624040868b3f001a121c3358393135218543ec82b30ca62b5c46988d510462eec5388322856719ac4d482b31546611460f989a856719ac4d486150cca0acc1ba439380ba644c30f8ab70b9a19e4469882906ea5454654437594162e82191cab719d60d5463442b3aa2632a2086d137021a0e4c20f805d06462b7454a912325722af40d4861305650c8e20f8393021a27647ca866522463aac08783750caa173433b88d118ea0c8c686441f8726043420f8aa5059e448c7558abd021e1274c79890310be0ca414c8a94883f0e4c0868141083e130cac18eab000e043c27785cd325e32d2277c6651746184c2e6895e86eb2f045c8861306e9130e6588bc30caa1734ad48906883f12d41c9810d028208c489192b92d7e0704261848b03f211bc1c386910d3226cc3ec8195319e011402783650e12382c20f44c3996253a44948d1288d71db41c3441f98b253a463943d381ae03546594393821a2b0c0868b4d072604341e984b51f2a2f544698829083e580c2e68dd131f5107e25a8f9517aa17346e88b9087a72d3488288ae87270434561810d07a60e4c0868b4119690f4e086814107a6297c55f87d9115d0f4e0868b4d021a22bc3ec810d02822d04658439394be2c94aca8aea821b12d49b3810c868f0efcc2d981a83f33aac25a95c1068e130cadd410d83f212d4335991b07261234086843b2246))) (q (ReplayFast.packedGroup 6 0x10743d788f311ea23ec42f886b222222c452394510ce21d3c22587b88283107c0218141078e152c0868285086a0dec24385dd05a50a1627684350946121c2ee866b296a3fb43298b090c5e3f5c1428a990e6e1284c0c81a91c9e1ef428644ed89da23448858b092b5e29a22a5c3c70086107c0868b090942152a0d3d5a30376442c468943d313618dc33781a68a9717747eb8653303206ec5ab44ed8cca17747eb8e6685bf121c16f43c78086050420f810d078d130ec798c12878f0c9c1e343eb9dea3b8c2678ee0878f0034243865315ae234c46a9111104663cc1e3837b086a514c6098b870c2a52d4b02817915225a3c64c43c78bba19ac317861503ca30e40d88ee883cf1a7c27641418086107c08681e7078e2d74584861302810f1e1f583c7064e07c44d143eb878e369c5d28c40878f441400641e78086107c08681e7064e079c25086650bba0eb45b18b2e875b19ac594865331e62434458973f0ce90c9e3298ba483cf079c58285d515f9079e3298ad711a62374888888923ba63cc6064043883e043401881c703ce3e541af928f064e15fc0218b70864f314c34786531f2a0d7c07c84a1078e542c087815e83cf0c9c2bf81e6864f043420f8031038e314c193843b090e0eb466986530df6130c06494d517d10eb6003813f075a10ec25086670a96274c5d683750c1e0fac30d8ccc8a970eb4329843b090e130c5f64327821a00c40e3832718a50eb6a5a8006864f1a3c1938cd7078e0eb2261c481059e1284115913d1206242c486887310b61fb41b689f92e1608f21e3c66b14210eb632a83878cce307c33a4327800e52d45f642b38b821c043b541c7883e0acc32883ad1b42199c018857f0ade12a44b18387038e457c14e835f0942199c32885c12b0232ac46988d722221fac461857f0e6e0c9c5c6872528b10c9e3958a3f064e3cba0e3c05d038e234cac041c78afe48bc8889553038d0eb601882b3083e04341c383ad0afe15bc254915f06be079a1d6c05d078e5d341d643c794de53a45bc43ad90162a121c3c031056615fc2b7854b08761acc1d64361b1663ed2191c16102be027c35642b380620e1c34b841f098610ec35982b309522f9c32983230c1e17cc0558ec4864704fc2508667045619d4469848512960dd2159c43b0ca6121c25484d106be258c14e84a105661c3c1b08323078e1b1630d8cca878f12a4387843b090e13441af84a10cce0f1c33b85c719221bec43a896d12a10c8e7ff86672a1619d408788d111a6539488588290d5a643c1914361856610ec3598653090e12a4268835f29c2258c7ff8667304a542c33a9819021e23440d494e525de442c35687bd02b60c8c0009401043225441b08b92878f234c41488d12216120499e823d01920f1a359cfff032e535407180ef0d66286c04f821e8b0305ec12a44c380620e1c02e83ad8876121c254836509a10e1e34b83870062107c22684a10cce0eb43078c9333521a24087873b04ae20dc43192670fde0d7c07c8dbd0f1228d21d6c44d296a194c333866b2a1619d4c0c810f11a606a497799a922221c7431983ad098663cc59744c3b15e2f4caa98727197d0eb61af80f9305636f21c3c031083e043422684a900ba12842438653098608bc330917d070e09241b28a2309a20eb42c08689241a324ca8544c380ba113432984a91592128433384c31926622cc0c86750352234c38e911131e61b123b6c7bd29f9130e2b9805d3352130c08788ef0c1e542a362ca5b315e2a9a34bc031083e043434b86c48ed74594c7946ef814a223234bc6970dde10ec4b18c3717fe1da651196e48e931c4c11246ef9d1210ec254896329c2457c511835f05661c3c3778c130e9263cc37d860f12162434064885b0fda27e4b01827702f260dc11382232922029450d4749b1e6242c486885b116227e433c82770b8e25445fe46ef96ee2e0c2e386ee8d2f3134744805d0d2e1d245488c132b2a60923a4ce890d2e183c254805d0e911a5e02e869718251d262b984c311de5382261c6410c92130a362c031083e04343628b090e9211343b497f318260d7c07c876d0b8e312434487411b7a1a443b58771224a24243f48fb31802629c61c476d895219e46e88c008ed31134a5a8b868e931134bf998f31206243442f88b10cf2171c62499a90d12043c39d9267065a127414b880518711cd6bf98a0a8df70b3c4a098f28d8b017460997f30d2f282c548468f801a2db22f9c61b1ab117ae24286672a16606433a918502f5152eaac8f9489df19840e480f71ce50e8605e802c83e319545c341b3801a2c2a0c5c6772b022ed2070c0f9062d00c620f83a1021a13bc01881b31aa61284333813f028211e425f887f1102221c885882910b222c412b867b2b02045408b87c90caa07c44cc986302ce00e40c5880d10221f4c3fe826713f203821bac6550942199cc0c950b0cea019408a88d3222217aa0d9c41f006204341d084ef03661284333813f0282183c1ba8477004e12fc2e3887f2216095c33d810f03525b4c51683c38c72163a1bac4a106ea3c7c5f343758cce609425099a90d12043c39d8257106e442c431887f318d06ce33381b317ba0dd41e144f3824216da1e1c3c31a9d0dd630797372dda3ffc28880ab33521594093812106e906ce33587d1083e1284333854b0caa6064a85867500ca) (q (ReplayFast.packedGroup 6 0x52c250810700861774335950b311660640878a810352065c89689df05d2077431641a78cca0c640d38acb132634c218cc1a7197d041e1c480570086177408681073092199418c41078712015c0218613020e0e2402b814b059e12842c886550086177408f866b2a86606446888d311ba06a40dd885f10522224c3d89b102f2182c6988437095e60d414b87d12b321f2a083c38900ae052c0218107094217aa083c2370712015c02185dd0896041c46988290296128432a98190352164408f866b321e182e21d8b6a8bd717742258665322233122c8c38900ae010c33285dd021a1644c2485eb2a262a422f5c38900ae043460945918caa0e2402b80430bba052c08f84a10b220dec21b85eb0c162784aa1981911a623740d48829111261ec4d88179159e121c4a4460b93de56ba2f5c6550bba112cc458aac8b23128432a85dd0b222784c0c81bb1595165e30982dc8b2319542bbc613311515a6217962c8a1b240c486910b0fda14320bdc82902f5143612a817ba21608ac12b826b02f513b6096857685d3089c10f860f3075015e08f82e900ad0e4e21b83928897184c66b434d90562a3a18cc6530cea460c26142e9a962370a16ec6670cea234c1158485129617aa0a4ccc5131e2eaa083d5431755015e08f8319069a15a40cb82e90292183c22597f9159e278405484a5225a3a24c6789df020e1904949805705ba57fa1a6c2e902920c6408f97f90b2e2782174c1490c1e0c648cb811f05d2123c0cb85691b8610ec252912d1d12633c4ef897d0c824a4c1a6805708d257fa174c31902920ba4305850d0c2a129408f843b0cce16444f08fff09da55b4c1285f32c9a58243b8871f0b4a500402596230e960f84ba04615823e184c00385970d89143608f850d0631182e0a4844b0632047cc0596ed0b2f3ffc276c0a90dbe04cc1f099a902110ba68cb8c13170e5454417890f31e50526225831909da0ba4567811f032e44b474498cf02921cdc9498045245e02c40ee8f8e85d313b4c22844b023e2b3c243843b0b2e199c33a88d311ba2a044149297222208ac24294532aa60db41bd8aad05d221ec24f8aca8b2f465c54884ed863213b46e1811f032e44b474498cf252615de3a593648ad3065c247837b086e25f2286c43b090e1432276c4ed0cce194c33a88d12216112c18c85690aee568c0038a0b0aee047c21d84870cce194c33a88d30b2e514c4be8b8d043245022cbc469078a194c24f950b021e129438e96e72bfd15de08f843b090e199c329867511a644442bb951331221dc45e98361323915de08f850d197d15a6662951317b913b68cb84ec8a1b0dec1b0897c89db282c609444b896e370a1e3cfdb302e304218cc11f063210ec6e143b5a616182c971436186f65c241d687ac8633047c18c8227033208942598dc3090e0d843a593290d2a46941ab846905ba286caed918d2c2d0d8608f837b2e120eb43d696dd26510cee03188992a5d0c661e39197023e0c64744819729aa0524c3a821f03d617f431480010e1e0d8218ccdc3090e129408f915f078e465c22583190e3a18a443a92e30e1e0ccc0e79277043e35bc1da4319823e0c640cc850d1fe2640419d84ed2595143693b8f912c2a0cec276d5db23910c6610f83190572400a225c3c70c1e465c08f844b000e1d2c9948a3b0bf21a542dd444b8cca194c33a88d111a6442c88886972b46316c89e8b92878f047c1bd970909560f1c243915f075a1eb41bd84870d9a12acb6e952b237a1a7c19d86a4878f19acae143ad846a3bda1a6d4d51d1261d40a481ea863349dc7c8807f03d64b8c00a931c85a7402471882bf20c5047e1c48141232a165c08f838911f20502092c11f0712050400681251f2a185402e866b05a60d143178da8824b12ccb2e848d06b604946cb89a485a70e240a0866b05a65522092c48d05ae0d6c07c80e7078e0c6471e812500590b4e08f838906a605020d9c665106a001a0c2d59709dd047e169850d089a0034329811f0cca626c46988dd222222240d98185075a5dcc6d18b2c830b1434006865305a6047cc4d88d32222234488581b32b460d3421a8185091e08bc1bd844d071205043358e0f05ba2a643a3862f2dba3a842d594a1280a02042b484ed16c90616286800d0ca60b4c08f989b11a6444439b866b0cde1c940c2850d001a194c169811f3136234c88881b311a2184c88595a3069a0dec1c48141090e10d44ce844a869b2d54a558b2683672c1ca558afc823f003422681b316da2cc43338d9481cf0b7408f857701ce031a092c125069914361c48141106a1432305c6f30c151d1e1bd84871bdd1c763a3878d228918ce09699a88a1b0e240a09195071205043c4850d0eee3f5a286c38902824ca43a5866b0f1212cc1b58487099e14342b9871d0c5e16e42da8da9066a1bc44cf450d8cd618cc387850d254e1c423c4c38902821e2c7eb878919251e2e1c481410e9619ac4bb8f3f0d1218ca3c4c74b0d111dde649871db3520d0434443cb83ea0f2a359c5731bb51a5ec798bf285c76184171985f22d23992337cb2d227a2bca31bc52f2189184632987e724111756715904a8adf0124c0e454b9c665f0483344edb0c218445b8444b8896514c52a444ba8a62b9a1a5c34b2d2257ba1e3c35b05ae1234a9d42d38712465c0a042858ca61c0430986650f0e) (ReplayFast.packedGroup 6 0x36c608865100ae30240a48c1503661de4ad88c0f12ca05e4055862922aa302a0d9c0db019e015c60494eb12121fa43bc84250c365a8a0a4c0cf01b6009c608865100ae302433586130896628c0a48c0a819f06ccccd80ce837f137421f41b380ae036c0138c4d24c2348a07ec66501f905263c284af12b903f6309928281a7186c6ae402781a6331406d802701a62b3c60f8c410cce194cc8140d381a6036c07e8c130cce126c23c865323b103f606980271559034e06786670936034cbb9887f2216095c08788871162009c02b8e67305e486430985c9000e66a4a2340d3819e009c02b82390292034cbfc86671586109407e414993c2034e3338e66819f036c33587d1232a130c4878f2b1841009e0138067afda117ca7a818f2f6203dca4884210dbe13ba013c0cf00ce036c0138c4100ae2b3c5f8964d0291009e0678067004e034c333812d0caa043c02b877d17e233d43db84a12c0d034e033823e819f2f74033c0d300ce033c3338027021e126c12b910b10fe263c0d9805711162a92069c0cf0cce009c08780d2819f036c0d98067004e043c02b80cf037e30446048a8501ae262c2e190fc837f019c0d980cf01b6015c194832f0699033e06d8c1301b606cc0338057019e2a420d9c0270366199c087849b04ae442c43f812d037e222c206c057196906fe24d89b11116107a0d9c06701b606cc60980db08aa06fc2128881117e30820dfc477045220a438d90f91842126430a982e836704b40134067804e043c02b81b30cce126c12b910b10fe019a0d9c0db00ae03345be406791163f8a013c067198a06cc0338027037e199c3af8ace837f019c11f41b397ba019e06d802700ae15f432a847700ce263c0d983c730c620a444088d3326a10346088c09180e170c51981bf0ced103632a898f01b6015ca8384250bd506fe60586652efa001a0d9c57d00ce263c06d80571826033e4c78655105a541c8808497084a309c20f875f2efa06ca033c0cf0b7a199c0138057037e2aac55280672b0106fe06780270b7a15f424d914b15b5033e0138aad03da009c2be85bd0cde126c33384770caa08a49398999097e060c0be887f11024bbc88588290e9619ec12b98632b8a019406787bd04d60004002800f0bce10340df466f80ae2b0a2dec0270cdd15f606d80570afa16f4338869708ea66549308bc48d2f2e8c49c8ba88ce32e1442e8b788b7b036c013805714de498453b457d804e16f42be8bab2ee6221c458954b0c26001ccd498248b7b036c0138057308a16f45378667093627acc6185c70f0629f428887c88cdf036c548461587221cfa270c1c3005908fe06d8c40804f009c06d84e10c2a08fc5c08c0d187e202c60d461589c2009c06d861518823314333980b335221b46a54615827e310450f8bdd06ea33d2270c02701b620d4620823f97ba33147228d4e80cf126c517402780ce138430a802712663342013c06709c2194c30a866f08ee126c333813f2ee620ac43f8881004e266488588290b8e060c0be867b04ae08fc6ac8a3701920014055831f06c60572337c47700ae19bc4928cb28cdf015c4158d228c2b194c30a84730cde24945d4466f8472199cac08be68c2b015c5e28ab9174513860338667027e138430a89cd106a163c654461580ce138423b86552ee62204414823f019220d4533460b8c2634a2270cbab00ce1384bb942398936665a033c06701b608e42be4329981230b44158b7c8473304c4158c4c80cf04fc06d832908e620d45c3822925de1cec6098c2113620b3c24c887f1102266442f8239030605f403345eb981230b45188b7c881312bc204457d81b62e1a22ac0db0653015c61742e98e4a330a06dc0db3236448c49486530652001c33282e908aa53ac48688b10afa170c4f086708afb2ab44f0863a88ab112c69e43298256036e02b9137232e043406d85eb0652560c5ee8cc52eba5452194d137232e164408640dba32e043489b81ed0afa036c194895b17550ca60868329065f19542129506865304345dd89b1053f39b444040db9d56043c2ee810d049e61145568a81124e2adc212849913620b3c800899910fe036c067817d10be0cbc194873b2b765acc3c28acb10de0a7c22a457da32e44dc0038665021a15f451345eb95862b3cac18591935a001a2bec42530ed112e309844a89b71b7c316444b8826136a1c9c2b9205646a40854355803a1d2c1f0857329f90c6646187250edd0a06241828085d3465c08641dd8e022a720d3c7c12bbd041e41895ae80af0e2402b80430cca1774086814b034e6124329867511ba222408391dd1881041e1c48057021a010c3328107034e2e1c32985dd309219d44699111023e07741aa869683bb0e2402b810d023e010c3328107034e2e1c74486530bba612433a88d322223134c2985c31f85069e1c480570086194c30981a703ba0e2402b814b0942041c0218665023e19d4c0c88d311ba06ec888888905d2065ca7a83930afa26c465f42e9975626c45ee41a78712015c02185dd0ca627841c4811f00ae052c02181dd034e10dc1bd810731162a04567943b0ee2455a0eec38900ae010c30981dd0712047c32980570296128408380430bba19aca859819021e06a40dd860b032e2f4c24394091c9e64549d2937683bb0e243298057008607742ee89e083bb0e2408f843b00ae)))) (q (q (ReplayFast.packedGroup 6 0x19467a835f02c60324bae89c280cb199c0e3847d0caa04fc24d842502963dbc1949001021e02ec0d4806513321b5c08d818302fa27b43eb43199206243488587ed04ae61cc4e140fd8062071c01380fd06be130c19580e52fd617cc00a83f3065e300c18c8c4e865f112c61c432b86be112218cc701063103f689b8031071202ac0e380fd1842314c62086290a225a7424c856b0d8226647968179036d03f689b81c708fa19546108c41093203f2194c47d0caa03f216ec9a701e22c6a0dbc43f044d00c601394970061052e333849b065100c616e81c70296009c195813f00620d7c26184a922be0cbc68589fb09be06da197c02706be199c0e3865519f212848a78903121a442c3f682571386043c064815e80630cac197841f07a2285c68883750c2600c21e8c41f0cce5554309804313f6163a0bdc17b11010cbe9308d4a85bb052c89b8c488297009ca4b814b0e1e009c1af86ff0b8e41320a5c1c70caa07b430d832f071200c40a5877b11ba222416e834d804e0e2412e8c4112ae071a197c61b038e04fc89b832f2aaa0d3420f89f706e90d360e386550c360d32197c61b065e171c33c432f91a64444197914f18510cbe46e8889065e477420f434d8cce0d3214fc29f11150ca62129728838f071c013848906be0ca41db80f5048a19fc0acc159031e0d4e07289ca8653009c0e384c308220f442e0832929d61c9448587eb28b22e4a194c3d10ca210440e3836f08260d4c3bc94eb08961c94a2d89031212242c0bc886b10a21fa43f583d709522e741948b97015618a476243538822104c1b783d10ca215fc1c48353004e071c261848906be3ccc23f877908961c94481890912162ef43dd87e90fd6560c194827716f62edc115849f01562e3c511887312ea0b3414543d18822009c0e384c306be17245e880f90ef253ac59e8909179e1fa430d83d1172517262e48411004e071c244835f06de1274209865308fe1de4a75844b28b6240c484817910d6214443487e9297209dc1eb8b990c2a03e4115972106250f5e24e87010532629c16483d70c1e021ca3d461596ee560c5ce45c988220d4c01381c709860d7c5d98bb90ef253ac20980f912122cf43f498592d462eda208c353004e071c261835f083e1724254915f17822e4439287010532288c20845c986a6107c01381c7098612241af84a922be134414e8bc5172203e43808b3d02c660943878bc10532087480e4353804e071c261835287e7175c57241c7838e009c07a8491048a063c4c083b704db039413641f1824e056a0e3cbdd038e498489b8b86838f2f1c0e3866b0b92010c3e88653004e123424d81f106f610dc1f982892fde0eea0f8c49b2376568c5e941c7804e09745be85c90086052c0e38665093207c423c950923ad17ce59e8759079117ae23c94848b93525c0134361886e0d822e1c48715310cf6234833c804b1de4012435580220d521a5c34b29bd16f6226868e8277122c09d457d8c1e329a277c48b29ad071e2ee81c68993049ca7244c389122cd2235c41f19cd0cae1728026824b07b4092414187120502021c389008505d60ba846a81db03b4195414b8712052a072c0e50e2900360f6800c808311a40204017a636005a22ac4911cad103623489c8820711cc081425d84ba04321c3c5c32a1e592a194c61b08a90b4603f91c681b71c242b64027804e036c60982d1155a199c02b8cb50b9a194ca1b867685a3009c02b8cb508fe194c06d8c130cce63446689177135a243466b88b10cea0b443624239881a535a013c057004e036c11c82b38cce053a11cc239185d09f63878950804f015c0138ac328aa2a720d9c2b9043d034e3a48226804f0e1c02b802701a652d439b877f036609f42678727324d09f6a5a87370efe1c9c3bc90688367348c1598c7481a706cc307802701a602ac11283870916535ca5a80570e6e1dfc13e83290c26130c0e8872728aa1de4640841321250ca639b860f3292184c63a8d2909924842069c027070e52d40d980570be61ca439b84df01a6102c13e84ef04f2319419440d38366015c0138387296a17cc39487370c26034c245860f29ae09f438784c9051a13ba26fc61b1a390e1e01381b30c1e0e1c26f857d015612a4762457d8c36515464844ef8c363242206c45f0819137e1c381b30c26130ea2a8c9c870f06cc06d81ed00ae184c30d8bc7185e34a468e86550902199c26f8d2331e614342508633083d06ce02b802703661dfc06d8387296a1cdc261877929d6242448587e90fd6515460086670e4e115431d90e10c52323a261c4830ca6015c06d99490f72242c3f584c30cce254a261cbf7109a30b222ac6ff0b8e1ea45108754870f194c0d980db00ae0e1ca75890d1162367402b80db036608e41c3c653070e2df45fb87010ed60c642e38c2d05a230aa16ec4a105b91036096942c865309e440e41b38366036c19486670c750ca631d866518a506ce0d98027296a015c1949455192d0ca6a5a8d228367015c32980db036608e43338329069b19d4197d16311a50ca606d8057036651545cd423f8e9e41a211cd455180106ce3298c2f0cce2f1c33a88d3222244f20a4c35d25ad009e013805718ed033e33286671885009e01380cf24c21032013c0cf004e036c02b866b182230243288149135a1de4003896509ba302a0a4c0cf004e) (q (ReplayFast.packedGroup 6 0x1c7c0e48aea804f0784006c00d0062050406580571a290036065841f021a015c0068125185224fc55f400d8196107c0868057004e003408d8c40804f032c02b80431f2a009c5a3400d801a032c20f810d00ae01745c08a7b1b4e26e202ec0cb021a441412b400d8196107c0868057022a03447ca805701960434006865331362344885805d019e602c62084911f2a032c20f8057094224b4ad1950b04aa2afc563810f0352065c257843704c2045c9dd40d1970229ec2cc8bda801b00343298b5b160a298c6d08b38819b05bc0d1405d889a017401340cb8196015c33589a10f0a04d406589a10f0a246c02b866b18820a7c24a895c8197032c066805716b9032e01880d101be047c32980cb0296247cad8414ba9d6240c4d680df023e11fc013805716522d7c41a80570cd6052c582951f0fa236e40b4414b845613740b440df804e015c3358389135a001c26e827a8197009c02b866b0ca6032c57789ad02962bdc3bc8425026a1e441e78aec8197037c8cb80df00ae05f401380cb050249843bc964d14ad0a06ba28a6281bf037c89b80df004e0e2402b85912a3e09ee220883d0ffd05a659c831916a5052e0b48aee8197009c57e802724c22ca202bc0cb02fa015c065805d02770d6424493290e963ff46cb840d1349015e0a580570276032c12b827b0ca64ca45a08c091cd6187c46a98af104632bc3c88c59000e06bc4bd427b84ae015c5448e8b1549095e0138057164a297c1598b0083174544000413b8276052e8cb80ca827704ec065861f0856052a09dc0d10276009c0c5413b8276032c4d68007029f5df4b1f413b8276053c0c5c44d0b21053e06880268277032c09d814f03162b8c52b959515f9062e0a786670ca60e2406589ad000e1c74994874b06aa1e1434482572efa09ec2e6867711a644440c58471229909ee2098a6084af095c1598b2b0c3623da12bd86f11ed062e06584a9088602d497184d110ea2c3c1598a58829f032c013813b85ae0d6424491d126521d2c7fe8a0d1b2e471208ac057004e2c945a58b011e62297a065c0cb03da00340a08115296a04ec086841f0ca6053c5be84a10c3e3a2ca858ba3021e0d7cc71414f827e187c61789ff06e904ee08a97eb0276032c0068115296a246c5c3413baeb6032a08ac0cb0276043408a813b0196043400687d92eb62a0209dc13b083e032c0f681410ca6053c4978c2e829f2a241938e8b10c104ee065811529d624344588e6b152104562e68e7529d5032e06597eb0196043406881148197032c59f80cb0282194c5a694eb1206243488588b11612199c33a834d1fad032e08a803100ba001c33280cb220a04ec20f839b145504ee8828653095200c402e80070cca04ec4dc818b0b9a235c3f59105135a3004a2c82850e4a30dc1808c2c82774414018805d000e19944f0813b0876065c8af830129aa1154ae4830314a21dc43b386112e961c944a88a9a827726b456140cb822a032c20f803101a301742c840cb822a04ec065803100ba001c0a78b86819704ec018811500ba001c3328653070e1214114814f0b9a19dc41f88d30e421c8c4149111252e580c89280d1019605e43b889ad04f61994329867711ae1fac468979b0ee6095a13dc9851296647424e898884af21543458877102e174a0a7c6530aed04ee09d8031150104ee018811500ba001c09d89ad151210ec32984893136234ca29837b15160a14541413b8062045402e8007023712844d6811a822f0dec36683db274a1c5c48a4115822a043401380570cd6045c09d862f0efe3f5c3bc8f92822f0454013811715d22c8caca97eb14b9045e08a97eb004e2cbc08a810d004e015c2cf86530e4e63cc167890314d258242e6814f050218f4332873b284e2bdc8a2879115d9045601380df0706045c08a8b230566297208bc383004e2bf439a8a56822b009c1c1892d14d1037e013811501be2cfa08ac0271611037e013865300ae199c250859f01be2bac592850d2279037e01380570b3e2cbc25086670456194c167892d31a21c9cc7986fb06e6240c485890d106621cc135885b0fda095c1b882f1022a045c13d838d0fa6626406f4383a96a047a1a6c667094219d412b82550c1e3ee46494327864e2a22197c40d0ee90cae5d38cc2865362043e34319859e509a12ec07303c5091e93a940f048d071e2b984c915f506fe2098f5a8307070c943417d906a047a0b4d26115c5047e018800d089a05a4333817d0b7a047c4ca8b4e82fb00c408f800d135a2d320b4c031226e003408f8b01089a26b4585414b8e7a23da07ec38308c101963e085152c1900c6013803100ca0d6c4d74065806202ac0e3802700ca107c07e84a102d20d7c77d810f029505a6032841f01fa12840e3865503da05a42cb804282d303f4032841f1a2a128433381c7006211dcc8884bf10fe442c33d82570352043c36b860a8297199c12b8833105258a40b1411b8caa165a07ec065083e009c12e803101ca03f41af84c3095217cc8af801517ee309c1f98285186103f6032841f004e09740e3865501fa30a4021989b11ba22241a640fd883e009c12e80fd008630ba07ec49902d2071a032c0310156071c32a802701fa199c03284a102960d7c08d414b81fa0e2433587d10efe49846448779085226b484c81bf1aa5046e18c914e80cb009c0e380ab0caa) (ReplayFast.packedGroup 6 0xf460068c82879f003464643ad801a2f821d5c00d17d50e760068bca873700345cf4387801a326a1c1c00d15410dde0068c9486eb00345364373801a34021b8c00d177d0d860068cf686ab003456c434d801a348219dc00d19f50cc60068cce865f35dc27f418983160622193c447162663ec75f43259c0e07bc7684319817a0544bc043018cbe44b405c40898cfa022202bc79100ad0bc6832805513a10bbe3c696ae85d719144ea83c884c74dbc4948631125215cc32f91d50fee097c1318783010244ac12442e98fca540422d88b3026d0b8635e9356859b11dc886428380ee147a116c5af27a1051e08786e1006a36642979097243e3704960889b027e051c24e91b11ce202f41168f570d6a47fc14182cf05d60dbc3a793f28567197ca9c429f83f2052a142c5bf239d09fe006827e84cb19a42c74257801a2fba0fcd13703f2095c4ad8b8703f253cc12bcbc70c7230ba0fcc25703f244dc1328bec850363bcc83800084f702ac387427581f254f212bc2570fa2003402d804e84af07e412b914f1206243c43588891b1e09948919425257206a4a448cea84cb10948a7890f1112483c6c78c1304b3525c610425783f244dc5c3825904ae2f8a12cc49b0c56275c340425789361de421286170dfe1ec447e8889292a2e6a0fccd29178e44dc617866903da05ec2178c7483cf197434d417b8936196c23b920f1ede05ec43f4125804e001ca8d81252a3107863de82e10da102e605c81a2839307243399085211a1e7c87541c98ee2232484290dd0f4a423a0c4cf9303123e720e0c00d2e925e620d1c00d2e921dfc63841898f3600020bec5930afa05f4192853b216105f62a3986a828300343bf8b6e80bb0034177401b823619fc01380070922006c16b84a500ba38546bc80e9143609d401380070c4e05f200dc11b1196006a09dc77918e9006e00681890276046c33f8027000e12a43c881690efe5d240a08a45092208bc50a88ad003625820a0c027000e1e4408d84a9053a19fc8828491045e1a4c205814112c2008c1f94141801a073c0a080a3044225d40bc8c9b190631e432b94748313009c003817d8c5205a6006877f2e9205a20bac1cf043201dc7ae82488277003408d8027000e12a43bf974902ea05a4314818902764a020b4c00d02d105d60068027000e12a43e6891708720744202926d031205a638798e91f39050628c80a3149904ee24886410bae33b470a411bab5602e632f8027289a001a027c00d2c4900be00687011905009e006802729f205a2013c04f1196013c0138e29005d009e05c802f004e046c09d9197185e126c44e8d22827749fc55f8d131382344208dcf9f009d009e01388cb009d009e027877f005e009c4a24117a8aa322205cc04f005e009e2ee822f09220eac4c089a5003a009a027c00d1a560034027877f2e92122c08b97e901a2033cbf280df04f23f3c26780b8822f00bc02785dd0275037e0068c9e81a3003466c404faa9200be06880df005e53e4671402f81be232c06f80d1022e448c32f94f903da4ae475584b52d7e27640e0836707f224a47cf802f032a1cdcca4896b2536401c823929300a2013c3708e2f207e3f3415b811a822f037c0688117028211e4a7c8075185d050606f80d129f2345208bc0df29f2034456140df801a034406f846b01162aea06fc0d102824ae475584b501be045c8af88a706c9045e4ec811681bf050425a8eab2572177406f848f114e0dda06fc00d01be050600680d1028234ac62a8adf1a8a3a240898d652bba171439288370fd6516464f408b801a022a0a0c00d01a208bc0a0848b1a56065c1808895334a535466c82cd0ee25f0a0a0c00d01a205040b4c08b019d052e0068d548283003468c800d08f22b1403a8c32823f00346954117801a32e45629749059e53a4b8b971f1a4d0346068811f022d04d6393872519a1049622d95ec823f1adc891838903da3aac25a96bf13b20d9c4948f9f07f625ac017819525364a4c02780510efe1de47189009209225d482086e1023714a419d4117801a341400680d10712037e1179123257212d40e080cf2cd21f6424580df13b207e4b09873708de5f443c38fa481bf00346a094e913b23302068c11701a2037c7cf84250ef230846248d8f0c2e280208bc11701be126c334847f240e5a3432b8cfd2f6e4414654411781be03447cf8779084a2b5430b86ff0f621fa455b88831b1d037e06888cb01bd045639382e881bf037c068838917e21dfc132847f220a353cad086ff1f3e352a06fc0d111962b3a068c00d1a0a00340678c55001a5f9408987d10952037c24583890bba08bc08a80d10cc245f498f93a102ea063c23781e70bb5034600680d11206442caee8d44822b0d9448b40df894219a4115910501a2240c484890f2216217c43495dd04b206a406f810d801a351206fc00d09161de423f85dd045e10e451c887b059a11bc1c080df02f20e742148c9e81bf633c111821f01d2136a068c00d2c1645da067c00d15bd032e24c95512b5d01d6334968c80c30034198405d86b2245a02bc1df0c11010e3a584b32d2500c62468437075a0d841bd84eb2e12162a013c3e1004d003600680571b85009e994874b065d0036065810d004e00c40a08c2f0196107c0068027006205040308667023e00c409f84991276194ca4080750b1e))) (q (ReplayFast.packedGroup 6 0x13c261877f0cca01b41698efb081a0f5c1fd83d1021e51ca027c7d1009d07160428081038a1afc361866512ea037a0e2c70f010a0644384921525ba144c92693d7053e131c0304085810226440c89559086e10ec3e881cf010a07142a5970105365bfa0e2c43b01021f44055870f0cd6419a042c437292e51ba040c05b06b610dca37819106be016caac843701020854ccf81cf043a1f440e2828b05461554106815b25f60214c0383c8841b0d7c02d87d101020874aac8215333e07141458191086e073c151855b0436019c072812702a609a490b9676838b019c1af805b086e020410d8191042a08743e8830506060a1c144839f02b60d4c1199807061e190432385d90c5a141436c8567122a143c3e2408186be016c3e884372ab20d6c0c8806701ca0714108820d29860b7415c81cf0102049c0a996771eda0c3e3e8970104d20a6e14492150f8909a624683c106224c1c3848583063611943e5408186be1f4402d848d01ca056c181828b05460a6c36086bf0aca0f040409676839f10341cd83d707a21aec1e741c580b603940e2812702aa073a0e2c35f0fa20714055828a838b016c21b82dd06be1f440c880e5038a0c3c14d86c104d2159214dc709242a0a6a188c48d07f90c3e0e2856b04d314540e7c7ad04410716387866b21aa437c7838e610a8a19bc2c941918322073c10881c5079209a40b1430d891a17a41439417242d09a60728191143607140e783c9042a0844033805b06be485c3e8828b0a2213ec6f0807b21ea1cc438497f52bb10646072819104d2016c1ad835f086e39fc3e8829504421f8c3d642958c520a2e387866b1f4109fe3e88fa084d3064403380e502c6058407880f5024e00b46cb8fff07e6175c134827f29ce031422e833d1d9e01b213fc5d70436198c447426983220584096816305fe0c4418780f101ca049c01683f30bae3ffc03384590e1e0a2c332824b01bd064607280ab0dde3ffc02d870f0cd63d02036c66b0cca418a00bc0e50dde1c3c0528a1b002e0864a73806d0cd61dfc332845d08c642342688654802f03940528a1b0dde175c30380172616130c26e401780ce03940528a1b0dde175c3038223076e198c04f8d970c9a005c2d683510cee1c3c033819104d2139c1bb98bd1e7909a60529769268e60120c8c0e50dde175c0528a1b013e365c1db806702be0644bb1801729ce0314bc940178bae005a0c8c0e50dde175c0528a1b013e365c1db8067068e539c00bc0170432198c2ff860680cf039413f830d013e029437782950d221a7c1c280671436539c368801680cf039418686ef052a17641348191013e0e1409480671e920a7a14ac27f04d20a5418680a504fe03e4346831d260a46aa1a3c45d10310c7618680a503221a34149809f04d203e4033857301ca190418e829f09120c4c234846509a204a61088128863b146c30686eb0b690c36134947e852b293c070c0f901c2169213fc2690891064613480f90322058a136d855300d064607280f904d2057c093848d1b2e15cc05580a50dde19e4b3b8191291a168c9a0864126ea601c10991c12d760c343e1902e8323039407c826902be049c05586ef1ffe147c34c8191014a59dc24685731f12168c3209807238254aa0c8c0e503320644377835302b909a607c80e500b609a40cc81910dde09b2134c35f02960d6c1348067052a102c13f871f08f619ea14ac31d0f06016c24680f901ca049c0aa8295060a0ee41a39676852b0c74113805b052a0d6c344946f091a0d7c07c85a51bbe341c2ad87d11122037a344c48d01f20dec21b83b9060a0a1c9a592b702aa60a41a9467b801a177e23c948288f7196c12b427f86b6016c21b835f08160c7407c82692696052c320864f256e003408794870ee2619c1a99807035209fa18ec05b06be0d6c07c826901ca19ec18e830505120a1c9a585a5029619049b28dcb260a043c09383530a9e1eb4c0382270352070c205827f801a11e425d827f10fd0c7633d805b091a0d7c07c857301ca177c0ad847b024e16942d1981b0f5a0be432084212cee601c1dc83c1063a595a2efc0ab013e02940aa86ef0bbe59dc04e980723820ee223dc0f906be19ec23d805b091a03940ad81270f5a1f443e587c508c61a9c1e0467b80b603e407285b302b602ac04f86ef1ffe4dfa33cc0f90b4a2cf4070d3d301c119de04f82ae8ceb157cca346739e4637c4c3682b717ae1b0c785400d801a58c2338c00d2f7919be0068a1880b7003402d406f801a01ba335c00d31d1199e006961a8ccb0034ba44661801a584a32ac00d2ee9194e00696c48ca30034afb463d801a578231dc00d116d18ce0068b0c8c3f0034599461b801a2b3230ac00d1575184e0068b428b9f00342e74611801a35a2305c00d1a1d18260068d3a8ba7003469a45cd801a357a2e4c00d1ac9171e0068c548b8300345b945bd801a34122d7c00d19b5167e0068d608b3300346b34597801a355a2c9c00d189516460068b8a8b1f0034628458b801a30ea2bec00d186515de0068c448a3300345b0450d801a3532275c00d1971137e0068ac489b700345a844c9801a34b224ec00d1a311256006894c88ab00345ba444d801a2d62225c00d15f111060068b68883f00345574413801a305a208c00d164110360068ca087f7003463c43f9801a31821ebc00d1809) (q (ReplayFast.packedGroup 6 0x2fec5c08c3f0e06007a019d4650012000c1ad835f226e4944340864f006630f460e887d188d00ce0d38cf117b235240ca84a10e4a240c5259673221600ca0d3c49b08f212fc43f8881221620a45f180958936618c11e8033819205e43ea815a8013002401980170c561c3c001835b0e06017a00fc5bf0e4a0a7a004c35f191200cc37f801706be519431381f9091a0e243158033003e19f4387800303da0b9409f837d070a4f4c503857f01f2056c00481a726820254a9a8d74834f16cc03e81a70a3d00267898e951ca600d40044385802e18ac019870f00060e0e6fe8f830a763d9a1bec0170c5600cc387800306b6017a0d3d7f50de2598cc854095891a54f46b6934105f2069a02fcdfd1f0614bc29d8f771ece4e949e983948067005c315870f00060d6c09f837d19221c046fe860f03da59e421788831eaa1fa410d82150f621ebc7648eeb0066017c46680951eee1fcc9d29189072a4a8c9e98f6686fb0d7c00b862b1a95007e1ad837d274a005ccab862b0e1e000c1c1801f0e1e3e846f38c9086fb005c1a8995706b618ac387800303da04fc2db884906fa0e0e00b862b0e1e189ca32800306be4f4c503839503f232221bfca4306fe14ec2918e4a86ff3904297909e86fb138c7d08f7f1ee2381c0318037012a637c3f843758ca20d84250857686a3190c342434783f22fc2136c6430d0103b6a71944c8007005c0aa81570156027c1ad835f0e1e0d1ca268681043a0dd41be837f1b66000c076877f17e232247ce82c31eb503b61af80ab02ae055400b83470d02087410c837506b6027c387837d06fe0c24109835101da09b21bfc5a50042353a1bed3d323de1a3464482af12a10dd61af8017068e1a041098219043a51341db81f9091a039413643519b66375c1df426d814a027c377967704d90d1e0558155002e0d1c052809f0cfa4adc93c80e50f7a4dfc50d94e2868f02ac04f86870d0a189c29f434388ee58d219ed4f9012601ba199c7cf23c10c76247940b05663aac38992b8862319a42c0430fa0d6415483341959a92230c5ec41238df2197c409819502450c362ae816281a7054406942d38ef20b467ad97611ea90b1e3bc8cb4807f16f416880df06b20344045811f058e00fc8b542d18b7a0d7406742c786ba0b1a01fc35d007e0b1e26781c58402033a01fc359007e1c9c068403f85a608041ac82d124ea5304266940f1dba071401f97e9281a0b1c1cd80d51cf50b1e6ff8f57058e3e6201fd4c11b5a3b74a07940d07f2187c1c5821f2c220ccc01f42d386b20d741698727083d0b4e168835d09be0e0c1ac941d1dba503ca0694c10716584419982d3212a3b6c1cb90f085a736b426681c5007e087c1ba42d186ba0a8e04580ce825f08c419a9703025d0a7e8899552853764048e39276852b5d9c168990084d31974504953c841b1a3489441db8cba52a20eac7271751073e3928727182104c66c28d6b03de361a07dcd9b1ad6364c1e58d8681d703ac35b97eb019d03ae25380eb13e6560c245813f2baa03ac35b80fb0402129c8e98a412b061f64037951f03b619943bf95cf099e1aac7ad40fb8d6e08043ec86b70cc21cdc07595830fb201bc25389f302ca1adc09881d501f607142d586650335071614a84cf1e8503ee0238045319d03aebf58007004e03acbdf94c701f609a424587d9141e071412240fb81d65fac0038027094e0834bf58007004e4414037919701d61adc0e788cf2f7e531c07d861b0c2a594c1c140fb838a1adc07d98ce839f122c25380eb039e5fac35b80fb019d09a607597eb000e009c253820da662474a0e7c9f3039d03ae25391d32fd6001c01381d303b2469cbf58007004e074c0ec80eb00de1adc10698cf139e4a4c13442959eae37fc0fd8eca84d318bc0f4843502b108360ec97eb000e009c0e980eb00de1adc09885ab02b1073e4008244838b129c0b2801923a503ee08080e9094e03ec1e6813f000e009c037808b02b318bc08c8665135502162e080818862052a033c10d01be16f414c876280c31824a5c834c809f0eaca93891c802f020400b808500c20a7c0e2848d010a01844c88159002e0204027806701ca05840b1812d024e03c41e487ad2cee087c1dc81c3236651bc10681cf1d4e385c712852322b614ec713420d8a1a0cec1bb96270c110716246808500c20564027806701ca3bec3ac85f3167a1eb46cb801506fa034c331821f077a05cc92493c5041a159a042c08101ca019c027815900b602143e882dd091a0d6c00b81c50f5a087c113820d04d24f74b5d984284d355642b38169274a00b444881c3039d08363d6848d0ab65d2c0b487092cee5fd41de41c58102019c027815900b602143e882dd2ab212341ad81270a2a23642f080c906060bdc0c8834328de0fd43f04085810202120c8c3cf07ae0e1c1cd849b12e505a6078921682b302040a0c0ab010b1f441454017809e0394042837f028202943778fff0bae016c00b851b0f1a18320a0c04f010a089404087d105290216027806701ca286c078808500b60664b2a82871bae563a042c0e5009e286c05280f103a20204033830d0fa219540a04081809e0d7c7a4406d86c20a642e9406193020edc07a849102b20912027c081010a525c0369343009e130c030946d098d01b6042806d015605a2036c40b032202044c88085038a) (ReplayFast.packedGroup 6 0x82072c9511b6646cc01040db86be000c222835b28de6404004804f06b651bc1af8003088a036c0208303060a008206dd23327ba3822027c00900060d6c1af80f928de013c8d6953d01b61114919805f060a3822027c04f06b651bc001835f0c261044470844c809f013c06f80dba26e000c1af857301f200241ad9957235a54f432e82f90612017c06d84f90a9e10846b685b50f825e2a06dc15b024e54f48d686c7088a1974a37857313a2005494580fb0c9a019c2da88e50c61019e9e8980880bf15cc0aa855d009647f4059404f86b651bc07c800900060d7c027805f08360d6ca379105226e000c1af806702fe0dc2033c3750296106c23b84b910fe217c43585c70b7a06b414c914900ce1d3c794405f86b651bc07c800900060d7c086804fa35a54f4222830532023be44a840419a7a013c64b835b1cfe0d7c001806f0082017c0bf837280bf002489b804f192e0d6c73f835f00061894222870f189a01bc02081ad1dc64a547c8404f86be000c0378041226e079402780db28ca017c69f8bd1059a30da06dc58f32e6166202fc003226e0d7c037808103ca017a040c2a9035a313a02fc06f00821d32027c00300de44dc1ad835f190e33cc6978c3f035a0a64a378ede80830104216841b1a5d0106643841718fd002600482b5009e1a041af804100064944037800902aa49e4a32835b0e7649446a78bdd090a230c481910b02d23104142944b1a96075c6a9404180120554027913f00ee1a04327826d24a251940ab800306b6017c04084791da612fc43f8881221644445f3806f2f3e348c626848d310e5eac3db8d630e3e1dc428580410ade02ca040d25100de020406d84c11102444446140db885a11dc06d8881097e477424d8bf481b720a4b6b893703fe3e02040c07b085a1e3c5c7407b898201962f8888080bf0ad4004404f80120ad41ad80df0b7a0d7c0a5800306be00240ab815500b60204032848d06b601ec027878300ee4e94308851100be28140598951009616948f682f90481013e1ad800d085a013c8a487250b91020624680e527ae09142d58077256d01eeac9887f221626ec2e3406582aa000c1ad835f05ca04fc03784950a32184c882844b00ca66a422a82b504ca18ca032c41100de05540ab84410e0609fc02fc5730b72238c9ba85a48013000c1ad835f00120194037925101f24414220844b0a32184c208865b0e061264c00871f25664d2c1c2805e80cb0024001835b06be019403d817901b602049288681140e4fa40c891370e1e05f40ca8f91075e0e520cacb9717fa321424d803283234e94936924c81030024387835f06b601ec0bc80db226e0654032800901020ebc0c8839505564d0c93683e70f9906561e7839b001a00ca0c8c07b01b6000c9f440818e1e02043e8866b2121036e07a807b01ca01940f885aa80f701640f4807b00c90256387817c80f71234001835f00f60c0c17a8287073e056c1a98233275a11ba03dc00900f61a1c145407b891a0024001835f0e1e111499a87d1072a0dec1f492510d020f0450386451bae05f41838021191d0196001835f00b65194032400980060d7c004805b28ca494403780658342111c0f4405983ee01640f781fd1dd101666fd81f31bd50026001835f001202143e8848d06b644dc02c80c901f203d417b8303032238646dd8f5f269a51ba02cc0850fa2056c7af844529fe007e2d9807a8013000c34092510d0e01bc285913701b61454004815b0b66007c0f2925b095e57cc0f4401f8d021a1c1af800924a2036c289809506b64e9428a800300de1914320848d003e07a4222837b1c1e10241e082db018a0cfc02c401f8d021a1c1af800924a2036c28980950a2a1234072800300ca007c18d805511b615b2004c0f100110196928868101b6144c04a835b274a0d7c89b850b000601bc327946505ee01940ad40db80f64932032c46502f2144c2d987cd00ca102c06d81691aa65dbc620416999ea128462040db81b6126424d8c2081b711e425d9483110220a4b01872517cd0196c1a91af2c45007e322848d0052583422287c1249a144c06d40098c8a123407282f702a6248c03292b68007002400b8681002e197416e81a7032a123400f8009000603941be83850aca09c40b48515012a470cb3b87ad07810e1636092e1242a49321bec56d0ad64f7428a87ad044e088421b82b92cee0bae92483c0834f002400b801f28ca000c1ad835f24a2142c0fc877f068e069c2b6856b27ba4e940dbc24b1911069e1af80030012007c00b850b034e12bca328681068e07e492886f714521c2436085650a2a0bac0ad85b30f9a1e145ee8c891a2a353ca1088c2834f0024001835f034e10fc11241a780120d7c00b868101ca0b7400182b9335a00b40b581b6832b005c285801e81b7025418d8dd730f102569ee828901b5007e00f8016806711e4b33401f80120d7ca328033012a2f74928801f1a9d02560ca80090d02193c01994650006126c0d38477097e21fc440910b105202520d3c49b0c9e49440d3870f02fa026c5038bc4834f11e42df8725299e520c485840b0fd6089c3ae90650dee05f20cac00924a200cca32913706be06540d38b77170a1c0c23c85bf0e4a567a0d3c35f001244dca32803324a21a040ca864f00060d6c00f8ed30e1e05f404d8a071859007e37f801e832b))))) (q (q (q (ReplayFast.packedGroup 6 0x127423b839c828f11cc23e83ac825315f4075839c81e31d3c79e40e5813e04a206dc0db01e203940a38e4882930d7425284d508be0634252835d025a5ba40a4408181020aa469f418d89ca0632069c62b167a02ac0698160831b0d7411c80b704724ca4a1784a506ba46443c8899d07de5e5c13282851dba38e438792dd0d7a15840c6811920b908e6994835d0f7a08e41f7899684734ca41ae87bd04710a5614a842b0852104214ac3fb0866136a149c77f03110a162a5940d2dfd09fe0d0877f0ce23b320c6c4db031a187a138c7270e4a3172132c3f908220e6cb8983fa84c3036419580d517b5091656a824197c65d346ac41ff8ef20d3204dc09b01d607deb3481f28137547c0fb809b03e607c4c8d9197040216f42e0810d0ce24fe42678e7f081e037a0fec665224907de0f8811e813707c408f991b2a3e465c0fb844b0a32196c31e809a83ef5d6c12b40d981ae03645d541f3a26e033a0f8d1370545079e6a780d717b9069e24c82cf071e22fa061c48d062e030c1894195800645820c8d1a5153e1f320bfc701323e59e207ec72f01f9051e078852d1cb103f627b926e81e3036c07285430a56392a072c5470a8a18da06dcc6b3042152429990be810b1904340405f88622f22020c48d07b900de4a39304801312bc20a40038006021401b800900de03e432e8dd48013017c1af8003088e0214020913700120d6c07880fd02ae05543fa80e5256e16ec06d86850f7a4d2420240fd81e2017c042946506be000c09881a1102a00dc346844706b62c5cb238f9081e3017c042946506be000c09881a1102a00dc346844700120d6c38785610d862c5cb239900806f017c1af8003088e0214a328041226e00241ad80370e1e156c2b087092596189490d86e500de10140989289052900de02f835f00060214a328041226e00241ad813f01e203f40a38567006d051e1af800300be021407e921b00de0d6c00491370082519407893a5102a111c0d08131162e38242fd9289052504c60d0832681fb0d7c1ad8003001244dc020808528ca017c0788447026209d407e872d274a5e342304131888e01bc27e88150c4a06842829289162d03f69a08783153e3f542238e0916263c947a78f511e1a051c6f940f1888e055c0aa87f501ca1e0c06d804b0aba1402072c55726b201dc20280b30bf64a2206dd1ad00de2054223813f1e9a3c947a7883b1ce2036c7a84037834201943a18ec11d9237a4761803731ba1b5490f889b058a462475d8d81140a0392032c37f14862794350405f810a010489b800900060d6c172813f032a069c02f827500ca03f4078846d05ee00840bf8e7b1f0a3c647b481310a421c3c62b417f8042325c33e837b071204fc0c8870f00a614840ad92eb1b6e1d3c2e788b92362079c3de817e83cf3dac2ba8f1a8323008464b837b027e1c047c18f171cf23d9c3a78f9b02620e0c29187bd0e8a14840aa87f51eee624c20441319152173a078c041010a065402f80fd000609d40378009091a519418d815701e2054c0c883b30262383a0cfceed03e237fa098c5e1295a04c20c8c37b091a0f042578843033d03f617a82890762245401483db0c9203f2032c08500be09d49ee808500be09d4020837b091a000c03280f105ee0bac9cc8e0e80cb069c0f387bd03ce00245c4800903ce056c09380650bf2153caad4065810a056c0938041032a079c1f7800924660e5489b92f500be123418d800304ea01bc0c8946506be16d432381f3018a0bc464b862500c907cec0795d883cf017c246831b08da119400481a70006021433e804106f644dc1ad81e683e307bc76541e78f9a05fc0ad87f5269210220bfc127109216c4204864d255605cc0f1405f801202140d3867d00820f1400182e506160be4182817f0ae6079c6ea872d00be48cc01483db08c2056c6b58d911b56000494286d30d5e447c6c9417f85f20c2c004804106f612346eb817f03e211bc8fc8d9f1b4a35ec2c38c9683e312bc02041a78082123404286850c8a069c17c8e0e834f000c04299570d0a19140ca80410012069c257927d23c213141f786311f4e3e2c3a98fa1192e158470c41a7810a655c34280091f4e3e2c2c285891ee23a04503854f02a64ada032c065191106560c88041010a519489b800306b6069c0f98f5e8323000c1af840b032206540f8806e83e70dec24684af0fc224543c883db0f7a1b3461293e924b609820f8c4311911069e0ca804106f612341828dd707750656042804106b603e4a9e865d1baa1cb41ed87e08323102c04280090006064407c857303ce54f402f9233060a49da0c8c003086601ba0bfd3dd07821b1c6ee40858082000c1ad835f0fa202147af80df02fe0f9c9a1895c82ff0d7c3e8817f00b6002409f828b1c323cd46f3852106060c141448fa11f163a047d393b10b1218ec7bf417f80120d6c1af813f02ae05543fa87d105163e2c79a8e810a42155c2ae8f7f1ee2036e2c3863a80830104001835f009f194c22296c08083013c020800300de44dc004835f28ca036c222817f0c4a32242188f510b7e32420bfcc811912105c032c17f08ee3004032953082ff2e74cb98b7681f7055495b897f26c9039618183050bc5036e00480db00a60d7c001844506b651bc4a880db00120d7c001804f00820d6ca37844502ae014c072855d1b66) (q (ReplayFast.packedGroup 6 0x36615580d883d3089c0f4806e84fb088413e42b5802a0074059428b879225a213fc00328fd05f60be856d0071025604a803884df16fc01c414f829e3d0212dcf4304b63d02078cf4301e23d12135d04f04de3d0a12dc7531e79093604f923c848b1b1c8f742418cca09fa114d7431cdd07fe0ff882f121e4494045866483ff022c11b81ed03fa580a0c0c181196906e633a850501ee058a02fc49b104900ee01d8433085e10745a9403b80be2c52002c16700760012048c0910071036e2b580db0071066e2b3806580ca00e20b6c2e300710186247824c8073018401c4031acba00c20a7cf3d0ea23d1209cc6dd00dd01862e687cf0b9a65f40a7813900c21a1c31883330bfa34e477a81ad1891053e2e697bf0d621f3c030898c82732d94030c13929e201843bf94471f5d04e6145806180c21f3c09c8be3090a560c0a78d3902da44dc2cf8727227a033c481890b01aa21ac42d94af05e600fc22984572e3a4ae41a681a90e1501860a78d3902722f8c24287cf0b2605b424f8727227a5654b39890312120d544348061087652c419d876906ed018669c813917c608a41a681ff00c20dbc173416d80360cc20a7c7cf02722f8c00d8331090208a489e95950e4e448c481890b06aa292c2c9885b031a05e419d84a1059e27e44398277071a0a141a641398072232c2e6407f8ae61d2c99493410b7204e4aae40398072352a03ac7790e6e066a01cc075226e00e403f97fb121e22248ee86b9183901fe03f8075226e00e476981b880ff053c23c807f093212fc4408be31262173203fc14f17c601d489b80390b9a01fc60e414f8b9a648c03ac0750932053c5f18479097e220441491110b9a4a5caa980c90e3e54f4122414f896e17341808b650b9a053c13180750862130443f910b220a3124c438ccb000e2b5408989b504b61cecb598d38829f01d424c81b880eb00e467c4049897e21fc114826b0cb6256c4408829221665d41889694807305b424d8039056a01245f1865b105901262e68039048205b424d8475096e0c0403a8007009234e4b1b95a280eb09040a78074856b090456a40758b9a00e40b684b7056a196c5f18301069e01d403781ad2efa34e215ac16d0936520401c40498b9a01240b64241848220d46ac424182da126c269803882db465c6244039999600e48cb824117c6312424d814306da12dc2e6813f060211e425f887f1102442c435886702da01bc99498870f0a001c218977d2db234e20b6c143092208bc25982d72c0a04040b682cd2bbe29ac15a8a4f05de001a166c17906da44bca2397b91a3909068cb824117fa09048cb85cd00725d3462389872cf109061208038856b126ca2595a31a720ad40188b1884835e242e68237110224c412040398072332c2e6946515a900e65f18477232e0b3444080392eda2a3201cd1970072525c607403997c61734a4b8038859b2f8c1669197292e173401c8c0e859b44442e697fb12622b4a162c2cd21da0b1487942cd859a1e543d090e6859b43bc3cb90de858b1e6c8724263a6de197c11782c50ae60ba413142c58ae664ec13142b5885e34e41a2822f17c60ad490782b51a7222041a2822f17c6002c38f864b0c8a123416b8829252e1ae40648d590b520c6a15acd3905ae241462440d994ee03645e242ab87a655c2150c0d917ce0354668427d80b201ba12ac255085a109c24e4255879e108c1fd41fd8b8219c408f41b9913a3562097c12f066a569499841b58bca3dea05dc7910c4e07440764075800e01240dd8d388073126c23c84bf0c7222044149111252e5fecaa980c932b23322019c639001f196c334849b045611e4b4a889d097e00ccc00973310fe2204390910b04d620a412a9297037206d405d8039001e15343ef87db00ea0b542b887dd10ca1d841c8837882eb519408d4049809205d40fe8921093621fc440910b2222621cbfd8be51ab6519466680930e4e421c68f41fd89362bc419e946516925edc595417588f2001c334997500de29948878075021e5d4c59d40498092001c1a18174832f442c43f978882eb01bc03fc9872f11012624d844f0cb604fc024894316ce2cac33480031b2e0f0c59d8345240e2d22024c63f093611e488897fb08624434cad8d5a80870fb4a6191a500fe215c8e4401b8036012406f8175002e0aac0cb80430e023d04bb09924808707f423582d7008507f630584a9063e0a6414e8f22832f033c01f84cf06b2065c2be96cd0c15065e21481878e020b4a00dc04901be05d400d801708720f940cb96b3000e061c01f80cf04fa1bdc0fe842905a509f6067989d085207f61ce81fd0af9061e067818704fa1c04214903084fb09f40674187aec2061c13ec39d0afa11ac0fed5af106644440fe4197855605d406f84390f7a0b9400081970dee1c3c90a976102221b0c360827d0f3e1e647c98f1d0ac20b04701427d85a23d5c78684f51e99065e00087011eaa1e643bf8f9c8093448c0cb83590556133c06f88cf094e21d44d980a9009209f20cbc4a701be0aac244871909a23aacbef834b0551041e083914e82eb005c15140e986f6128c150401b802e19fc15584890036009c0cb94d5225a10ec00380e90c863ffc50d802d13be087c0ba80710ed90aae1008017019d0aa625484cf0ce50a1624389f084cb01f43d694348473189c1104147828e) (ReplayFast.packedGroup 6 0x1c940de870100b6000c0b394cf12161fac0da41bd8006016c3e7818b04e25d5a0dad6a72399069e7ac8e0103ea3bba0c5c6dd00b5061637685b30a3e05fe815815a82074d9434241018cba09a4a54854f0f0503f694498810d3903867e88c7d1ae2462a065c5c70196310460080dd1522040c1758b09085a02340708c13092211e4ac98881110a220c88888531046533c6269605020205e410182090352183c380834f0c320b2c07e8687000e09dc6d885172b15040e60080cb18822e1c21785c701ba2a44260974d02fd038606e8a911802032c62085c701c22c241758569170d038606580dd05ca0dac5488c0103da02340708b8701aa08a2070c0cb1882300421680dd152202340f682e506d6564c44288530fd61c043fd82cb0b8a0d3413c8c4d185e15cca8687270eae1cec97785b52cf6144c71688db1c5d032e2e387cf18021c0406e8a9101962c2404685c71c0e3e8405a85610d0d032e60080cb18261c0406e8a910b8e51543938483185e5684a7c8c4d170e197414f81ab0699032e2e387cf0b8e3004a1780cb184230e414c84a929e20a74473877f20510186394806081bb038460980dd185e171c0818c21030a1f3c6208727084a069a0c2c5c701c2304c06e9957189a1ca4473877f0e6e43c2081c0e11826037461785c7232a1f3c4738c410e4e1ed44ad84250206253ca7b8b8681bb30040c28c41085e038460985c70e4e062c62694ab129e032406e92a1170d062e0c588351841062e0c28c41180210bc0708c130932228c2568c4d01262e1a0c2c0e11802171c8e6997d0f9e1b74375814905be1cdc0e782ad184230e414c902681c309642e39465170e196c60081851882126421785df0006171c38f8725189a03e40709251061a4aca0c2c02b0b8d05fe4c38c4c806312ac018411f8c5613b434040e78832177a068c69f2b81018613782f90eb9016e02d800301a2037c24191370b8e08ac393800b00c20d74243803f09420b3c25480e70b921cdca6782a51206242ca5b827710e6216c39d85ef06da1f342679735184a4bf414640e780c2000c01f84a9226e171c250805b090e0d7406f80d10e4e002c1158483296a095c89e944105ba52dc13b836d0e7611bc2f792ef184a133c19040618006034439380df0e0244dc2e3805b05aa052c08f842f093655a42ef88850c9e195c3f585c90eae039c07b873b030a01820b3c48509062eaa08fc0d104ae18e42e340e58cd206bc88588bd297a17b4087884481971224a0440b98c4e07e2007c21d017225e4007406b81720874928800f01721f3c10e800f08763f1438783010efe1c3c20382c4801f032c07281b5001e084410e8217081607b417c8ec91f1a3bac0b382f9010e31046009679110a220c7a088530fd20b5416582c9063e01ac08f833f0379047e03581671036207c407884b1d0a1eac1ea82a681cb02e4108821d03ae02ac0da800f04220874003811f0002039495c8293086e062c3c3879b17f205fc61a411f815206d405c8211043a085c1368687010a1ef408f85b907c20b540a741b5801e02e4108821d0e1e02ac2ac80850c0e001c140970125fa10dc89188e71f2606d4778430186023ddc7c683131ecd003e05c800f043a49447e2870f066a02e4007821d24a23f141aac35f068a0d547c0435f9eca0c247b143359f1a3d9c1718f8286030c0419a83551ec10c067ba831b1ec903967c685e71dd5003e0558301000e039405c821d24a20d7c0078a7f0d7229ea007c40b159e126c2278913001d0d7e1b7840b043a02e407280ab0602001c1af92512e9a353a1b7c40b043a02e407280ab0602001c1af86810c9e244ca83800e86bf19a45ee86810d0e190c26c810f0b724adc3de874b0ab20b548f943018172084410e81d792aa1a020a3c1d70d0105060a08147215a0c4c868414786560c448594141a18e428c17190c2823f601c943843e81cb02e418082170cbe092422e929b043a038c04280e48197084495c40b98282448c0a08437023e050421c814b12b60d7c05580cf081608740a08437087202e40a3859106d2001c065954906e10da62888d4686c7256c08f435f81be050421c84dd06d2050421b821d060e1dfc332870f21b5050610e835f019e02ac0a0843b00b60d8c3bf866520b20da619f861086c70d7c06780ab0e1e0d7c0678211043a027c1da81410876016c06f801b1dba480a145c003051505061af8141019d0d7e1af843b0382133c100435f811610fa04bc521012d0d6e29084f08073150401c43558a7a00e21a7c62100710d362e58038869714ec01c43458a7200e21a1c54500710cfe30b8038867714d401c43358a6200e2199c52f00710cc62968038865714ac01c43278a5200e218dc52700710c4e29280388623148c01c430b8a8e00e2184c54300710c1e382803885f31bfc01c42f581d6171a101c42d040503a621a80e881db189c076417f885e05fa070c00301c10bce0759668830b049c0c242f18ab63c9a177c1ed1029048e0c7812283f312dc0fc42eb827e0c02174c13f01710616008818485cf10b4211841718dd0b8e29b803885bb1214284913c85b740b4819875320610b561b1800306d10b466fe8f83028a3a8a166c737211a43a472f9023057609c2140c28131d5023e0478038806f492c01b42ab9d5e38b40a2904c845b1b9c113c22d0a3d))) (q (ReplayFast.packedGroup 6 0x81c13380048113004c0f6818b012653d40a58a13263501960098059085a016c312870f060e024418f860f027e13046fe8885110605540ab8fc510a6208c7518e791ece0b2c1048207007a099c7a9405980b6189417c80650e1e062c00981ed01124244222844700b21a12044c08900b502567b3834b042101ae32f819280cb004c218840b003a07b40c582d500760bbc64584ab06f61e44b6196b2803b02540099975003a062c5ee80030316004c89b8cc5227a28c44818d4f2216512c41a8168803b019400e8013012a2b040c58116803b00740328013012a2b040c58d1480cb0254009818b000665d4662401da26e032c00e805b2542032415981790cbe064c04985dd002607b43fc86810c62062c0018d4f198a120ca67890b10b652bc1d38cf4803b024c89b8003039e016c15981790126004c3fc81148027004c0c5883505a9004e037801300ca007403582e9000603ec0ab817d00a2042c01180bf03a251c205fc2e900d603ec0ab800324ea05f402881330956031c08580bf046a036c0c58493237e60349ce811e8267062c16a411f83f2062c09940fb83160b54096815b01560b3c07d40c782ae0b22035c11f0e1d007603780650026007402d862702f607e410a80c70c56062c001870f00d6066c8b6988319121a341478e0880d7016c315806a803b01bc0098065018e016c315801d0e1e066c4df806b89fa55fc365805b0c4e062c1a381f9022a3e8a00ec05b0c561c3c02d817f0cbe08bc315862722da062c035821b253609240a9845b08be0af4378851f003a533432685ad06ae0b52035c05b02fe197c00182470c56189c44b916d018e087c2028e09031e62d4a66940b048616b409d877f059a09c439b806a82ff016c315862722da031c0c5800303f205fc0d9851f0d1a1e04147813399120d1c12540c7801e027c10980c7026612bc1ff413382ae11a41c094910ddd031e0ab80c7070204cc37740c780b618ac31381550426003c0dd8fc724b90196009805b00de000c1bd843700ca02ac04f80c70c4e084c10c8fc5054e06ec0c1c70f0385031e04f815702aa016c001808504da031c37787ad0305031e21b837b018e1e4c232845f12fa082cb8d406580de004c02d833d00ca06120b6c70f02d9061621b805b044a07340f487ad04da13cc21b822503d206640e8811f030901960378013086e016c315862730a20dec0c5870f05aa01940ddc4ab22da537492e4185a2da000c0bf851f030a1bc409084e1080905fe03e817e8367000c0f5915a82f7083c4c1929a80d701ac85c8751215501ae1a280391ca9004e035806f0366004c02d8627000606ec08a817b0e562eac66b91370006037435d8cbe82f701bc02d80130c4e06cc03581bb022a44dc0fc83890816358c065866902f62f9a0ddc05b0c4e0854315809505ba062c17a8c890316000c1838d3103761cdc3878f0485eb062c6a942dd8816126c8a4849b11562f9a04ad137019501ae0d9805b03160cf421f401385ba06cc03782f5031644dc035801309fe025217ac06f023f062c02d811f05a9004e0098011057208843d6843e85d7147c37887c483d70044093818481f7016c07d8680836701bc16e81b30156062c16a870f1f8a070c2039328836701bc16e805b03d618ac175870f226e06cc0cd42eb83160b5403781eb05d6360c0c582d500de016c16e81eb0c56000c17a812d298a061217ac06f05ba07ac0c582d500b618ac8b6870f226e06cc001867d025a061419e82471c1209c409d87370efe42ec731834b21ad06160ad818531190bae02d862b043e624c99086ed239106ce27f9065036507ae03782dd03d60ba69b7805a83d7089489b81e902d607ac03c80030726056a16ec06f059f062c16a805b09da5132164c22503d205f40b5955e855b0cec6fc41d597561ca40ea41158316000c08a4189842237e20a5c4470e1e38d202cc2ad029619744b1806f0e1e0b2427e90651f8a6144365805907e20622164c2ad058b1c3c12642ad829619f41568f8b068a3622156c14b0cfa19747b88f8b1e4e3f147d0830b1c0d0a669f08fc502c509361aa83348297052c15141c38532070c7b383111eed070e1a283311ec1052e02d910709b900360a5800d049a016c00b84dd03f20ab441a81c2855b0034126801700b61f44330873720d50936151825706c6052a006d549049a095c32d81ff055a0034319920709b500360ff8257049a0ab4006865b09ba0e642be997509910ab632d857709ba0ab20ffd3f704ae033c0ff81f6855b14641b0849d3152165a126c2a300b65a0a0e1c24d0386008c090832283871eb415381c30db61bbc0b142a7886e0dec581845b07fd0a9604782068527104c01f82f50526164214fc1ff073907f60fe866503421dfc76642999ee63d8c18d8f8283ef04e40fb806f053e15cc25a82310cba4c940da8eab228e0a6409b429f813619742b98231127a4ae214ec2f90eb504e609c85c0845b01f4116429381aa0a4a14cc6310cba13e42ed91ad29521a447794293859e25c2146d1ab1baa47bc0b1425987c24c949a085d908a108ae00099a30f3e1e747c64229804e001a108cf8300723d8a101c08b05d106f63c18d42836b4944037418b836a080c39381bd0316016c8e688cb0e761c043ab88eb222244f45f34203800606d40c58cd0836b06d4465805a836b) (q (ReplayFast.packedGroup 6 0x32043c0cd0c9901b6048800c80bb1a14006404f801a1244a35403f869a09bc56d401ba206003200bc8cb001b037c006803f019e000c900400d807e033c00686e90e1e005ca1183a725c5005e00686e9021a00fc067818d055e1c3c0018758801b0034361810d09522f5a006c04f00ba005c0068017009e017401f80cf0006006c88381fc802f013c00b801b091203bc045803f019e000c25481950e1e014c2218559014e0284145806d0bae2874303860523424bf4a1a406d811604e433381e502323ba200bc04f00ba03bc043803f019e005c12b803f019e000c329848507b22204a4b808b007e033c0018375097a572c03683ce80bb00fc0678003092203d4882857a809f0174077811f2806022c01f80cf00061c3c05080952346468402784a917ae1afc04d84430d2607f204dc48707810256077870f0ac2157c2ac93cd00ba047c01f80cf000602543308f42812b013c045803f019e000c2d086070cce04e408c8f0080bb03bc08f940301361c3c2ac8561021a022c01f80cf00066454785805d012a048c46f80dc824706bc30c8f0081bb00fc0678003081a16bcbdd84c8813700fc06780dd0fa203bc08f80030e1e170c2ac80a70ac25d84091866501364162091c03f019e1e440ef860502424bea08fc03f04f6033a077c0ef01bd04363e880dc820f160c46d40ef807e033c00180dd0fa20aa47918f37057637c206ec03f019e031e0018f4a8177000c02580dc811707cc01fd669005e00fc086808b07121dfc33296690402070426781be807f59a412b80ef0036022c1c4813f018e047c0e0803f020e02ec0034107820e022a077c0ef027259a208fd5950825022e04596df093a03bc26d801b09d65654017825681df59a401781ed0116090414f405f9d620514829402f919604fc151811f01de03ac1eb813f038a0fec3bc847f220a0e1c39294cf1206442c091803f00be00ba091d1051e8650447a340ef87f61de4077919d07f1047e09f848b038203bc88281c5003601bc267802f052a02347108df2805f08dc95c84cf007e0c7c00180cf06ca0a8c882801b052a01bc1f5802f023e0f5c0c38128823f044c0d78e9d000e36bc54f96b2805f0a5411b831f1446047c0d6860b005e0b4a08fc3d70b16103c09441178cba071a08ac6c7246d03ee87d9296817702ec3148368817702ec07d40219e12008207dc0fb054603ec06784dd003610e4c8d81d1038200fc1498113069a5acc6d7873b052e0cb442f88e9053903ee26e843900061c6422e94da81df000c9c1803e81c72b6c461890b0fd61c9406791cd0e7607743ab40dd80a2058a063d137019e0bcc89181fe817f0e041ff401d8006058c07781610442204c03e801c813704642e040938db2000c170917501f2486c27c932502ba17641a94091828e5f54300405980b201ce039809101260a8a04ac41109b609e430f409180e603ac0d1407384c60166075805900e605d432f812502464a6c12480ef01c6135c139407380b203ac101812b019d016603981f100b101ce18e805980de025402c8073011a03ac22382ef0efe026a039c13f00e603ac6f880bf1336024205fc43d1be60b9c611405981d6025402c806f04aa02fc21e80c7011a37cc0348eaa818f02fc1fd838701d60f3c1e88497118d02fe03780eb04aa025409f8059017e031c6f9808d079e0e1c95c81d303b2273cad383f8818f01a4a8b933a817f03ac223409b82763d6a02cc059012b44dc03780eb0efe111c17786a880b30164881913700e601bc075836b0e6e37c47a1808d04e10166037809b02b1011e0238058812303ac1b54073812201cc788933b2535024612f91d300e2116caea40898006096a03ac00302c501ae035807521960c448694075868a0c6c860406ba16a428419890aa80cb000c79e40618f4a3dea02fc4a1332100860108cd080b342ac86083271ca9011e02383110666390a023d0a106963932012c37b292e123400184af1b2e058c0af8e0f2ce201c40128289050e00241ed92450fc21b649ea85d92c3100960018317091a365c70782d902c6057c0389497095e00942bd8e8301861b1c3d68047016600644248a5300be5f5402c405f8006017c33e8f4a80bf1a1402dc7bd00b3000c0a74025800619741469250803b159406d86c10371001689b88cb0cbe4f5c00180052fda03dca7a809324a211c40b181790c1e0864043801d1406009460a805f16610096501872700b2017c0128b4e80b30094618401d998e345ca2a8c8a800b44dc002801d0cbe4f5c4b78074803b197c9eb896f1196000c0028d17196e349461897fb0cae126c48585df0fd6102c50180d300c1001603594f900064dbc3ac863080070074002818b1aa644dc06e80590006024c24d8005003a2712001c005003a126c69480032f6e335a02cd13701ba016424d805b00060074002844f19ad016e002801d17d9016600e82f5000b001402d8681031613b416a40138312004c6fa83451bf9004e1858094800b062c16a805b0c4a1c3c02c8307000a3e8433e80130e1e0c1c0c58f8304de353a009c05b0c4a1c3c02c830700260244032815302ae35d43c18d8d25dd019602d812d0f0646b46ea8966800b016c312870f00b20c1c0098091063e183c0f68003027e10b40328089098237f4441815502ae0ad4a00949f10463a8c73c8f171d92) (ReplayFast.packedGroup 6 0x16413540bd806a1c3a031c063012f00d404acfc501ba0252049c0dd0c61018e01a80030e1e09ac0318753207a0c3c6e783110246024c8224063806a1c3c031409380ee36349bf4063800609ac0938dcd00b301dc9bf830f0246363201ac13302ee00ac2b080030efe00d402c875320a501660019062806b04ec0498433006a000c0958f4a806b000c22382da805704cc0498177028a000c03a816100c600ac0d0804d074a047c002815d01ee01641238f0b04e2073c15b81af1dfa3bfc54f874f1e0500ae00181330056111c1298f368057018c03a800302c202f4099809302ee0514bf5817f006a1d4c0cc92891e82156c0ed802b021500d6031800302c201d40bb80f10b662a7c04b819b1faa3c4c2748034812f2a7c001976909d20774015827080c704cc0318003025638ca031c003088e094c71140358d6a00d40018161027e03c42d98f3b00c6025c3f99189236247fc394835b04b6156c79c41999dc207bc75e40a180066252023c133012500e60508039033e011a050c0390142393472a83311cb90286050830b0666432a050d0d30676430201cc0a10e1e37fc01c8f98814336b40cc81c90396022c0ed805103c24e4405041e183b615cc08c93d10311072e7b488970392066428d81cb312641940c18f271db207bc78241cb9e4e028605090d2839306647218e5d033f1b0427e86c10a06022a0ccc1991c86067c72d83091ca9067e0e485fb039641940cf8182839707242fa8dad03a5072644b8dad031106661858f848313022c0e98051260a1a4434689f50bb5060e0378147112d05de0018f4282db15747e2414180ee037a093c003024e413208bd3d30d86066a062c44714a61112060c2c5000603d414c409d82da16ec001816100ee16e40af80c1008a00b404e81170282042c0c1806f028e0864109851f02ee601c062868d08ba0c520c1c5bb0006058403b815f008a07b40594141800605b42dd816100ee4d6498d814082db05b438781c302eb02ec27f416d8246000c0b68d97278905b609181170c9208b404441418246609c124411d84261934955817326e6047412e4117aafe045a093d043063640ea08bc1830b061c3c08b8127007e05b40a38283028105b6093803f0e1e045c0918da5029e654c39886c7016a06220a7c07d044d049e38781170246000c6cb812702c20a0c6c6814e824f049c1134141aafe062208bd57f2a82093208ac147037101b60a380f480c3051c08a8085001e045c03685590c0a4bf47ba80611e9d045e0a382c5022b04540a3810d01de003c7a741159006051c08680ef1eee1e9c0a3810d01de200c86280f5066e1e8c86340ef809601dca3340ed9e7a03bc79c85851e8500de3878511006d008618b8020806f051c0428605006e1b0496e4037828e00dc076974b001e0452076c147010a18140948fff01da078438786df0ac900de0a38199010a181c1058037022b15940b640378d8200da076c1750232041c0ba811503e6051c0be8217041603b499981470e2101b60a3806c822b05d408c8107022a051c0fe800f266608aa08ac1fd001e051c11181750232045408381c90ac6050408b87a50395072630181c883fb051c0ba811903fa55fcbc381fd02ea1b1c08c957f028e02142a892dd0c0907f60a38175023205f435e85832d3a1c1a0f9c055236907c659e80bd02c1045e0f881f30656045a0f9d073062641e20f8d07b20fe0c4483a41cb8396429c84e83312161072e0e590bd0636433a0e5c311068a4312006c1cb0019076e0ed800c804b00940064005800a00320f5c239001902e605c800c83af075c00640e181c20032081c103001907a612c800c8203040400641df98fa00320eec6dd00190766927800c83a74c9400640d381a600320e6c269001903b6076800c806f00dc00641c786a200320e2c27500190216042800c838309b400641bfa89e00320ddc2b3001906e64bc800c836b251c00641b3869200320d6c50b001900ae015800c835706ac00641a389ca00320cac9d10019063e498800c831b65f4006418bb2b600320c3d95700190616a18800c82ff50ac006417ba9f200320bad44d001905a6a64800c82bb5194006415ba4f200320acd29b0019055e9b7800c82ab492c0064153a39a00320a5d1ad0019051e313800c828b189400641338c560032095c7cf001904a6343800c824b1a0400641238cfa003208fc65f0019046632e800c822f0b8c838410d84f6003492880ab00060a64126409b8446003c11040938126000c0a7809b01260222050c34321b1026e006806f0cba000c04d8dd52356058c006804b1b961e0c0939251006e157406f409b801a01bc2ce80a1021a026c03b811701bd043603780930b3a000c08640a180de024c2ce80f500060284086d2d1033503d6928800c81df000c09f8f0b1e7a3ce46f889dd1e4503760068573022e037206fc00d24a202548d6809b02a24dfc97740dd801a19744a3918b0b4e02eca4640cf801a000c07b816329ea19748d592510cda0252066c55d0143155c04dc00d0cba46ac0a88782812b003432e80031f121e0c0a8828c8127024c04d800302c63be4006806f235a024e006806f0cba1a0404a800d000601bc0b0865d024e045c35682330c62156c2aa94a926821af4049409b836a003204ac00d00de014c92840918f060d049a0408baa7a)))) (q (q (ReplayFast.packedGroup 6 0x13476a986c80db1e0c01b80f500d2061c026811909ee045c3188e090d663b547054069823201a4122934a805b0044092400b82321e0c005871f269608cc11a81db00a200b40928071009a35ac6c980671afa0afc2ad84f71f763d02031c783023246ac034819a80af004402681192696076c034855b1c2d014e0a5854f03290136029804d274a020c96d9328809b014c02692e1009a014c37a81db0d7a1c3407a404d80c6015c02980830232013402591ab008a01b405681ab016101b608c80530106012c8d58045003a03d42ab80b2809703bc2a9804b003a02ca031c0532ad6009a026c04d1e160b041618e2c80af014c9d2808324da0ce4977404d809a3c2a029c783153e4d02026d7651c45010e1a782a4805725d401588ed244900aec36870f008600ac0dc4043820e236c13f820c807f068401ec13b31f63b32017c017016e01bc09f812b005e381c0468c96805f01bcb83819d14923b42014c1ed088a00a4046802f007a37c42578bd70d86334439b813f03da49ec784403d99a21cdc09f81ed088e00a4046803d24f61c04748905f01aa0bb40ea861d1e1500f63808e2c805f07b4222844724020b9425783890e1e2f5c36186c11e1602f479c4029811a07b409f802f088a0b541b5844709560dec0149707007a28a45eb814323861b0ca4f804080530b5c6b58028807b0dac16a81ed088e0b5c22280290e0236aa017c1ed027e133c017803f29663f2c05a81290aae157426781c709963e2c6dd8e811f423dc47bf803d0dfa16d49f382b1123100fe04684cf0252014c703402783b635c40a5400f8022003cc76801d004e001c79e806d003a06b401f402780223cfc19f855f015217749ca801d004e004401b80dd03b21b8c384801103b20b8401cc6c3004100de00880f4803b0044086800302c2030459e801d01b605f4afc815703e2021405b812502324f7492480370072015c570834703f206da01cc011016e049408c8037087e034a01bc0110182000c59e810d02c2007406d817d2bf2055c0f8810b24924f746c58264803b00440868003018207c40b08b3d006e026c026801d0f5a01f407a8cfe803b00440608003167a00dc04d804302f2043400e80c9016e07e401c871f0356193c1a387b3121a1fb411d8bdc8073004401b809b021a030400e8003167a01340d28233010a00e40e980a48073010c008810d018200dc00e809b00062cf40268161016e03e43bf834719fe16cc01c4043802203040e0808511de04a201bc01101a602dc02181d1006e10fa021c0110382010c8e193072a6d010e00880d3008610dc0bd80c100062cf408681610e26049408c80a1020e0ae41c9943519fe1b0cab140438022043400180d30086030459e80b7087e5da44c181f919120d1c4ba40398006414c11f906c802304cc38780390266018c0a380150026225c0088da5061635aa01cc13300c6051c7c18039007e36ac00a80110025018e109806280c301840548063012a02e40eb800701323a640ec87bd05010266030806303ae003c11180a3017208ac38887bd0f7e1dfc1d48e0d02b61a541ff4061812a018c07a803f1f0202642838061012a0cfc00340998e1e018c07a832f0385018e04a8133028e018c04c816d00963e24b378782813304cc0e180770266051c04a821d016201140a5803f0131025605c810d0156027c0a380df012a4dfc04e4095815604343878095038502e68ca80b9021a00e47c540b980ba4ae405c8129023204cc0b681028173051c03081bf0a0e256205bc115037204cc0a480b7025602e40c182132f7e040e0c1870f118a070c14186ed020502e60dc8133025607b40c380b881333d449ca840701323e0a0c1c70f002502e6178816d0306005205bc1b9016e003c0ee80b8829306e408a8149045205fc10d84ee829307740c2812b029106160c48359030906260dc8133007e1cdc0848f851cee0a8491741778d225d620a9c779178d034e00180d3018100160028006829f05bcc389231009a052a0a0c0031e6d049e2fb81e281ef2ddc5ff8a3117e503ce085902b237103c65548a7a8093126c02440a18266043405040dda06e06f205dc14702fa02ec180405f80be38c205dc50700c10296084804d000607c40854015802a0372033c70f0f064d0400a8f83055a466a00ac0a506660c2c7bb4011823206241ef948d01760054008806681bb3dcc1568f82817b23fc8bd857481771654abf40a59bfa0cc46fb406b800605840af805980ee2102010c5a5004100e6099870f00d604cc01c8219014a02ec9e99121291a0efc02c40bb8266051c01c80890176160c14181c2817705040e140398266051c001807502c200e40cd807d26fe147c37887c50f9a027423380f9041a078201cc1330176523401c40b7800604ac05b409582660252035c003026601ac14c821d02c2051c387819b00fa16cc04e82ea8173000c099829902c21c3c04bc19b0b66054a035c21d00ea03e408c800302c204cc035913b1b2e1c3c0cd820d029d01ae10e807501e604cc0ed93910071018e099870e80b300d402c80630e1e00e601c8753000609ac716833325a24112031c059000602f413581610b66066c01a93d3000602f4135805900c601d40b082990b3603dc54f80b909d205a46444063800600d431880dd0531016604b80631b5a00d400180bd00d6) (q (ReplayFast.packedGroup 6 0x8f403e8179011e012c03740538062014c02c807705f21c3c75140598936029c67e4053849e028427f8053013a060a029c0a109fe1c3c05d4031806606b4003401583ba0164127803701ea0334029870f002a1e0c018808585f202e200ac09d0b660052029c0f50ae64d0497780850142014a066c74b26524d0497786f10bf264f2063c0ff09f2052a054c00b1911016600581ad000e3224019c6bb006500c60548059029500be01780308087010c0184029805200c202fc05f0061031607d80308007000c08040c3800603f2060c003065102fe1a68030817b0aac01840b985a200c2047c08f006102d600180d88167079c01840b180060732057c5d5006102b61e38030800f000c00340ab80060412054c003015d029eb4c8030814b000caf840a3ad1200c2050c0030279027eae78030813b000c311409b9d3600c204cc0032de50256ba680308127000cab24091ab4e00c2046d5af006102268718030810b000c7434083ab2a00c2040d557006101fe00180b480fb05340184077822600c203ac0d7006101c62e2803080db000c084406b811a00c2034c00306c90196001836680c7016c0ac400f8152003c35182d480c300c4001808f016a37e2010c22f00e6008407a40318062000c00b806101c62a02018c003159e000c030803100de2b6ccc697fa8063000c018912300c6465c6e9406380c6000c01891231595018e001841900c22b6c03186590bd5018e0018031224612dc08d806115b629e424b872500c500c600184b70236018456d80310d7229ba018c00300c22b6c4158aad0cb25fec48788892cf264cc8ee803100ca28949038a9480cb000c0308adb2ff6243c44491dd150e481c5584031800601940188a9280cb000c54b40638006018456d865701cd018607a800300c62b74032801100c229a4cba80ca80c701940a2806300410196001975500e600440308a6915022adc21884990315008600180270ae6004408c81d327a2540403f86230041018e17c870f1b5501860ee8003159d016e001883880471774011405182e6049a025c06103d5011e0a29714808b02dc6a740418eca4f6201dc003016e046a01cc4b1025d00d6001826101e22b6a012d75b0712054c3bf812b1f5d008e0018ef5010206c41d181af2e9a2dfa010c14500cd007634f8691002205cc2b985b700f2049c09b84f903be36fc0a54013823e2442004c0510741000e0638047003a01140378003025600240b18021020e004c01a80230076111458b8b4513d248540d380650e9e3d5a011c00900420114083800302c204b442484af17ae1b0c36080ec802701ac001800902c204b4424802102c604ac023801d008a01bc0098759226e0794944925b03c603cc257817117ae1afc3619313007e111cc164021800600240b0812d02c601ac023801d008a004c3ac91370042079494481e301e612bc119817100da0222010c0030012058409688490256011c00e8021095e008c02d80c48047000c0b0812d10920074022806f1c2e60d40984021803a0082004c12b003a00242578021888a0082004c0390046004c096884902422e540a880090256007402280030082111422380c5004a1ef439b826a8083004c0018759017e008201cc0230026054402280030ac215642af810702ee076401c86d880470024095801d00d21d2c3e087bd245203142028021803a00ec0a04009802601ac0958047003a01140018759226e079492d81e3095e0e0401182330012057c034858d0e961ef4914806d0802111c4499313260e0222004c06b003a004c0018759226e078c11981e5095e496c053812b008e011403781910042048c2b0811d0af216c4004962f01121b2497a87371bae139c02081308043004c0359137003a0794257819102a2000c3ac81e304660e0492d80a70256011c022806f004215642d9962f00c6022439b8291018625440984021802601ac89b801d03ca12bc0c88151025a000c3ac81e304660e04095804503b21ef4200840b088e009439b8d1b1f7a012c2af8020809701ac095804702ce44dc00e81e5095e064408780030352011490180f700963222035c1ad002500d60228013003a068401a827c808f011400980030eb2047c0ae815703261cdc01a40458006033c009801d00d6053c07a8071008e1d6408c828d0d5a05cc022406b800601aa038c0cd002501b617f935c80d7365c0e94047808e004a034c00302c2004c495815a80271c3c0608013018e048c0138069003a070c03585f526024f12009c01300d305d4060801d0125018e30192f280af0c9477a404d816e04e2025d531093658ea022c1991be1009e00886308017002c01392e1023201142a78124808b00dc0058027009a15cc08c8125008a18c49e98dc727a1011603b804a804f002c08c91ab004e01dc02280570aae049202bc0b3003a02c2013c057009a009c1ca40578232076c00586e70d7a1c34092400ba68200dc00581db0222018a005c0370f06061c02680f500d248cc02b8d8b00ea002c0488d731daa3822005c783006e03d4034818700ae4d04919800b009a15cc70b8e0b1faa038417e87c11f79015e07a92330f0600dc034804d0ae6015c00181c501c2382a02bc119269601443c1803701ea01a4026806d260a01c402b98bf1c1101c60c3800b01ea04649a5805100da1e0c0f4803700d2) (ReplayFast.packedGroup 5 0x652405a8e96800b06e4001c0010196000c039800d0e6e465c03281351e85000e006800317560014005809117ce3cf4baa80648017000c0388be700162e6a006c0130862003400a8683008500564118ed6801b003408c80c70d9d0036001800d002610c403d8be68027000c0068bdc800b2f74001c00508621304440882901462214429911108ee000c00a80130cb65d6c94b96030f7201ac38080290596348c06481790e3e09dcac74015800a10c4260818f1101004e00284310982220441480a3192d001604a80a91a9d000e0418cc5090a10c4260888110520224041818f19a100061278003023e08bc01d8015004200140d7997500260494000801b03a6014491585150039000601d8739023e15cc8ea81af0c321774117824f02f200640e980870ba205bc02094cd0806039477880010a2a20843cc82051dc9006692d80190a2a1e0a009c0050bba00ec12780130062013c0314031b2ea06bc00dc17f03761dfc5f88ef08027093c00285dd0036004c00b8030802700ec944805b02d6004a00dc005002e12442ee803b045e093c01881e52512496ca02925900f2383c00d82f7013500c6cba81af1dce01c46a74005823e0012010c0150006047c0108005836a0012010c669000600ec03780212fce043c03b92ef0e962cfa010c0030076005c5ae4015800600ec013802100dd000e00180150062093c00381af32ea00cc5ee81ed025600947c58ef500e2079416f8bc4806704640b48bdc806306b400a8027817e07b4030401580062bd405b8bdd093600dc44e8be680130be405f8f828007005411b80030062002401380f50061002607a8573023235fc00880330306019c387851d27a202146b58da500120202019c11901824d2c122814a806300c409582f91b1100c6022849b014e00c2001c015046e00cc01a806d023215cc02480b10006024c0ed878325de13dc2a992e10e961b6403291eb015e02f43d0805e809363f401ac1ad000e012c019808b090a08dc02480351a9e01c473b404b937a1cdc08c814b1ada153c07a40338066046405b8237049e04ac2f781ad02521d04003804d00061ccc0d78dd501863bd2019c03100ea04d4b3940318106334200ac24f002a00cc01880b7091201bc04a975b034604ac0c681ad000e33f469181af011a3bd441981e507ee0fc4a294031802a00c4022c0951a9d00ce00a8031006601bc04a8044806700cc018808f017e08dc05980c4806702dc037808f00661c3c17c8dfc806702dc03f4031806200cc00340318062065c02982d72efa1d2c259804b021e0d5c98585ba8097126cad682510c6a06a405f84772f1222044428829100e))) (q (ReplayFast.packedGroup 4 0xf8c00c8fd508de0bec0a5800c80331dfc001800702fe002c0f68015805600fa009c0170006000425189f3000e05fc009801506b20064267818700190066005829b003100762198018802b000400b877f000e002c00a801b003a380c0fd8ecc803b000c003817f02a6020c163401b8efe000c003817f1eb6054c75f8083030100663bf8003000e05fc01e40158006128c4f9951f2f7e059411881ed09960f8c97880688027005c0008003000e05fc0098303060a3f542d2800d804a0032009c003000e05fc0b280a524ca000c003817f002a052c009401780060004a8f97bf02ca08c400381ed090e10d4142837b220e225401c8bdf01a254aa000c0010195001e001812b03da001c0d080170005001e00180170032006c0038003086a07b49f491b72f7e008c0ee80028037061c0f68003090e5bf400c93e924b6006c7c380e90046001a00dc01903da02ac00184872dfa4fa492d8001001602b40e787371cd237940fa8e9280330064047800b0e1e0be47304019801607b400c8a3d03650066005801900aa06ca00cc1ed30e2011a005c0010016032a00ac0250005004e00180eb0e6e652405a8e7a801b000c075802f012a2f1a005c003094e5efc0b280eb03da04ac0c680050bfa017408c8319004a026416f83f1231e04ac07581dd0e6e) (q (ReplayFast.packedGroup 3 0x4a400787bd1b92465c16a870904d50026006800300120002008c00322460002006c0110005002e08c802d0007000400181f680130014003800f1d56007cadd40078e1e0022002c04d0007002c0028027028a000c00384a7001a004c091818d2bb65c32005c003000e059400580970006001cbdf800d03da001401381452662004c0aa95db0319004e0b48002800f000c0958013000e002c02b4013800a00340f681e5028a009a006c017001a004c00e801a8027003400980030002005c3bf97bf000e05fc00581ed07da00540059275013d0036009801700060004a8f84a313e65efc118800702fe07b424484d107da) (ReplayFast.packedGroup 0 0x14000991b000500160058011001a0004001800500125d1caed8731000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39517 : (runProg 6 (evenMask 217) (s39517,get4 s39517 0) p39517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s39517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R (R Z7570 u24 24) u104 104),(R u1 Z3 1)⟩,⟨Z585,(R (R Z4442 u42 42) u106 106),Z585,Z585⟩,⟨Z1408,(R (R (R Z5201 u42 42) u84 84) u106 106),Z1408,Z1408⟩,⟨Z2231,(R (R Z6789 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨(R u65 Z129 65),Z3615,(R Z7707 u104 104),(R u65 Z129 65)⟩,⟨Z906,(R (R Z4761 u42 42) u106 106),Z906,Z906⟩,⟨(R u29 Z1508 29),(R (R (R Z5356 u42 42) u84 84) u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,⟨Z1132,Z4924,Z1132,Z1132⟩,⟨Z1761,Z5554,Z1761,Z1761⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7336 u24 24),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z471,Z4194,Z471,Z471⟩,⟨(R u93 Z1292 93),Z5062,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1925,Z6114,Z1925,Z1925⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,Z7618,(R u65 Z27 65)⟩,⟨(R Z613 u80 80),(R (R Z4526 u42 42) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1424,(R (R Z5228 u42 42) u106 106),Z1424,Z1424⟩,⟨(R u60 Z2262 60),(R Z6817 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z174,Z3649,Z7736,Z174⟩,⟨Z954,(R Z4794 u84 84),Z954,Z954⟩,⟨(R u29 Z1567 29),(R Z5403 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4014,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1160,(R Z4947 u84 84),Z1160,Z1160⟩,⟨Z1818,Z5612,Z1818,Z1818⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4254 u84 84),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1336,Z5088,Z1336,Z1336⟩,⟨(R Z1971 u104 104),(R (R Z6313 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u60 Z3066 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R Z7649 u24 24),(R u1 Z44 1)⟩,⟨Z714,Z4599,Z714,Z714⟩,⟨(R Z1462 u124 124),(R (R Z5261 u42 42) u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2314 109),Z6842,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R Z7771 u104 104),(R u65 Z227 65)⟩,⟨Z1003,Z4829,Z1003,Z1003⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5449,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z4078,Z354,Z354⟩,⟨Z1184,Z4973,Z1184,Z1184⟩,⟨Z1834,Z5675,Z1834,Z1834⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z539,Z4318,Z539,Z539⟩,⟨Z1358,Z5115,Z1358,Z1358⟩,⟨(R u56 Z2044 56),Z6378,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 Z3246 127),Z7498,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,(R Z7674 u24 24),(R u1 Z91 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4739,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1487 93),(R Z5322 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2364 109),(R Z6873 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z270,Z3767,Z7824,Z270⟩,⟨(R u93 Z1088 93),Z4889,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5512,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4143,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R Z1248 u84 84),Z5007,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1864,Z5774,Z1864,Z1864⟩,⟨(R u49 Z2913 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z559,Z4386,Z559,Z559⟩,⟨Z1388,Z5143,Z1388,Z1388⟩,⟨Z2194,Z6694,Z2194,Z2194⟩,⟨Z3326,Z7522,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3399,(R Z7575 u24 24),(R u1 Z8 1)⟩,⟨(R Z591 u16 16),Z4475,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1412,Z5209,Z1412,Z1412⟩,⟨(R Z2238 u111 111),Z6793,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z146,Z3619,(R Z7717 u64 64),Z146⟩,⟨Z927,Z4771,Z927,Z927⟩,⟨(R u93 Z1528 93),(R (R (R Z5366 u42 42) u84 84) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2493 49),Z6952,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z297,Z3876,Z297,Z297⟩,⟨Z1136,(R (R Z4930 u42 42) u106 106),Z1136,Z1136⟩,⟨(R Z1786 u39 39),Z5587,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7398 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z482 u42 42),Z4205,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1307,Z5067,Z1307,Z1307⟩,⟨Z1940,Z6237,Z1940,Z1940⟩,⟨(R u127 Z3037 127),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R Z7631 u64 64),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4536,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1428 60),Z5236,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2277,(R (R Z6821 u24 24) u104 104),Z2277,Z2277⟩⟩,⟨⟨Z182,Z3665,(R Z7742 u104 104),Z182⟩,⟨Z979,Z4802,Z979,Z979⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5424 u42 42) u106 106),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2522,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z334,(R (R Z4022 u42 42) u106 106),Z334,Z334⟩,⟨(R Z1169 u24 24),Z4955,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1822,(R (R Z5632 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u56 Z2750 56),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z512,(R Z4270 u84 84),Z512,Z512⟩,⟨Z1343,Z5093,Z1343,Z1343⟩,⟨Z1975,(R (R Z6322 u16 16) u80 80),Z1975,Z1975⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7484 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,(R Z7657 u24 24),(R u65 Z64 65)⟩,⟨(R Z720 u80 80),(R (R Z4651 u42 42) u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z5270 u42 42) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6849,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z247,Z3735,(R Z7781 u64 64),Z247⟩,⟨(R Z1014 u24 24),Z4840,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1641,Z5464,Z1641,Z1641⟩,⟨(R u113 Z2555 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4095 u42 42) u106 106),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1192,Z4981,Z1192,Z1192⟩,⟨Z1838,Z5708,Z1838,Z1838⟩,⟨(R u103 Z2832 103),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z544,Z4334,Z544,Z544⟩,⟨Z1365,Z5121,Z1365,Z1365⟩,⟨Z2048,Z6434,Z2048,Z2048⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7505 u24 24),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R Z7679 u24 24),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4744 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),(R (R (R Z5333 u42 42) u84 84) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6927,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z281,Z3826,Z7834,Z281⟩,⟨Z1105,Z4907,Z1105,Z1105⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5523,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z429,Z4152,Z429,Z429⟩,⟨(R (R Z1252 u84 84) u120 120),Z5016,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1868,(R (R Z5838 u42 42) u106 106),Z1868,Z1868⟩,⟨(R u113 Z2933 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z563,(R (R Z4394 u42 42) u106 106),Z563,Z563⟩,⟨Z1392,Z5159,Z1392,Z1392⟩,⟨Z2209,(R (R Z6749 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3333,Z7532,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,Z7583,(R u65 Z19 65)⟩,⟨Z599,(R (R Z4487 u42 42) u106 106),Z599,Z599⟩,⟨Z1416,Z5213,Z1416,Z1416⟩,⟨Z2247,Z6801,Z2247,Z2247⟩⟩,⟨⟨Z161,Z3635,(R Z7722 u64 64),Z161⟩,⟨(R Z932 u84 84),(R (R Z4777 u42 42) u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1534 93),(R (R (R Z5375 u42 42) u84 84) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),(R Z6976 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z302,Z3881,Z302,Z302⟩,⟨Z1141,(R Z4938 u84 84),Z1141,Z1141⟩,⟨(R u103 Z1796 103),Z5598,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7402 u16 16) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z488,Z4217,Z488,Z488⟩,⟨Z1317,(R Z5075 u84 84),Z1317,Z1317⟩,⟨Z1948,(R (R Z6294 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u127 Z3044 127),(R (R Z7470 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R Z7637 u24 24),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4564 u42 42) u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1432 60),Z5241,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6826 u24 24),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),Z3675,Z7748,(R Z190 u84 84)⟩,⟨(R Z986 u84 84),Z4813,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1593 93),Z5432,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R Z7115 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4050,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1173 u24 24),Z4960,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1826,(R (R Z5656 u42 42) u106 106),Z1826,Z1826⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7419 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z522,(R Z4278 u84 84),Z522,Z522⟩,⟨Z1348,Z5102,Z1348,Z1348⟩,⟨(R u103 Z2019 103),(R (R Z6337 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,(R (R Z7663 u24 24) u104 104),(R u65 Z68 65)⟩,⟨(R Z745 u16 16),(R (R Z4656 u42 42) u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1473 29),Z5280,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R Z6856 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z258,Z3758,(R Z7800 u104 104),Z258⟩,⟨(R u29 Z1056 29),Z4853,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1653 u80 80),(R (R Z5474 u42 42) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2576 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z380,Z4123,Z380,Z380⟩,⟨Z1197,Z4986,Z1197,Z1197⟩,⟨Z1847,Z5719,Z1847,Z1847⟩,⟨(R u56 Z2846 56),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z548,(R (R Z4343 u42 42) u106 106),Z548,Z548⟩,⟨Z1374,Z5129,Z1374,Z1374⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7510 u24 24),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,Z7688,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4752 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,(R Z5341 u84 84),Z1500,Z1500⟩,⟨(R Z2456 u64 64),(R (R Z6935 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z285,Z3854,(R Z7847 u64 64),Z285⟩,⟨(R Z1117 u24 24),Z4911,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1735,Z5532,Z1735,Z1735⟩,⟨(R u113 Z2615 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4163 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1260 29),(R (R Z5036 u42 42) u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1894 u39 39),Z5986,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2946,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z568,Z4402,Z568,Z568⟩,⟨Z1396,Z5178,Z1396,Z1396⟩,⟨Z2213,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2213,Z2213⟩,⟨Z3351,Z7550,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,(R Z7597 u104 104),(R u65 Z23 65)⟩,⟨Z606,Z4517,Z606,Z606⟩,⟨(R u60 Z1420 60),Z5223,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2252 60),Z6807,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z165,Z3642,(R Z7731 u64 64),Z165⟩,⟨Z941,(R Z4789 u84 84),Z941,Z941⟩,⟨(R u29 Z1555 29),(R Z5384 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z3986 u84 84),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1145,(R Z4942 u84 84),Z1145,Z1145⟩,⟨Z1800,Z5603,Z1800,Z1800⟩,⟨(R u113 Z2714 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z499,(R (R Z4226 u42 42) u106 106),Z499,Z499⟩,⟨Z1327,(R Z5079 u84 84),Z1327,Z1327⟩,⟨Z1967,(R (R Z6305 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u60 Z3056 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,(R (R Z7642 u24 24) u64 64),(R u1 Z40 1)⟩,⟨(R Z692 u16 16),(R (R Z4594 u42 42) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1445,(R (R Z5251 u42 42) u106 106),Z1445,Z1445⟩,⟨(R u45 Z2301 45),(R Z6838 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z194,Z3690,Z7759,Z194⟩,⟨Z993,Z4820,Z993,Z993⟩,⟨(R (R Z1627 u16 16) u24 24),Z5438,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2531 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4066,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1180,Z4968,Z1180,Z1180⟩,⟨Z1830,(R (R Z5665 u42 42) u106 106),Z1830,Z1830⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z530,(R Z4294 u84 84),Z530,Z530⟩,⟨Z1354,Z5106,Z1354,Z1354⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7492,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3528,(R Z7670 u24 24),Z87⟩,⟨Z750,(R Z4735 u84 84),Z750,Z750⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5314 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2338 45),Z6863,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z263,Z3762,Z7818,Z263⟩,⟨(R u93 Z1076 93),Z4863,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1658 u80 80),(R (R Z5489 u42 42) u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2587 49),Z7278,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4130,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1229,Z4997,Z1229,Z1229⟩,⟨Z1854,(R (R Z5754 u42 42) u106 106),Z1854,Z1854⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7440 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z555,Z4350,Z555,Z555⟩,⟨Z1382,Z5138,Z1382,Z1382⟩,⟨(R u109 Z2128 109),Z6630,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3320,Z7517,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R Z7697 u104 104),(R u65 Z125 65)⟩,⟨Z894,Z4756,Z894,Z894⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5347 u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6940 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,⟨Z1125,Z4916,Z1125,Z1125⟩,⟨Z1751,(R (R Z5544 u42 42) u106 106),Z1751,Z1751⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7314,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z459,Z4170,Z459,Z459⟩,⟨Z1278,Z5058,Z1278,Z1278⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6022,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7456 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z575,Z4426,Z575,Z575⟩,⟨Z1403,(R Z5196 u84 84),Z1403,Z1403⟩,⟨Z2223,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2223,Z2223⟩,⟨Z3372,(R Z7556 u64 64),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R Z7571 u24 24),(R u1 Z4 1)⟩,⟨(R Z586 u16 16),(R (R Z4443 u42 42) u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1409,(R Z5202 u84 84),Z1409,Z1409⟩,⟨Z2235,(R (R Z6790 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨(R u65 Z130 65),Z3616,Z7712,(R u65 Z130 65)⟩,⟨Z907,(R Z4768 u84 84),Z907,Z907⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5358 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6946,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z294,Z3873,Z294,Z294⟩,⟨Z1133,Z4925,Z1133,Z1133⟩,⟨(R Z1762 u106 106),(R (R Z5566 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2647 56),(R Z7339 u24 24),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z476,Z4195,Z476,Z476⟩,⟨(R u93 Z1293 93),Z5063,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1935,Z6146,Z1935,Z1935⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,Z7620,(R u65 Z28 65)⟩,⟨(R Z614 u80 80),(R (R Z4527 u42 42) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1425,Z5229,Z1425,Z1425⟩,⟨(R Z2264 u42 42),(R Z6818 u24 24),(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨Z176,Z3651,Z7738,Z176⟩,⟨Z959,Z4799,Z959,Z959⟩,⟨(R u93 Z1580 93),Z5418,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z331,Z4015,Z331,Z331⟩,⟨Z1161,Z4952,Z1161,Z1161⟩,⟨Z1819,(R (R Z5618 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4258 u84 84),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1337,Z5089,Z1337,Z1337⟩,⟨(R Z1972 u104 104),(R (R Z6314 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z3067 60),(R (R Z7480 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R (R Z7652 u24 24) u104 104),(R u1 Z45 1)⟩,⟨Z715,Z4603,Z715,Z715⟩,⟨(R (R Z1463 u84 84) u124 124),Z5262,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),Z6843,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3724,(R Z7773 u104 104),(R u65 Z232 65)⟩,⟨Z1004,(R (R Z4831 u42 42) u106 106),Z1004,Z1004⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5455,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z357,Z4081,Z357,Z357⟩,⟨Z1186,Z4974,Z1186,Z1186⟩,⟨Z1835,(R (R Z5687 u42 42) u106 106),Z1835,Z1835⟩,⟨(R u103 Z2829 103),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z541,Z4322,Z541,Z541⟩,⟨Z1359,Z5116,Z1359,Z1359⟩,⟨Z2045,Z6386,Z2045,Z2045⟩,⟨(R u127 Z3255 127),(R Z7500 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R Z7675 u24 24),(R u1 Z92 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4740,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1489 93),(R Z5327 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6875,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z275,Z3773,Z7830,Z275⟩,⟨Z1091,Z4904,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5514 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4146,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5012,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z1865 u104 104),(R (R Z5796 u42 42) u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2921 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z560,Z4387,Z560,Z560⟩,⟨Z1389,(R (R Z5150 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2197,(R (R Z6716 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3327,Z7524,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3408,(R (R Z7577 u24 24) u64 64),(R u1 Z12 1)⟩,⟨Z593,Z4477,Z593,Z593⟩,⟨Z1413,Z5210,Z1413,Z1413⟩,⟨(R Z2240 u111 111),(R Z6794 u24 24),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z152,Z3620,Z7718,Z152⟩,⟨Z928,Z4772,Z928,Z928⟩,⟨(R u93 Z1529 93),(R Z5367 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),Z6953,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z298,Z3877,Z298,Z298⟩,⟨Z1137,Z4931,Z1137,Z1137⟩,⟨(R Z1787 u39 39),Z5588,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z7399 u16 16) u24 24) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z483 u42 42),Z4206,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1309,Z5068,Z1309,Z1309⟩,⟨Z1943,Z6238,Z1943,Z1943⟩,⟨(R u127 Z3038 127),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R Z7633 u24 24),(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4556,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1429 60),Z5237,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2286,(R Z6822 u24 24),Z2286,Z2286⟩⟩,⟨⟨Z185,Z3668,(R Z7743 u104 104),Z185⟩,⟨(R Z983 u84 84),Z4804,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1590 93),Z5425,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z7088,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4023 u42 42) u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1170 u24 24),Z4956,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1823,(R (R Z5633 u42 42) u106 106),Z1823,Z1823⟩,⟨(R u62 Z2754 62),(R (R Z7416 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z515,(R Z4274 u84 84),Z515,Z515⟩,⟨Z1344,(R (R Z5095 u42 42) u106 106),Z1344,Z1344⟩,⟨(R Z1976 u104 104),(R (R Z6326 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R (R Z7660 u24 24) u104 104),(R u65 Z65 65)⟩,⟨(R Z721 u80 80),(R (R Z4652 u42 42) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1469 29),Z5272,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z6850,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z249,Z3739,Z7782,Z249⟩,⟨(R Z1015 u24 24),(R (R Z4842 u42 42) u106 106),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1643,(R (R Z5466 u42 42) u106 106),Z1643,Z1643⟩,⟨(R u113 Z2556 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4096 u42 42) u106 106),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1193,Z4982,Z1193,Z1193⟩,⟨Z1839,(R (R Z5710 u42 42) u106 106),Z1839,Z1839⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z545,Z4335,Z545,Z545⟩,⟨Z1368,Z5122,Z1368,Z1368⟩,⟨(R u56 Z2049 56),(R Z6450 u24 24),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7506 u24 24),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R (R Z7681 u24 24) u64 64),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4745,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5334 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R (R Z6932 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z282,Z3827,Z7840,Z282⟩,⟨Z1113,Z4908,Z1113,Z1113⟩,⟨Z1712,(R (R Z5525 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2612 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5022 u42 42) u106 106),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R Z1869 u104 104),(R (R Z5970 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,(R (R Z4395 u42 42) u106 106),Z564,Z564⟩,⟨Z1393,Z5160,Z1393,Z1393⟩,⟨Z2210,(R (R Z6764 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3335,Z7533,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7585,(R u65 Z20 65)⟩,⟨Z600,Z4494,Z600,Z600⟩,⟨(R u60 Z1417 60),(R (R Z5215 u42 42) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2248 60),Z6803,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z162,Z3637,Z7724,Z162⟩,⟨(R Z933 u84 84),(R Z4785 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1552 u126 126),(R Z5376 u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2509 113),Z6987,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z308,Z3974,Z308,Z308⟩,⟨Z1142,(R Z4939 u84 84),Z1142,Z1142⟩,⟨(R u103 Z1797 103),Z5599,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2682 49),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z4218,Z491,Z491⟩,⟨Z1321,(R Z5076 u84 84),Z1321,Z1321⟩,⟨Z1949,(R (R Z6298 u16 16) u80 80),Z1949,Z1949⟩,⟨(R Z3049 u124 124),(R (R Z7471 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R Z7638 u24 24),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4567,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1433 60),Z5242,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6828 u24 24) u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨(R Z191 u84 84),Z3677,Z7751,(R Z191 u84 84)⟩,⟨Z988,Z4814,Z988,Z988⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5434,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2528 49),Z7122,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4054,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1175,Z4961,Z1175,Z1175⟩,⟨Z1827,Z5657,Z1827,Z1827⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7421 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z524,(R (R (R Z4286 u42 42) u84 84) u106 106),Z524,Z524⟩,⟨Z1349,Z5103,Z1349,Z1349⟩,⟨(R u103 Z2022 103),(R (R Z6338 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7489 u24 24),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,(R (R Z7664 u24 24) u104 104),(R u65 Z69 65)⟩,⟨(R Z746 u16 16),Z4674,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5292 u42 42) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6857 u104 104),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z259,Z3759,(R Z7803 u104 104),Z259⟩,⟨(R u29 Z1057 29),Z4859,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1655 u80 80),Z5475,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),Z7205,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z382,Z4124,Z382,Z382⟩,⟨Z1198,Z4991,Z1198,Z1198⟩,⟨Z1848,(R (R Z5732 u42 42) u106 106),Z1848,Z1848⟩,⟨(R u56 Z2852 56),(R (R Z7437 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z550,Z4345,Z550,Z550⟩,⟨Z1375,(R (R Z5131 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u45 Z2096 45),Z6518,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3317,(R (R Z7511 u24 24) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R Z7689 u104 104),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4753,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5343 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2457 u16 16),(R (R Z6936 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z286,Z3858,(R Z7852 u64 64),Z286⟩,⟨(R Z1119 u24 24),Z4912,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1736 u42 42),Z5533,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2616 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4164 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1261 29),(R (R Z5037 u42 42) u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6002,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z569,Z4404,Z569,Z569⟩,⟨Z1400,(R Z5193 u84 84),Z1400,Z1400⟩,⟨Z2214,(R (R Z6782 u16 16) u80 80),Z2214,Z2214⟩,⟨Z3352,(R Z7551 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3424,(R Z7607 u104 104),(R u65 Z24 65)⟩,⟨Z607,Z4518,Z607,Z607⟩,⟨Z1421,Z5224,Z1421,Z1421⟩,⟨(R u60 Z2259 60),Z6812,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z166,Z3644,(R Z7733 u104 104),Z166⟩,⟨Z944,(R Z4790 u84 84),Z944,Z944⟩,⟨(R u29 Z1556 29),(R Z5385 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3991,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1146,(R Z4943 u84 84),Z1146,Z1146⟩,⟨(R u103 Z1808 103),Z5608,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2720 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z502,(R (R Z4227 u42 42) u106 106),Z502,Z502⟩,⟨Z1329,(R (R (R Z5081 u42 42) u84 84) u106 106),Z1329,Z1329⟩,⟨Z1968,(R (R Z6306 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u60 Z3060 60),(R (R Z7475 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R (R Z7644 u24 24) u104 104),(R u1 Z41 1)⟩,⟨(R Z693 u16 16),(R (R Z4595 u42 42) u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1451,Z5253,Z1451,Z1451⟩,⟨(R u45 Z2303 45),Z6839,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3691,Z7760,(R u1 Z195 1)⟩,⟨Z997,Z4821,Z997,Z997⟩,⟨(R (R Z1628 u24 24) u64 64),Z5443,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4069,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1181,Z4969,Z1181,Z1181⟩,⟨Z1831,Z5667,Z1831,Z1831⟩,⟨Z2787,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z531,(R Z4296 u84 84),Z531,Z531⟩,⟨Z1355,(R (R Z5108 u42 42) u106 106),Z1355,Z1355⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7494,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R Z7671 u24 24),Z88⟩,⟨Z767,Z4736,Z767,Z767⟩,⟨(R u93 Z1484 93),(R Z5315 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6864,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z264,Z3763,Z7820,Z264⟩,⟨(R u93 Z1077 93),(R (R Z4869 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5494,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7286 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4134,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1230,Z5003,Z1230,Z1230⟩,⟨Z1858,Z5755,Z1858,Z1858⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7441 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z556,Z4370,Z556,Z556⟩,⟨Z1383,Z5139,Z1383,Z1383⟩,⟨(R Z2133 u106 106),Z6638,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3321,Z7519,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z7698,(R u65 Z126 65)⟩,⟨Z900,Z4757,Z900,Z900⟩,⟨(R u29 Z1505 29),(R Z5352 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6941 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,⟨Z1127,(R Z4921 u84 84),Z1127,Z1127⟩,⟨Z1754,Z5546,Z1754,Z1754⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7318,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z460,Z4171,Z460,Z460⟩,⟨(R u93 Z1281 93),Z5059,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6042 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7458 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z579,Z4429,Z579,Z579⟩,⟨Z1404,(R Z5197 u84 84),Z1404,Z1404⟩,⟨Z2224,(R (R Z6786 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3373,(R Z7560 u64 64),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3393,(R Z7572 u24 24),(R u1 Z5 1)⟩,⟨(R Z588 u16 16),Z4446,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1410,(R Z5203 u84 84),Z1410,Z1410⟩,⟨(R Z2236 u111 111),(R (R Z6791 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z139,Z3617,Z7715,Z139⟩,⟨Z908,Z4769,Z908,Z908⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5363 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6949,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z295,Z3874,Z295,Z295⟩,⟨Z1134,Z4926,Z1134,Z1134⟩,⟨(R Z1763 u106 106),(R (R Z5567 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2648 60),Z7383,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z480,Z4201,Z480,Z480⟩,⟨(R u93 Z1299 93),Z5064,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1936,(R (R Z6174 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2999,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,(R Z7622 u64 64),(R u65 Z29 65)⟩,⟨(R Z616 u80 80),Z4531,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1426 60),Z5230,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2273,(R Z6819 u24 24),Z2273,Z2273⟩⟩,⟨⟨Z178,Z3654,(R Z7740 u64 64),Z178⟩,⟨Z960,Z4800,Z960,Z960⟩,⟨(R u93 Z1581 93),Z5419,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z332,Z4016,Z332,Z332⟩,⟨Z1166,Z4953,Z1166,Z1166⟩,⟨Z1820,Z5619,Z1820,Z1820⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7412 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4262 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1341,Z5090,Z1341,Z1341⟩,⟨(R Z1973 u104 104),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z3068 60),(R (R Z7481 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R Z7654 u24 24),(R u65 Z62 65)⟩,⟨(R Z718 u80 80),Z4604,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5263,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R Z6847 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3729,Z7776,(R u65 Z233 65)⟩,⟨Z1005,Z4833,Z1005,Z1005⟩,⟨Z1637,(R (R Z5457 u42 42) u106 106),Z1637,Z1637⟩,⟨(R u113 Z2553 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z360,Z4086,Z360,Z360⟩,⟨Z1187,Z4979,Z1187,Z1187⟩,⟨Z1836,(R (R Z5688 u42 42) u106 106),Z1836,Z1836⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z542,Z4326,Z542,Z542⟩,⟨Z1360,Z5118,Z1360,Z1360⟩,⟨(R u56 Z2046 56),Z6406,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7501 u24 24),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3559,(R Z7676 u24 24),(R u1 Z99 1)⟩,⟨Z830,Z4741,Z830,Z830⟩,⟨(R u93 Z1490 93),(R Z5329 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z276,Z3774,(R Z7831 u64 64),Z276⟩,⟨Z1095,(R Z4905 u84 84),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5515,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z4147,Z406,Z406⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5014 u42 42) u106 106),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z1866 u104 104),(R (R Z5797 u42 42) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2927 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z561,Z4388,Z561,Z561⟩,⟨Z1390,Z5151,Z1390,Z1390⟩,⟨Z2198,Z6726,Z2198,Z2198⟩,⟨Z3328,Z7525,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,Z7578,(R u1 Z16 1)⟩,⟨Z594,Z4478,Z594,Z594⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨(R Z2241 u111 111),Z6795,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z158,Z3632,Z7720,Z158⟩,⟨(R Z930 u84 84),Z4774,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1531 93),(R Z5368 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6954,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z299,Z3878,Z299,Z299⟩,⟨Z1139,Z4932,Z1139,Z1139⟩,⟨(R Z1788 u39 39),(R (R Z5591 u42 42) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7400 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z485 u42 42),Z4210,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1315,(R Z5073 u84 84),Z1315,Z1315⟩,⟨Z1945,Z6270,Z1945,Z1945⟩,⟨(R u127 Z3042 127),(R (R Z7468 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R (R Z7635 u24 24) u104 104),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4561 u42 42) u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1430,Z5238,Z1430,Z1430⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6823 u24 24),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨(R Z188 u84 84),Z3671,(R Z7745 u104 104),(R Z188 u84 84)⟩,⟨(R Z984 u84 84),(R (R Z4806 u42 42) u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1591 93),Z5426,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R Z7111 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4024 u42 42) u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1171 u24 24),Z4957,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1824,Z5638,Z1824,Z1824⟩,⟨Z2770,(R (R Z7417 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z518,(R Z4275 u84 84),Z518,Z518⟩,⟨Z1345,Z5096,Z1345,Z1345⟩,⟨(R u103 Z2015 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7486 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R (R Z7661 u24 24) u104 104),(R u65 Z66 65)⟩,⟨Z722,(R (R Z4654 u42 42) u106 106),Z722,Z722⟩,⟨(R u29 Z1470 29),(R (R Z5278 u42 42) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6851,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z250,Z3741,(R Z7786 u64 64),Z250⟩,⟨Z1042,Z4844,Z1042,Z1042⟩,⟨Z1647,Z5467,Z1647,Z1647⟩,⟨(R u113 Z2557 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4101,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1195,(R (R Z4984 u42 42) u106 106),Z1195,Z1195⟩,⟨Z1840,Z5712,Z1840,Z1840⟩,⟨(R u56 Z2841 56),(R (R Z7434 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z546,(R (R Z4341 u42 42) u106 106),Z546,Z546⟩,⟨Z1369,Z5127,Z1369,Z1369⟩,⟨(R u56 Z2050 56),(R (R Z6462 u24 24) u104 104),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7507 u24 24),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R Z7682 u24 24),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4746,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5335 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2440,(R (R Z6933 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨Z283,Z3829,(R Z7841 u64 64),Z283⟩,⟨Z1114,Z4909,Z1114,Z1114⟩,⟨(R Z1733 u42 42),Z5526,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2613 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,Z5023,Z1254,Z1254⟩,⟨(R Z1870 u104 104),Z5974,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2939 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z565,Z4397,Z565,Z565⟩,⟨Z1394,(R (R Z5172 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2211,(R (R Z6779 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3337,Z7546,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z7587 u64 64),(R u65 Z21 65)⟩,⟨Z601,Z4496,Z601,Z601⟩,⟨Z1418,Z5216,Z1418,Z1418⟩,⟨Z2249,(R Z6805 u64 64),Z2249,Z2249⟩⟩,⟨⟨Z163,Z3639,(R Z7726 u64 64),Z163⟩,⟨Z934,(R Z4786 u84 84),Z934,Z934⟩,⟨Z1553,(R Z5377 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z7010 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z314,Z3979,Z314,Z314⟩,⟨Z1143,(R Z4940 u84 84),Z1143,Z1143⟩,⟨(R u103 Z1798 103),(R (R Z5601 u42 42) u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2708 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z496,Z4219,Z496,Z496⟩,⟨Z1322,(R Z5077 u84 84),Z1322,Z1322⟩,⟨Z1956,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1956,Z1956⟩,⟨(R u60 Z3054 60),(R (R Z7472 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R Z7640 u24 24),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4568,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,Z5247,Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z6833,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3679,Z7754,(R Z192 u84 84)⟩,⟨Z991,Z4817,Z991,Z991⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5436 u42 42) u106 106),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2529 49),Z7124,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z343,(R Z4058 u84 84),Z343,Z343⟩,⟨Z1177,Z4966,Z1177,Z1177⟩,⟨Z1828,Z5658,Z1828,Z1828⟩,⟨(R Z2783 u120 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z525,(R (R (R Z4287 u42 42) u84 84) u106 106),Z525,Z525⟩,⟨Z1350,Z5104,Z1350,Z1350⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R Z6341 u16 16) u80 80),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7490,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R (R (R Z7666 u24 24) u64 64) u104 104),(R u65 Z70 65)⟩,⟨(R Z747 u16 16),Z4733,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5293 u42 42) u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2333 45),(R Z6858 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z261,Z3760,(R (R Z7807 u64 64) u104 104),Z261⟩,⟨Z1065,(R (R Z4861 u42 42) u106 106),Z1065,Z1065⟩,⟨(R Z1656 u80 80),Z5476,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2578 49),Z7208,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z385,(R Z4126 u84 84),Z385,Z385⟩,⟨Z1199,Z4993,Z1199,Z1199⟩,⟨Z1852,(R (R Z5733 u42 42) u106 106),Z1852,Z1852⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7438 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z551,Z4346,Z551,Z551⟩,⟨Z1380,Z5132,Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z6578,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3318,Z7515,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7690,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4754,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),(R (R (R Z5345 u42 42) u84 84) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6937 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z287,Z3859,Z287,Z287⟩,⟨Z1122,(R (R Z4914 u42 42) u106 106),Z1122,Z1122⟩,⟨(R Z1737 u42 42),(R (R Z5535 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2617 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4166,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1266 29),Z5042,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z1905 109),Z6006,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2953 62),(R (R Z7454 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z573,Z4422,Z573,Z573⟩,⟨Z1401,(R Z5194 u84 84),Z1401,Z1401⟩,⟨Z2217,(R (R Z6783 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3357,Z7552,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z7612,(R u65 Z25 65)⟩,⟨Z611,Z4519,Z611,Z611⟩,⟨(R u60 Z1422 60),Z5225,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2260,Z6813,Z2260,Z2260⟩⟩,⟨⟨Z167,Z3645,Z7734,Z167⟩,⟨Z945,(R (R (R Z4792 u42 42) u84 84) u106 106),Z945,Z945⟩,⟨(R u29 Z1564 29),(R (R (R Z5397 u42 42) u84 84) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z328,Z3998,Z328,Z328⟩,⟨Z1147,(R (R (R Z4945 u42 42) u84 84) u106 106),Z1147,Z1147⟩,⟨(R u103 Z1809 103),(R (R Z5610 u42 42) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2731 u125 125),(R (R Z7408 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z506,(R (R Z4228 u42 42) u106 106),Z506,Z506⟩,⟨Z1330,(R Z5082 u84 84),Z1330,Z1330⟩,⟨Z1969,(R (R Z6309 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u60 Z3061 60),(R (R Z7476 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R Z7646 u24 24),(R u1 Z42 1)⟩,⟨(R Z694 u16 16),(R (R Z4596 u42 42) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1460 u84 84),Z5258,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2305 45),(R Z6840 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R Z7769 u104 104),(R u65 Z221 65)⟩,⟨Z998,Z4826,Z998,Z998⟩,⟨(R (R Z1629 u16 16) u64 64),Z5445,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z347,Z4070,Z347,Z347⟩,⟨Z1182,Z4970,Z1182,Z1182⟩,⟨Z1832,(R (R Z5673 u42 42) u106 106),Z1832,Z1832⟩,⟨(R u56 Z2791 56),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z534,Z4314,Z534,Z534⟩,⟨Z1356,Z5109,Z1356,Z1356⟩,⟨(R (R u103 Z2029 103) u111 111),Z6350,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 Z3242 127),Z7495,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3534,(R (R Z7672 u24 24) u64 64),(R u1 Z89 1)⟩,⟨(R Z771 u80 80),Z4737,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5318 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6869,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z267,Z3764,Z7821,Z267⟩,⟨(R u93 Z1082 93),(R (R Z4883 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5509,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z402 u104 104),Z4135,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1235,(R (R Z5005 u42 42) u106 106),Z1235,Z1235⟩,⟨Z1859,(R (R Z5768 u42 42) u106 106),Z1859,Z1859⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7442 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z557,Z4374,Z557,Z557⟩,⟨Z1384,(R (R Z5141 u42 42) u106 106),Z1384,Z1384⟩,⟨Z2189,Z6666,Z2189,Z2189⟩,⟨Z3323,Z7520,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7702,(R u65 Z127 65)⟩,⟨Z901,Z4758,Z901,Z901⟩,⟨(R u29 Z1506 29),(R Z5353 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2473,(R (R Z6943 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z291,Z3864,Z291,Z291⟩,⟨Z1128,Z4922,Z1128,Z1128⟩,⟨(R Z1759 u106 106),(R (R Z5552 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2641 56),(R Z7320 u24 24),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z465,Z4172,Z465,Z465⟩,⟨(R u93 Z1286 93),Z5060,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z1917 109),Z6078,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7459 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z580,Z4434,Z580,Z580⟩,⟨Z1406,(R Z5198 u84 84),Z1406,Z1406⟩,⟨Z2225,(R (R Z6787 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3375,(R Z7567 u24 24),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3395,(R Z7573 u24 24),(R u1 Z7 1)⟩,⟨(R Z590 u16 16),Z4470,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1411,Z5208,Z1411,Z1411⟩,⟨(R Z2237 u111 111),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z141,Z3618,Z7716,Z141⟩,⟨Z926,Z4770,Z926,Z926⟩,⟨(R u93 Z1527 93),(R Z5364 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6950,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z296,Z3875,Z296,Z296⟩,⟨Z1135,Z4928,Z1135,Z1135⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7387 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z481 u42 42),Z4202,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1304,(R (R Z5066 u42 42) u106 106),Z1304,Z1304⟩,⟨Z1937,(R (R Z6234 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u60 Z3009 60),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R Z7626 u64 64),(R u65 Z30 65)⟩,⟨(R Z617 u80 80),Z4534,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1427,Z5235,Z1427,Z1427⟩,⟨Z2275,(R Z6820 u24 24),Z2275,Z2275⟩⟩,⟨⟨Z180,Z3656,(R Z7741 u104 104),Z180⟩,⟨Z962,Z4801,Z962,Z962⟩,⟨(R u93 Z1582 93),Z5422,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4021 u42 42) u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1167,Z4954,Z1167,Z1167⟩,⟨Z1821,Z5620,Z1821,Z1821⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7414 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4266 u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1342,Z5091,Z1342,Z1342⟩,⟨(R Z1974 u104 104),(R (R Z6321 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z3072 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R Z7655 u24 24),(R u65 Z63 65)⟩,⟨(R Z719 u80 80),(R (R Z4650 u42 42) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5268,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6848 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z244,Z3733,Z7779,Z244⟩,⟨Z1009,Z4838,Z1009,Z1009⟩,⟨Z1639,Z5458,Z1639,Z1639⟩,⟨(R u113 Z2554 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,(R (R Z4094 u42 42) u106 106),Z366,Z366⟩,⟨Z1190,Z4980,Z1190,Z1190⟩,⟨Z1837,Z5693,Z1837,Z1837⟩,⟨(R u127 Z2831 127),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z543,Z4327,Z543,Z543⟩,⟨Z1362,(R (R Z5120 u42 42) u106 106),Z1362,Z1362⟩,⟨(R u56 Z2047 56),Z6426,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7503 u24 24),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R (R Z7677 u24 24) u64 64),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4742,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1491 93),(R Z5331 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6903,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z277,Z3823,(R Z7832 u64 64),Z277⟩,⟨Z1101,Z4906,Z1101,Z1101⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5516,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4151,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1251 u120 120),Z5015,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z1867 u104 104),Z5802,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2928 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z562,(R (R Z4393 u42 42) u106 106),Z562,Z562⟩,⟨Z1391,(R (R Z5158 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2199,(R (R Z6733 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3331,Z7526,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,Z7582,(R u1 Z18 1)⟩,⟨Z595,(R (R Z4486 u42 42) u106 106),Z595,Z595⟩,⟨Z1415,Z5212,Z1415,Z1415⟩,⟨Z2242,Z6800,Z2242,Z2242⟩⟩,⟨⟨Z159,Z3633,Z7721,Z159⟩,⟨(R Z931 u84 84),Z4775,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1532 93),(R Z5373 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6966,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z1140,(R Z4937 u84 84),Z1140,Z1140⟩,⟨Z1789,Z5593,Z1789,Z1789⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7401 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z486,Z4215,Z486,Z486⟩,⟨Z1316,(R Z5074 u84 84),Z1316,Z1316⟩,⟨Z1946,(R Z6290 u64 64),Z1946,Z1946⟩,⟨(R u127 Z3043 127),(R (R Z7469 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨Z35,Z3458,(R Z7636 u24 24),Z35⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4563 u42 42) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1431 60),(R (R Z5240 u42 42) u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6824 u24 24),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z189,Z3672,(R (R Z7747 u64 64) u104 104),Z189⟩,⟨(R Z985 u84 84),Z4808,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5431,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2526 49),(R Z7112 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z340,Z4027,Z340,Z340⟩,⟨(R Z1172 u24 24),(R (R Z4959 u42 42) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1825,Z5654,Z1825,Z1825⟩,⟨Z2779,(R (R Z7418 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z519,(R Z4277 u84 84),Z519,Z519⟩,⟨Z1347,Z5097,Z1347,Z1347⟩,⟨(R u103 Z2016 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3508,(R (R Z7662 u24 24) u104 104),(R u65 Z67 65)⟩,⟨Z724,(R (R Z4655 u42 42) u106 106),Z724,Z724⟩,⟨(R u29 Z1471 29),Z5279,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,(R Z6855 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z255,Z3756,(R Z7797 u104 104),Z255⟩,⟨(R u29 Z1044 29),(R (R Z4852 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1650,Z5468,Z1650,Z1650⟩,⟨(R u113 Z2558 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4122,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1196,Z4985,Z1196,Z1196⟩,⟨Z1846,(R (R Z5718 u42 42) u106 106),Z1846,Z1846⟩,⟨(R u56 Z2843 56),(R (R Z7435 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z547,(R (R Z4342 u42 42) u106 106),Z547,Z547⟩,⟨Z1370,Z5128,Z1370,Z1370⟩,⟨(R Z2052 u39 39),(R Z6470 u24 24),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u127 Z3300 127),(R Z7509 u24 24),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R (R Z7686 u24 24) u64 64),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4751,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5340 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2446,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z284,Z3830,(R Z7842 u64 64),Z284⟩,⟨(R Z1116 u24 24),Z4910,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1734 u42 42),Z5527,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2614 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4162 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z5024,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R Z2942 u125 125),(R (R Z7451 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z567,Z4399,Z567,Z567⟩,⟨Z1395,(R (R Z5173 u42 42) u106 106),Z1395,Z1395⟩,⟨Z2212,(R (R Z6780 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3339,Z7548,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,Z7592,(R u65 Z22 65)⟩,⟨Z605,Z4513,Z605,Z605⟩,⟨Z1419,Z5217,Z1419,Z1419⟩,⟨(R u60 Z2250 60),(R Z6806 u24 24),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z164,Z3641,Z7730,Z164⟩,⟨Z936,(R Z4787 u84 84),Z936,Z936⟩,⟨(R u29 Z1554 29),(R (R (R Z5383 u42 42) u84 84) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R Z7030 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z317,Z3980,Z317,Z317⟩,⟨Z1144,(R Z4941 u84 84),Z1144,Z1144⟩,⟨Z1799,Z5602,Z1799,Z1799⟩,⟨(R u113 Z2713 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z497,Z4220,Z497,Z497⟩,⟨Z1323,(R Z5078 u84 84),Z1323,Z1323⟩,⟨Z1960,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1960,Z1960⟩,⟨(R u60 Z3055 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R Z7641 u24 24),(R u1 Z39 1)⟩,⟨Z671,(R (R Z4593 u42 42) u106 106),Z671,Z671⟩,⟨Z1442,Z5249,Z1442,Z1442⟩,⟨(R u45 Z2298 45),Z6834,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3689,(R Z7758 u64 64),(R Z193 u84 84)⟩,⟨Z992,(R (R Z4819 u42 42) u106 106),Z992,Z992⟩,⟨Z1606,Z5437,Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z7125,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4062,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1179,Z4967,Z1179,Z1179⟩,⟨Z1829,Z5663,Z1829,Z1829⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (R Z7423 u16 16) u24 24) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z529,(R Z4293 u84 84),Z529,Z529⟩,⟨Z1353,Z5105,Z1353,Z1353⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R Z6342 u16 16) u80 80),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7491,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,(R Z7667 u24 24),(R u65 Z71 65)⟩,⟨(R Z748 u16 16),Z4734,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1477 29),Z5298,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6862 u64 64) u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z262,Z3761,(R Z7809 u104 104),Z262⟩,⟨(R u93 Z1070 93),Z4862,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1657 u80 80),(R (R Z5488 u42 42) u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2579 49),Z7209,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z391,(R Z4128 u84 84),Z391,Z391⟩,⟨Z1200,(R (R Z4995 u42 42) u106 106),Z1200,Z1200⟩,⟨Z1853,Z5738,Z1853,Z1853⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7439 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z554,Z4347,Z554,Z554⟩,⟨Z1381,Z5133,Z1381,Z1381⟩,⟨(R u109 Z2122 109),(R Z6606 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3319,Z7516,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3594,Z7692,(R u65 Z118 65)⟩,⟨Z883,Z4755,Z883,Z883⟩,⟨(R u29 Z1503 29),(R Z5346 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z288,Z3860,Z288,Z288⟩,⟨Z1124,Z4915,Z1124,Z1124⟩,⟨Z1750,Z5537,Z1750,Z1750⟩,⟨Z2628,Z7309,Z2628,Z2628⟩⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,⟨(R u29 Z1267 29),(R Z5057 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z1906 109),Z6018,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7455 u16 16) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z574,Z4425,Z574,Z574⟩,⟨Z1402,(R Z5195 u84 84),Z1402,Z1402⟩,⟨Z2219,(R (R Z6784 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3359,Z7554,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3428,(R Z7617 u64 64),(R u65 Z26 65)⟩,⟨(R Z612 u80 80),(R (R Z4525 u42 42) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1423 60),Z5226,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2261 60),Z6815,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z172,Z3647,Z7735,Z172⟩,⟨Z953,(R Z4793 u84 84),Z953,Z953⟩,⟨(R u29 Z1565 29),(R (R (R Z5398 u42 42) u84 84) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z329,Z4011,Z329,Z329⟩,⟨Z1148,(R Z4946 u84 84),Z1148,Z1148⟩,⟨Z1815,Z5611,Z1815,Z1815⟩,⟨Z2734,(R (R Z7409 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z507 u106 106),Z4231,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1335,(R Z5083 u84 84),Z1335,Z1335⟩,⟨Z1970,(R (R Z6310 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u60 Z3062 60),(R (R Z7477 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R Z7647 u24 24),(R u1 Z43 1)⟩,⟨(R Z695 u16 16),Z4598,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5259,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6841,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u65 Z226 65),Z3718,(R Z7770 u104 104),(R u65 Z226 65)⟩,⟨Z999,Z4827,Z999,Z999⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5447 u42 42) u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z353,Z4074,Z353,Z353⟩,⟨Z1183,(R (R Z4972 u42 42) u106 106),Z1183,Z1183⟩,⟨Z1833,Z5674,Z1833,Z1833⟩,⟨(R u56 Z2794 56),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z536,Z4315,Z536,Z536⟩,⟨Z1357,Z5110,Z1357,Z1357⟩,⟨(R u56 Z2042 56),Z6358,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 Z3244 127),Z7496,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R Z7673 u24 24),(R u1 Z90 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4738,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1486 93),(R (R (R Z5320 u42 42) u84 84) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z6871,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z269,Z3765,(R Z7822 u64 64),Z269⟩,⟨(R u93 Z1083 93),(R (R Z4884 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5510,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4136,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1241,Z5006,Z1241,Z1241⟩,⟨Z1860,(R (R Z5769 u42 42) u106 106),Z1860,Z1860⟩,⟨(R u49 Z2902 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z558,Z4378,Z558,Z558⟩,⟨Z1385,Z5142,Z1385,Z1385⟩,⟨Z2191,Z6690,Z2191,Z2191⟩,⟨Z3325,(R Z7521 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R Z7705 u104 104),(R u65 Z128 65)⟩,⟨Z904,Z4759,Z904,Z904⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5354 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2482 u104 104) u111 111),(R (R Z6944 u16 16) u80 80),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨Z1131,Z4923,Z1131,Z1131⟩,⟨(R Z1760 u106 106),Z5553,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7335 u24 24) u104 104),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z470,(R Z4190 u84 84),Z470,Z470⟩,⟨(R u93 Z1287 93),Z5061,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1924,(R (R Z6110 u16 16) u80 80),Z1924,Z1924⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z581,(R (R Z4441 u42 42) u106 106),Z581,Z581⟩,⟨Z1407,(R Z5199 u84 84),Z1407,Z1407⟩,⟨Z2229,(R (R Z6788 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3382,(R Z7568 u24 24),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39517 ok39517)
