import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 828744798566744086) (lf 57349)) (node (lf 1400875) (lf 783712102304301084) (lf 1107999865461932100) (lf 1400875)) (node (lf 15772246155) (lf 864791191529979958) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 138005219033156) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136398098442) (lf 963877533244899358) (lf 1044925280483147812) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 7084333437505344225310) (lf 9003056061838852423768) (lf 1466419)) (node (lf 64327403610181) (lf 14362001486) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 936826793187459084) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087519248516) (lf 13087146056) (lf 1062940778772856870) (lf 954862087519248516)) (node (lf 3825655861) (lf 7527136365566029725736) (lf 3825655861) (lf 3825655861)) (node (lf 794713) (lf 1130534357884059662) (lf 794713) (lf 794713)) (node (lf 141304224555201) (lf 140753326931980) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 532497) (lf 774698308261478416) (lf 140753058463792) (lf 532497)) (node (lf 1564735) (lf 9298167914032467279916) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 137999849914406) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408193) (lf 6789140490831622602772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 878287698908119056) (lf 936831191234412566) (lf 1597587)) (node (lf 130303739125925) (lf 7527136358968959959068) (lf 140753326932036) (lf 130303739125925)) (node (lf 1062970472298815690) (lf 9298077853035035983936) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040943819) (lf 1130538759688732742) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 864785697394393132) (lf 1062939679261229092) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 7822284265248361283614) (lf 9076897090125446414440) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 1135030259722092640) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134705544077493) (lf 972867685371379724) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963870385950048390) (lf 123158389325902) (lf 9076770953051996094502) (lf 963870385950048390)) (node (lf 101717107974313) (lf 116559507521576) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 1062934734143586324) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 1153012773601722382) (lf 3195149) (lf 3195149))) (node (node (lf 95119098552453) (lf 864770298124697616) (lf 1107986671322300472) (lf 95119098552453)) (node (lf 141300197744825) (lf 7822284274044454305838) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 138001057775664) (lf 1876163) (lf 1876163)) (node (lf 3457353) (lf 7305739396888977145876) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617434119) (lf 878288799225069596) (lf 8781587010278994346006) (lf 2617434119)) (node (lf 131403384971431) (lf 1008892084881047580) (lf 1153040265150922822) (lf 131403384971431)) (node (lf 53331750412361) (lf 12885819456) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413930401964) (lf 1098992668690514000) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5435957261) (lf 95668451000366) (lf 8707836070477622345764) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 9298113863140357341214) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 16844881932) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913385) (lf 972878680487821324) (lf 7986913385) (lf 7986913385))) (node (node (lf 1286299) (lf 138549404860528) (lf 1098979471933243440) (lf 1286299)) (node (lf 1548443) (lf 810742498443296812) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 1130531059885998102) (lf 6510321741) (lf 6510321741)) (node (lf 3326245) (lf 1071934784022282254) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120682653817520134) (lf 138548129792016) (lf 8707836081472738623544) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 9298167915131978907694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 138005084799024) (lf 7047258149) (lf 7047258149)) (node (lf 3490133) (lf 8707754996888236507156) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9664774276) (lf 85769423708188) (lf 9076870023447705403414) (lf 9664774276)) (node (lf 35737416622097) (lf 6346436652957855711262) (lf 9076770976141740277840) (lf 35737416622097)) (node (lf 15034097868) (lf 16912449608) (lf 15034097868) (lf 15034097868)) (node (lf 62129856913489) (lf 140754334580840) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3557007381) (lf 12215148598) (lf 1071947978161651750) (lf 3557007381)) (node (lf 101717107859607) (lf 94569274638376) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 747682759824424974) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 972891874627551244) (lf 2056435) (lf 2056435))) (node (node (lf 999886538786652302) (lf 85771570872336) (lf 140750776483888) (lf 999886538786652302)) (node (lf 4094074925) (lf 918828887218683948) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 936838890701586468) (lf 16980353229) (lf 16980353229)) (node (lf 3244337) (lf 8707908115977032499214) (lf 3244337) (lf 3244337))) (node (node (lf 57727649128487) (lf 6420223628153316507676) (lf 9076897063737167347768) (lf 57727649128487)) (node (lf 44535120453701) (lf 9298077846437966217268) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1130538758749208632) (lf 7047274567) (lf 7047274567)) (node (lf 3342691) (lf 9076861015148939018260) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1062931982679670806) (lf 1106053)) (node (lf 15772000427) (lf 7084360458003596869660) (lf 1071975465952673860) (lf 15772000427)) (node (lf 59928820162629) (lf 112162400469046) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161833) (lf 936857584546742342) (lf 7584161833) (lf 7584161833))) (node (node (lf 43432789811215) (lf 10603749406) (lf 1107975676205858852) (lf 43432789811215)) (node (lf 16308936883) (lf 7084360459103108497438) (lf 9003074076237361938520) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 917582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679221) (lf 140747017928716) (lf 7852679221) (lf 7852679221))) (node (node (lf 5838921751) (lf 112155421147203) (lf 8560181054193896308774) (lf 5838921751)) (node (lf 4362543159) (lf 918826688061177896) (lf 4362543159) (lf 4362543159)) (node (lf 14564376788) (lf 738675560972320788) (lf 14564376788) (lf 14564376788)) (node (lf 141304157438144) (lf 675618012652552206) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 319523) (lf 7527055287578597376016) (lf 140753326932016) (lf 319523)) (node (lf 4228309023) (lf 138550008840236) (lf 4228309023) (lf 4228309023)) (node (lf 141302345441489) (lf 1130517866820010022) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195205) (lf 9002749779680795328532) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 878296495001272336) (lf 1098960780235669526) (lf 2483134469)) (node (lf 129753983303844) (lf 8265006121918684200988) (lf 140753998102596) (lf 129753983303844)) (node (lf 129757137731789) (lf 105560633098304) (lf 129757137731789) (lf 129757137731789)) (node (lf 68727060930637) (lf 972891879123910736) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783705509597364358) (lf 918841537910636588) (lf 8560181053094384680996) (lf 783705509597364358)) (node (lf 134702591025331) (lf 9298023791147809767454) (lf 9076870070726705397868) (lf 134702591025331)) (node (lf 1761367) (lf 129752774959212) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 1098969576328445964) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825393685) (lf 1597518) (lf 9076861025044543668262) (lf 3825393685)) (node (lf 864792845495992488) (lf 11275206696) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827027) (lf 140754333892628) (lf 1827027) (lf 1827027)) (node (lf 3211535) (lf 972855590743572494) (lf 3211535) (lf 3211535))) (node (node (lf 99517413499013) (lf 918813493921644560) (lf 8560181064089500958776) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 11677532206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 138001997414448) (lf 1892547) (lf 1892547)) (node (lf 3457357) (lf 8781478922788425629716) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 878296495806578716) (lf 8560262110191096102934) (lf 1237127)) (node (lf 131403384938639) (lf 8265096193911231774748) (lf 9076843028238220197958) (lf 131403384938639)) (node (lf 53331750395977) (lf 13690830920) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929871) (lf 1130531064315183192) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13959831694) (lf 107214061568046) (lf 9003056033251550101540) (lf 13959831694)) (node (lf 1499191) (lf 123155906297886) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 138002668584972) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815033) (lf 108856349327372) (lf 7986815033) (lf 7986815033))) (node (node (lf 1286173) (lf 16912449603) (lf 114354578554928) (lf 1286173)) (node (lf 1564827) (lf 819749697698054188) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 140747891458070) (lf 8389369941) (lf 8389369941)) (node (lf 3309863) (lf 8560181040999756775438) (lf 3309863) (lf 3309863))) (node (node (lf 127005338443943) (lf 6641539521041959993372) (lf 1153040264211398712) (lf 127005338443943)) (node (lf 47834058006599) (lf 138550143057966) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 138001057873976) (lf 7852564517) (lf 7852564517)) (node (lf 3490135) (lf 8781587009179482718228) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11275468932) (lf 10940022812) (lf 6789149506826970382372) (lf 11275468932)) (node (lf 62125695672361) (lf 7527028273677414498334) (lf 9076843033735778336848) (lf 62125695672361)) (node (lf 123159329734800) (lf 13690847308) (lf 123159329734800) (lf 123159329734800)) (node (lf 62129722695729) (lf 1108015261108060268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516339626131) (lf 918841539252813888) (lf 7305739406784581795878) (lf 99516339626131)) (node (lf 135801968418967) (lf 783718699374067752) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 828747553117241358) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347516) (lf 1044953867785797644) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 253981) (lf 7084261372214724771856) (lf 1071971067906097200) (lf 253981)) (node (lf 8389107757) (lf 9298077842039919706156) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 1130531060825522212) (lf 6510338127) (lf 6510338127)) (node (lf 3506485) (lf 9076861011850404134926) (lf 3506485) (lf 3506485))) (node (node (lf 57728185999397) (lf 7527028272577902870556) (lf 972886377069330500) (lf 57728185999397)) (node (lf 57729796874311) (lf 8265096207105371308084) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 114359611818052) (lf 7986798663) (lf 7986798663)) (node (lf 3309929) (lf 1153052356423565332) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 828744799372115990) (lf 1597573)) (node (lf 59926403964965) (lf 7896017197248293535772) (lf 1062977062656868420) (lf 59926403964965)) (node (lf 59928551661581) (lf 117659958689846) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541542568) (lf 1044943975603830854) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81604190059559036492267526) (lf 810740302842593320) (lf 7674674287159932289060) (lf 81604190059559036492267526)) (node (lf 8929043885775664726162) (lf 9297969747952281223198) (lf 1153052360986968152) (lf 8929043885775664726162)) (node (lf 102762974726248130400518164) (lf 9298167936022699835476) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852433461) (lf 972859988789870604) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145171) (lf 112161125695564) (lf 7969930279830390702118) (lf 118209782145171)) (node (lf 4362543157) (lf 1134999473396187176) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 137998641790996) (lf 761931) (lf 761931)) (node (lf 3227907) (lf 9076473702282449567758) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 95667175669776) (lf 140753863868464) (lf 1466531)) (node (lf 12953575583) (lf 819750794525327406) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 1130533259983028262) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162439) (lf 828743699055116308) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 7969885235038023893014) (lf 4630814725)) (node (lf 1433647) (lf 1008892084880998428) (lf 8781587036667273412678) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 9298113881832055013440) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016382146554406048989228) (lf 1044949473161969744) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1187857) (lf 94568939651116) (lf 7969930278730879074340) (lf 1187857)) (node (lf 103916265447573) (lf 918821190637289502) (lf 1153056760375722092) (lf 103916265447573)) (node (lf 65426781003847) (lf 90170355646476) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 108856349163532) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155863) (lf 14227767363) (lf 1153056755678101542) (lf 5973155863)) (node (lf 105565532881064) (lf 783720898397323308) (lf 105565532881064) (lf 105565532881064)) (node (lf 1728715) (lf 137998776008726) (lf 1728715) (lf 1728715)) (node (lf 3359007) (lf 8707691943194918322190) (lf 3359007) (lf 3359007))) (node (node (lf 8412490009117514285188) (lf 112159850332176) (lf 7969930289725995352120) (lf 8412490009117514285188)) (node (lf 565315) (lf 954858784151945262) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 138003205521456) (lf 1925283) (lf 1925283)) (node (lf 3457359) (lf 972858889278619668) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 85766739353628) (lf 1153040261929697302) (lf 11208351879)) (node (lf 1071961176664260750) (lf 8265105201110486532124) (lf 9076861042636729712710) (lf 1071961176664260750)) (node (lf 62128917192777) (lf 116555749425224) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407344877742) (lf 1062977065811017832) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 918833290969448500) (lf 1153052357497307172) (lf 12013707411)) (node (lf 65424633258023) (lf 6420241649148895789096) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976533143) (lf 129752774836236) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852466233) (lf 129749620391948) (lf 7852466233) (lf 7852466233))) (node (node (lf 103364630364308) (lf 6346382602065745772560) (lf 130849266237488) (lf 103364630364308)) (node (lf 2056371) (lf 7822284272944942678060) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 90170355744804) (lf 8389369885) (lf 8389369885)) (node (lf 3506477) (lf 7969930266636251168782) (lf 3506477) (lf 3506477))) (node (node (lf 8486285992611741450374) (lf 711654508266242076) (lf 9076843020541638803512) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 8265006135112823734324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 1130517868027969592) (lf 15638241445) (lf 15638241445)) (node (lf 3490139) (lf 8707836061681529323540) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13624270987) (lf 774708756708950046) (lf 8781397866791225835556) (lf 13624270987)) (node (lf 62126769446953) (lf 92369580261406) (lf 9076861048134287851600) (lf 62126769446953)) (node (lf 16309199059) (lf 1008918474234003532) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488510795824) (lf 1130538762373087342) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117108525670533) (lf 107215269527616) (lf 8707691956389057855526) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 810740296735686696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729175) (lf 891797947900542990) (lf 729175) (lf 729175)) (node (lf 141304224719085) (lf 1108004263508508684) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 253969) (lf 6420223621556246741008) (lf 1044953867785797680) (lf 253969)) (node (lf 12953559197) (lf 11543363628) (lf 12953559197) (lf 12953559197)) (node (lf 6375989279) (lf 1130534359360454692) (lf 6375989279) (lf 6375989279)) (node (lf 3359035) (lf 675621312529612820) (lf 3359035) (lf 3359035))) (node (node (lf 12416524455) (lf 92369446043676) (lf 1098987168514752580) (lf 12416524455)) (node (lf 57730333745221) (lf 123157382692916) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 127553751547972) (lf 16577798375) (lf 16577798375)) (node (lf 3342703) (lf 7674584207470803320854) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 8781478923887937257494) (lf 1597575)) (node (lf 59926672416781) (lf 7896026204447548293148) (lf 140753058463812) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 105560633049152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638233256) (lf 1071965573368102982) (lf 15638233256) (lf 15638233256))) (node (node (lf 96216999387275) (lf 783720904101576748) (lf 1153022670682914852) (lf 96216999387275)) (node (lf 64325255864357) (lf 819742001116659742) (lf 9003074085033454960744) (lf 64325255864357)) (node (lf 121510599237781) (lf 123159664394326) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706483601589) (lf 828752495148040204) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782145159) (lf 1135019264605519939) (lf 9002947947960004640806) (lf 118209782145159)) (node (lf 4362543145) (lf 92366493564968) (lf 4362543145) (lf 4362543145)) (node (lf 1007699) (lf 1130512368053829652) (lf 1007699) (lf 1007699)) (node (lf 3482023) (lf 1153011674090078222) (lf 3482023) (lf 3482023))) (node (node (lf 88255274378863047984037892) (lf 9297969740255699828752) (lf 1044936275599589432) (lf 88255274378863047984037892)) (node (lf 864796144030826654) (lf 100067235512366) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 106994141370981130044981282) (lf 1130538757541249062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342663) (lf 1062930883168043028) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 963877532305375248) (lf 1153030366324899862) (lf 1105927)) (node (lf 61026049777679) (lf 7822338307344378200092) (lf 8560262136579375169606) (lf 61026049777679)) (node (lf 44535523156041) (lf 1008911877164236864) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 1062963871671484496) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3288473615) (lf 11544059948) (lf 9002947946860493013028) (lf 3288473615)) (node (lf 103915996881045) (lf 112160789856286) (lf 103915996881045) (lf 103915996881045)) (node (lf 103366625961301253300994070) (lf 10402267148) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805928128694) (lf 130849266073612) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1261056277933637652) (lf 1135030262339436640) (lf 972878680487821360) (lf 1261056277933637652)) (node (lf 94905178124558540946620442) (lf 9297942734051098345516) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 137998776172566) (lf 1663131) (lf 1663131)) (node (lf 3178789) (lf 936826793187901454) (lf 3178789) (lf 3178789))) (node (node (lf 30239724216359) (lf 116557896908816) (lf 9002947957855609290808) (lf 30239724216359)) (node (lf 1630403) (lf 954858786031042606) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 138004547862576) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 140747421024276) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13356032135) (lf 107212853329948) (lf 9076843001849941131286) (lf 13356032135)) (node (lf 26941189365777) (lf 123155772080156) (lf 8560262142076933308496) (lf 26941189365777)) (node (lf 101553901350691461298487312) (lf 123152819290184) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407344877742) (lf 1099005862830047336) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161436819) (lf 98966986162228) (lf 891803990382477350) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 7822194198753371848744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 135250333057036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338057388088) (lf 1044943972181000204) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1302559) (lf 702640711539064848) (lf 972886377069330480) (lf 1302559)) (node (lf 9224227824150015983770) (lf 918828887084433452) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 891802896575283236) (lf 15101304989) (lf 15101304989)) (node (lf 3506479) (lf 8560262105793049591822) (lf 3506479) (lf 3506479))) (node (node (lf 26940786663461) (lf 711654510547943452) (lf 9076861034940148318264) (lf 26940786663461)) (node (lf 117661100425350) (lf 1135006070465953844) (lf 117661100425350) (lf 117661100425350)) (node (lf 1099008067021611172) (lf 1130533261190987832) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3440993) (lf 8781695095570539806740) (lf 3440993) (lf 3440993)))) (node (node (node (lf 42334217805837) (lf 878307491057238046) (lf 90164517273636) (lf 42334217805837)) (node (lf 91882494649641645491191848) (lf 8264916051025648255006) (lf 1153052360450097232) (lf 91882494649641645491191848)) (node (lf 16309182611) (lf 13691125836) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 140754334679156) (lf 16577896691) (lf 16577896691))) (node (node (lf 954848892909928580) (lf 112155286896707) (lf 891803990382641190) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 98967321215016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 1044920335231418382) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131228) (lf 140753058463756) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 237585) (lf 7084324422609508073488) (lf 1062977062656868400) (lf 237585)) (node (lf 16980091061) (lf 963864885774172204) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 137999849750566) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 8559964871516177481748) (lf 3506491) (lf 3506491))) (node (node (lf 128105521160357) (lf 8264916049926136627228) (lf 1044949469739221060) (lf 128105521160357)) (node (lf 1663051) (lf 864791188845625398) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 130852286480452) (lf 16040911047) (lf 16040911047)) (node (lf 3457393) (lf 6789149499130388987926) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90117) (lf 3408249) (lf 936831191234248726) (lf 90117)) (node (lf 3154485291) (lf 8264925057125391384604) (lf 140751447654468) (lf 3154485291)) (node (lf 1053954476615417994) (lf 105565330604086) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9076870068535266164902) (lf 17181139012) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136398098436) (lf 1134996726899245086) (lf 1062939679261065252) (lf 81000834017453136398098436)) (node (lf 3691421747) (lf 783713201815928862) (lf 9076843038133824847960) (lf 3691421747)) (node (lf 48933972254741) (lf 1135030259721961550) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 972855590743293964) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 1335368) (lf 140748628983846) (lf 1237015)) (node (lf 3825655861) (lf 7822284270745919422504) (lf 3825655861) (lf 3825655861)) (node (lf 729161) (lf 1130538755930636302) (lf 729161) (lf 729161)) (node (lf 17249042656) (lf 140753461166092) (lf 17249042656) (lf 17249042656))) (node (node (lf 794641) (lf 94567664025616) (lf 1071986461069115440) (lf 794641)) (node (lf 4362592311) (lf 123156845821996) (lf 4362592311) (lf 4362592311)) (node (lf 123709890961617) (lf 891803996086911014) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473729) (lf 7674584206371291693076) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 878288798419763216) (lf 972859988790247446) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 864776895597117468) (lf 1099009158747635780) (lf 130304812884133)) (node (lf 120960239378634) (lf 112163071557696) (lf 120960239378634) (lf 120960239378634)) (node (lf 15772246187) (lf 140750777180230) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911367) (lf 878307491996762156) (lf 140748494766116) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 7896071241543333707806) (lf 1153055660595642472) (lf 93091568025198314593222676)) (node (lf 1098997070630109332) (lf 15033303136) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1135041812513980628) (lf 1044925280483049484) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 963870386419851398) (lf 13087146062) (lf 8707908129171172032550) (lf 963870386419851398)) (node (lf 106115288719529) (lf 1008898683024703528) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810635) (lf 1071941933398343700) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 78069889368078) (lf 3244301) (lf 3244301))) (node (node (lf 125905692598437) (lf 864770298527350800) (lf 140749836943416) (lf 125905692598437)) (node (lf 141300197728441) (lf 8265006131814288850990) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 10402431024) (lf 1876131) (lf 1876131)) (node (lf 3375437) (lf 7674674278363839266836) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764917767) (lf 878294296783290396) (lf 9002947939163911618582) (lf 4764917767)) (node (lf 131403384971407) (lf 85769423798300) (lf 8707908146763358076998) (lf 131403384971407)) (node (lf 62127843434569) (lf 138551351017536) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298226494919463764140) (lf 1107999867945271376) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44533509398541) (lf 107214061289518) (lf 1153040262869221412) (lf 44533509398541)) (node (lf 9002839869819446395028) (lf 116558836432926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 108862053597196) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913369) (lf 1062950674377408524) (lf 7986913369) (lf 7986913369))) (node (node (lf 1302683) (lf 1335408) (lf 1107986671322202160) (lf 1302683)) (node (lf 2056381) (lf 9297969755648862617644) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 1062934734277804054) (lf 8389402717) (lf 8389402717)) (node (lf 3162407) (lf 140747018371086) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952352403462) (lf 6198817663272125448220) (lf 8781623057767711047736) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 123156980039726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 138005219033136) (lf 7315693637) (lf 7315693637)) (node (lf 3359063) (lf 1153030366190682132) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92368641507460) (lf 107212853608476) (lf 1153052356557783062) (lf 92368641507460)) (node (lf 62126769446959) (lf 6420223629252828135454) (lf 8707908152260916215888) (lf 62126769446959)) (node (lf 14027423888) (lf 1008918473160114252) (lf 14027423888) (lf 14027423888)) (node (lf 62129856913457) (lf 1071986464089030764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704491029) (lf 13087719478) (lf 1107976775717486630) (lf 5704491029)) (node (lf 135802102669479) (lf 6715398561528040243240) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 1130494775464869902) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 1044949469739221004) (lf 2056427) (lf 2056427))) (node (node (lf 999903581552459926) (lf 6346391609265000529936) (lf 972891874627551280) (lf 999903581552459926)) (node (lf 4094074909) (lf 7822338316140471222316) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 1130517866685792292) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 8781695092272004923406) (lf 3375413) (lf 3375413))) (node (node (lf 57728185999399) (lf 6641584557038233780252) (lf 1153055657374416952) (lf 57728185999399)) (node (lf 48933166964805) (lf 112162266251316) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 140754334187576) (lf 7047274535) (lf 7047274535)) (node (lf 3178857) (lf 1153051256911921172) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1071939182068629526) (lf 1138821)) (node (lf 11745452171) (lf 810733699665920028) (lf 1098997064119550020) (lf 11745452171)) (node (lf 44535388872717) (lf 12214452278) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047028777) (lf 1130517868967493702) (lf 7047028777) (lf 7047028777))) (node (node (lf 43433863553039) (lf 774711505823563816) (lf 140748494602276) (lf 43433863553039)) (node (lf 12282388627) (lf 7822230222052832739358) (lf 9076861052532334362712) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 16912449614) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566549) (lf 1062930883167813644) (lf 8389566549) (lf 8389566549))) (node (node (lf 47832447049751) (lf 954875276826345539) (lf 8707755006783841157158) (lf 47832447049751)) (node (lf 3825655849) (lf 92364211814440) (lf 3825655849) (lf 3825655849)) (node (lf 15034163414) (lf 747682760227078164) (lf 15034163414) (lf 15034163414)) (node (lf 17248813248) (lf 7305586271203111387150) (lf 17248813248) (lf 17248813248))) (node (node (lf 1351843) (lf 783705505234534416) (lf 1099009158747635760) (lf 1351843)) (node (lf 4228243487) (lf 8264952088618760306734) (lf 4228243487) (lf 4228243487)) (node (lf 9445746397716005191888) (lf 1044926383417786406) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227973) (lf 6789149498030877360148) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 783715955024183312) (lf 1107967979624628246) (lf 4630618117)) (node (lf 129754989961386) (lf 864776897878818844) (lf 7969930297422576746566) (lf 129754989961386)) (node (lf 61028331806791) (lf 12885540928) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727060930605) (lf 972891876976427088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783713206245908618) (lf 94568939372588) (lf 8707755005684329529380) (lf 783713206245908618)) (node (lf 99517816152213) (lf 105563719991326) (lf 1153052362329145452) (lf 99517816152213)) (node (lf 65426915254343) (lf 85221680726028) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298262528114529304756) (lf 140748628738060) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5972877333) (lf 116561319690324) (lf 1153051258119880742) (lf 5972877333)) (node (lf 105565532897460) (lf 138549740404776) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 738675561106538518) (lf 1827019) (lf 1827019)) (node (lf 3244303) (lf 1044913185855242254) (lf 3244303) (lf 3244303))) (node (node (lf 125906229436549) (lf 954842291477479440) (lf 8707755016679445807160) (lf 125906229436549)) (node (lf 140750441922748) (lf 7822338317239982850094) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 114359611818032) (lf 1892515) (lf 1892515)) (node (lf 3490125) (lf 1153022669609173012) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 878297595318222876) (lf 8707836062781040951318) (lf 1368199)) (node (lf 855780147877691534) (lf 954848890426392604) (lf 1153049061244076102) (lf 855780147877691534)) (node (lf 62127843418185) (lf 7516831816) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856700463) (lf 1130534362850115672) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1204243) (lf 11678277678) (lf 8781713118765142343716) (lf 1204243)) (node (lf 31339772698647) (lf 1134993975838375966) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 118757658394636) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986683961) (lf 114354578554892) (lf 7986683961) (lf 7986683961))) (node (node (lf 1946329101) (lf 16913031292) (lf 118753161936944) (lf 1946329101)) (node (lf 2056383) (lf 100067101294636) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 140754333909014) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 8707754993589701623822) (lf 3326247) (lf 3326247))) (node (node (lf 100617059360903) (lf 7084261378811794538524) (lf 8707908139066776682552) (lf 100617059360903)) (node (lf 56630151028807) (lf 7084369478396991160372) (lf 56630151028807) (lf 56630151028807)) (node (lf 6778560549) (lf 891813891691561016) (lf 6778560549) (lf 6778560549)) (node (lf 3359067) (lf 9002947938064399990804) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 10469531676) (lf 7674593222366639472676) (lf 1138699)) (node (lf 35737416605713) (lf 7822176178857304195102) (lf 1153049061915164752) (lf 35737416605713)) (node (lf 1728595) (lf 954875278705459276) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 1130538762238869612) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108525670547) (lf 107215269249088) (lf 7674674288259443916838) (lf 117108525670547)) (node (lf 105015642742935) (lf 8264925063722461151272) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 1130504671069667342) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675216444) (lf 1062968266563715084) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2080612369) (lf 711647911196475408) (lf 1098992666072973360) (lf 2080612369)) (node (lf 8389107741) (lf 112161729380396) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 1062939682415673380) (lf 6510338079) (lf 6510338079)) (node (lf 3359031) (lf 1153051256509267982) (lf 3359031) (lf 3359031))) (node (node (lf 57728186064937) (lf 7822176177757792567324) (lf 1044943972181000260) (lf 57728186064937)) (node (lf 57730333745223) (lf 116560312827956) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 138002668585028) (lf 7986798631) (lf 7986798631)) (node (lf 3342697) (lf 1153055654958497812) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 7674674279463350894614) (lf 1138823)) (node (lf 33538393350181) (lf 8264952078723155656732) (lf 1071984262045827140) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 123157516910646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541542568) (lf 1130531063107223622) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81605370723237347941498886) (lf 107213658587176) (lf 8560118002699601379364) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 98966650126366) (lf 9076897081329353392216) (lf 1482805)) (node (lf 134704738771155) (lf 123159530176596) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329169461) (lf 1044917583901540364) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488007) (lf 112157702848579) (lf 8560226090190170095654) (lf 100615985488007)) (node (lf 3825639465) (lf 11274879016) (lf 3825639465) (lf 3825639465)) (node (lf 761883) (lf 85222083821588) (lf 761883) (lf 761883)) (node (lf 3293443) (lf 6125057700878335901710) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 810727102596153360) (lf 891813885987291192) (lf 1351717)) (node (lf 12819292335) (lf 819750794927980590) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564909264) (lf 1071947981182058534) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211591) (lf 936830091722620948) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1220741) (lf 918841536031588368) (lf 8560181045397803286550) (lf 1220741)) (node (lf 26941189316623) (lf 85769423749148) (lf 9002947965552190685254) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 116561118134336) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639725) (lf 1044949471014486096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140973581) (lf 107213927350316) (lf 8560226089090658467876) (lf 1140973581)) (node (lf 101716973625493) (lf 7896125284738862252062) (lf 1153055660998295662) (lf 101716973625493)) (node (lf 65427317907527) (lf 137999715434508) (lf 65427317907527) (lf 65427317907527)) (node (lf 135805189939383) (lf 114354578391052) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 466965) (lf 14228676692) (lf 101159633616944) (lf 466965)) (node (lf 499739) (lf 7895990184446622285868) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 828747553654112278) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 9002839848374808018958) (lf 3440927) (lf 3440927))) (node (node (lf 8412526037914533249156) (lf 1134986279256702992) (lf 8560226100085774745656) (lf 8412526037914533249156)) (node (lf 581699) (lf 963865983540903982) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 127553751547952) (lf 1990851) (lf 1990851)) (node (lf 3490127) (lf 1044916484390289428) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355835527) (lf 918820090991370268) (lf 8707908120375079010326) (lf 13355835527)) (node (lf 1071961176664227982) (lf 963856089681149980) (lf 1153051260267364422) (lf 1071961176664227982)) (node (lf 62127843385361) (lf 1135023662652096584) (lf 62127843385361) (lf 62127843385361)) (node (lf 131407344877742) (lf 1130533264412213352) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 98966985883700) (lf 1153055656032239652) (lf 14161191059)) (node (lf 65424633159703) (lf 774711499716657192) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 130852286480396) (lf 135804116066455) (lf 135804116066455)) (node (lf 7047159865) (lf 17180426252) (lf 7047159865) (lf 7047159865))) (node (node (lf 120956816408724) (lf 6420169578360718196752) (lf 134148203774000) (lf 120956816408724)) (node (lf 1400987) (lf 8265006130714777223212) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 137999715532836) (lf 15101305045) (lf 15101305045)) (node (lf 3359023) (lf 8560226076996030562318) (lf 3359023) (lf 3359023))) (node (node (lf 8486322021408760414342) (lf 7822131141761518780444) (lf 1153049060304551992) (lf 8486322021408760414342)) (node (lf 98531217821735768159698950) (lf 9298023803242437673012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443613413) (lf 1130522266074546232) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 8781623037976501747732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624500363) (lf 878296495940796446) (lf 9002758795676143108132) (lf 13624500363)) (node (lf 62125695639569) (lf 6420241643651337650206) (lf 1153051260938453072) (lf 62125695639569)) (node (lf 14295916691) (lf 9298167931624653324364) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488242360368) (lf 140754334629998) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117110136348821) (lf 1135012670153392192) (lf 9002839861568947552294) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 7822230227550390878248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 1130512367651176462) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719069) (lf 1062977062656868364) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 532511) (lf 92368640737296) (lf 1062968266563715120) (lf 532511)) (node (lf 16980123837) (lf 954857686519414828) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 1130538757407031332) (lf 15101321431) (lf 15101321431)) (node (lf 3391803) (lf 7305586274501646270484) (lf 3391803) (lf 3391803))) (node (node (lf 128105521160359) (lf 6420241642551826022428) (lf 1107994367903711300) (lf 128105521160359)) (node (lf 57730333810761) (lf 1135006070466281524) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 138004279394372) (lf 15638257863) (lf 15638257863)) (node (lf 3375473) (lf 8560027923010472411158) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 9076626829067826954262) (lf 1204363)) (node (lf 59926403915789) (lf 819740901605031964) (lf 1071986461069115460) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 12885491776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 1130534361642156102) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 878297596391964716) (lf 891802890871013412) (lf 87420906365063)) (node (lf 64325255864341) (lf 100066161770526) (lf 9076861061328427384936) (lf 64325255864341)) (node (lf 134704738771093) (lf 1135024762163953750) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461525) (lf 90164517175308) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 819742003734659206) (lf 13691543628) (lf 8560262118987189125158) (lf 819742003734659206)) (node (lf 532537) (lf 11274928168) (lf 532537) (lf 532537)) (node (lf 679963) (lf 936833944576983060) (lf 679963) (lf 679963)) (node (lf 3514795) (lf 747675608032788494) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 98965710602256) (lf 1062950674377506872) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 864786790799114286) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 140754334040102) (lf 1892581) (lf 1892581)) (node (lf 3375433) (lf 1098959680723877908) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1543626759) (lf 107212048302096) (lf 7969930271034297679894) (lf 1543626759)) (node (lf 91277957943850287122169894) (lf 918820093407363100) (lf 8707836089169320017990) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 9298167925027583557696) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930598604) (lf 1130533262801600592) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5435957263) (lf 11543273516) (lf 9076734923155465437220) (lf 5435957263)) (node (lf 134702322458773) (lf 963857187447881758) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 16844718092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 134148203610124) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269787) (lf 15033720928) (lf 1044936275599491120) (lf 1269787)) (node (lf 1564861) (lf 95669054717996) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 891797948437413910) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195173) (lf 972855590743736334) (lf 3195173) (lf 3195173))) (node (node (lf 88858040197222780681601030) (lf 117657408552976) (lf 9076734934150581715000) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 116559910174766) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 130852286480432) (lf 7315726437) (lf 7315726437)) (node (lf 3391829) (lf 7674737328758622568468) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11342585991) (lf 954848888547205148) (lf 1153049058022850582) (lf 11342585991)) (node (lf 62125695688749) (lf 1134992876326748188) (lf 8707836094666878156880) (lf 62125695688749)) (node (lf 101553901350691461298454544) (lf 15033172040) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856946281) (lf 1130537662458789992) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 1135006073083625524) (lf 936839987327270950) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 8264916056523206393896) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 17181925388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693417238545760312) (lf 1062958370958917644) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 2080563215) (lf 702640711941718032) (lf 1044943972181000240) (lf 2080563215)) (node (lf 1548349) (lf 954857684640268332) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1130512369127571492) (lf 14832804045) (lf 14832804045)) (node (lf 3522863) (lf 8707836058382994440206) (lf 3522863) (lf 3522863))) (node (node (lf 31338833174565) (lf 9297870667660967264284) (lf 1153051259327840312) (lf 31338833174565)) (node (lf 126457193447558) (lf 12080185396) (lf 126457193447558) (lf 126457193447558)) (node (lf 1892455) (lf 1071957876786708536) (lf 1892455) (lf 1892455)) (node (lf 3473761) (lf 9003056024455457079316) (lf 3473761) (lf 3473761)))) (node (node (node (lf 80999653353768227677749252) (lf 918821190502735902) (lf 891802890870849572) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 774706004842872862) (lf 1153055658985029712) (lf 91882494582086001678942224)) (node (lf 8929188018558074372242) (lf 138552156323916) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 140754334695542) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087519248530) (lf 112163272884296) (lf 936839987327434790) (lf 954862087519248530)) (node (lf 9076653868811560468630) (lf 7084369471799921393704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729173) (lf 1130531059349127182) (lf 729173) (lf 729173)) (node (lf 9445872513900345000124) (lf 1071986461069115404) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 532509) (lf 774698305577123856) (lf 1071984262045827120) (lf 532509)) (node (lf 12684992669) (lf 9298122878036193493036) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517712) (lf 828753601303609382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 8707538824106122330132) (lf 3522875) (lf 3522875))) (node (node (lf 15637749925) (lf 774704905331245084) (lf 1062963868517138500) (lf 15637749925)) (node (lf 5302231115) (lf 864791189248278582) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 138004682096708) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 8560036930209727168534) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 972859988790083606) (lf 90119)) (node (lf 11745468587) (lf 783712104586002460) (lf 1044953867785797700) (lf 11745468587)) (node (lf 1679437) (lf 12214403126) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 17180876868) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 1134993975838007326) (lf 1071946878650023972) (lf 1171471)) (node (lf 12282405043) (lf 783713204097630238) (lf 1153049062452035672) (lf 12282405043)) (node (lf 51132995510293) (lf 15033172046) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 1071934784021839884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 589891) (lf 7674737338654227218470) (lf 3691241495)) (node (lf 35737953558569) (lf 8265006128515753967656) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509781) (lf 140754333843470) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249042624) (lf 140753863868428) (lf 17249042624) (lf 17249042624))) (node (node (lf 794689) (lf 7084333429808762830864) (lf 1099008059235991600) (lf 794689)) (node (lf 4362592303) (lf 1135001672419770412) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474265) (lf 1130512369261789222) (lf 141302345474265) (lf 141302345474265)) (node (lf 3547567) (lf 8560027921910960783380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 756694357259911184) (lf 1044917583901917206) (lf 1089541)) (node (lf 103365704237220) (lf 7822284264148849655836) (lf 140753461166148) (lf 103365704237220)) (node (lf 129756332400842) (lf 954868679756595264) (lf 129756332400842) (lf 129756332400842)) (node (lf 9224444023324234301610) (lf 140754334302278) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6420178585566483398790) (lf 107213927022636) (lf 7674737337554715590692) (lf 6420178585566483398790)) (node (lf 101716973740197) (lf 8265006123018195828766) (lf 1153056760107286632) (lf 101716973740197)) (node (lf 1098999269653364884) (lf 138553498501216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513980596) (lf 1098968476816801804) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026205551422750854) (lf 138551552344142) (lf 8781695105466144456742) (lf 7896026205551422750854)) (node (lf 106115288703145) (lf 123156577386536) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 1098963531162615828) (lf 2056413) (lf 2056413)) (node (lf 3293453) (lf 891790796242944014) (lf 3293453) (lf 3293453))) (node (node (lf 99517145063557) (lf 864770300809052176) (lf 7674737348549831868472) (lf 99517145063557)) (node (lf 106115624304824) (lf 864786793483468846) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 16844881968) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 8560117993903508357140) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4765048839) (lf 774708756574732316) (lf 9076734915458884042774) (lf 4765048839)) (node (lf 105015105872015) (lf 10469621788) (lf 8781695123058330501190) (lf 105015105872015)) (node (lf 44535523123217) (lf 112155421147208) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135037413527748780) (lf 1130538760359821392) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5436219409) (lf 954870335063883822) (lf 8707908128071660404772) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 117658348077086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 138001997414412) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913337) (lf 1107986671322202124) (lf 7986913337) (lf 7986913337))) (node (node (lf 1269907) (lf 917571) (lf 140749836845104) (lf 1269907)) (node (lf 1564851) (lf 98967589650476) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 1071941933532561430) (lf 6510321693) (lf 6510321693)) (node (lf 3211559) (lf 7674737325460087685134) (lf 3211559) (lf 3211559))) (node (node (lf 100617059377319) (lf 6346391615862070296604) (lf 9002983986652628320312) (lf 100617059377319)) (node (lf 97926681115943859833552900) (lf 1135002771931398190) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 17181925424) (lf 7315693605) (lf 7315693605)) (node (lf 3408215) (lf 8560226080294565445652) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11275387012) (lf 1134996726765027356) (lf 1153056754604359702) (lf 11275387012)) (node (lf 62125695688721) (lf 6715371534432717832222) (lf 8781695128555888640080) (lf 62125695688721)) (node (lf 123159329734800) (lf 112157702864972) (lf 123159329734800) (lf 123159329734800)) (node (lf 62129856716849) (lf 1130534364192292972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704687637) (lf 107215269199936) (lf 140748628820006) (lf 5704687637)) (node (lf 135802102669463) (lf 783718698971414568) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 85221681004558) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1062963868517138444) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459918) (lf 6420178585559972954128) (lf 1044949469739221040) (lf 999903581552459918)) (node (lf 8389107765) (lf 7896125292435443646508) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 972867689868099620) (lf 16980353181) (lf 16980353181)) (node (lf 3391797) (lf 1153049057485979662) (lf 3391797) (lf 3391797))) (node (node (lf 31339370061861) (lf 7084306414808068325404) (lf 1153056756886061112) (lf 31339370061861)) (node (lf 57729259987013) (lf 12080234548) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 108862053597252) (lf 7449927751) (lf 7449927751)) (node (lf 3211625) (lf 9003083046053221351444) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1107967979624464406) (lf 1204357)) (node (lf 15772016811) (lf 7527082315773431414812) (lf 1108004263508508740) (lf 15772016811)) (node (lf 59928820162573) (lf 8265096208204882935862) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 972886381565771846) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43433863536651) (lf 878296496611885096) (lf 828752495953510436) (lf 43433863536651)) (node (lf 16308953267) (lf 8264952079822667284510) (lf 1153051261475323992) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 963886876006727764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566517) (lf 1098959680723648524) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985488019) (lf 954875284275494988) (lf 9002902911963730853926) (lf 100615985488019)) (node (lf 466999) (lf 963862685005971496) (lf 466999) (lf 466999)) (node (lf 15034163412) (lf 1130494775867523092) (lf 15034163412) (lf 15034163412)) (node (lf 141304157438144) (lf 7969669057857863204878) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1368227) (lf 783705507516235792) (lf 1108016358136594480) (lf 1368227)) (node (lf 12953575607) (lf 98967723868206) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976714764496) (lf 1130531060959739942) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293509) (lf 8560036929110215540756) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 878297594512916496) (lf 140747555242006) (lf 2483200005)) (node (lf 1062952877763674276) (lf 105563585773596) (lf 8560226107782356140102) (lf 1062952877763674276)) (node (lf 44535523106831) (lf 8265096213702441074752) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722466349) (lf 1130522267685158992) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908614) (lf 107213927071788) (lf 9002902910864219226148) (lf 783713206245908614)) (node (lf 134702322573461) (lf 86868935376926) (lf 9076897092324469669996) (lf 134702322573461)) (node (lf 48934106488855) (lf 85222083428364) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 101158828245004) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 466967) (lf 1135023665269669972) (lf 1153052357631524902) (lf 466967)) (node (lf 101717040857256) (lf 7084333445201925619756) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056415) (lf 747682760361295894) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 140747018207246) (lf 3424537) (lf 3424537))) (node (node (lf 6641602578041397330052) (lf 963849490866438160) (lf 8781541992974418231352) (lf 6641602578041397330052)) (node (lf 140750441922744) (lf 918829989012013102) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 138002668585008) (lf 1990891) (lf 1990891)) (node (lf 3359055) (lf 891794094777991188) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1630343) (lf 810737553593761820) (lf 8781623039076013375510) (lf 1630343)) (node (lf 1071961176664260774) (lf 9298113862040845713436) (lf 8781713137456840015942) (lf 1071961176664260774)) (node (lf 44535388905489) (lf 639048) (lf 44535388905489) (lf 44535388905489)) (node (lf 110620845065368920025317422) (lf 1130538760896692312) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 864790095440904244) (lf 9076861023945032040484) (lf 1543675923)) (node (lf 65424767508519) (lf 10604118046) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 127553751547916) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852597337) (lf 118753161936908) (lf 7852597337) (lf 7852597337))) (node (node (lf 6241361941) (lf 5829873768000938803216) (lf 127550328700976) (lf 6241361941)) (node (lf 1466539) (lf 7527136367765052981292) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 747687708499165220) (lf 8389369933) (lf 8389369933)) (node (lf 3391789) (lf 9076689875064563744782) (lf 3391789) (lf 3391789))) (node (node (lf 127005875364007) (lf 711654507863588892) (lf 8781695115361749106744) (lf 127005875364007)) (node (lf 56630687948871) (lf 8264961099116549947444) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906709733) (lf 1130512370469748792) (lf 15906709733) (lf 15906709733)) (node (lf 3391835) (lf 1153035863748902932) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006739467) (lf 13087506460) (lf 7969741127546529169444) (lf 1006739467)) (node (lf 62126769446957) (lf 8264898036627138740254) (lf 8781713142954398154832) (lf 62126769446957)) (node (lf 5839167571) (lf 116561923440716) (lf 5839167571) (lf 5839167571)) (node (lf 62129454063665) (lf 140754334613612) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283283) (lf 963877535526600768) (lf 7969822193439333613606) (lf 117110136283283)) (node (lf 135802505322647) (lf 95668786282536) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401673) (lf 85221681168398) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050138345532) (lf 1071975465952673804) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 4362330141) (lf 711647913478176784) (lf 1107999865461932080) (lf 4362330141)) (node (lf 12953559221) (lf 94565516820524) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 1130533259848810532) (lf 6376054863) (lf 6376054863)) (node (lf 3408183) (lf 1153052356020912142) (lf 3408183) (lf 3408183))) (node (node (lf 11342766245) (lf 8264898035527627112476) (lf 1062958370958917700) (lf 11342766245)) (node (lf 48933703852101) (lf 117659824472116) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 118757658394692) (lf 6912794663) (lf 6912794663)) (node (lf 3244397) (lf 738672805482364950) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 7969822184643240591382) (lf 1204359)) (node (lf 26941055082509) (lf 9297969746852769595420) (lf 1099005860212703300) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 1135007169977909302) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542568) (lf 1062958374113345606) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81605370723245044590043142) (lf 107213658636328) (lf 8707691955289546227748) (lf 81605370723245044590043142)) (node (lf 64324987412517) (lf 7084369466302363254814) (lf 1153056759033544792) (lf 64324987412517)) (node (lf 119311307530389) (lf 1135023662652325972) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576213) (lf 1107967979624251404) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171532423) (lf 112163273179212) (lf 8707800042780114944038) (lf 118208171532423)) (node (lf 3825639465) (lf 9298077839840896450600) (lf 3825639465) (lf 3825639465)) (node (lf 778323) (lf 137998641954836) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 7674584203072756809742) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 7527082309176361648144) (lf 936849882932084792) (lf 29140078370853)) (node (lf 12819292319) (lf 7896026214343152943150) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214430691536) (lf 1130534359494672422) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227975) (lf 972858889278455828) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1351813) (lf 107212048023568) (lf 8707754997987748134934) (lf 1351813)) (node (lf 61026184060967) (lf 10469572636) (lf 9076734941847163109446) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 963875880890449984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307900154029) (lf 1130531063778312272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854093) (lf 1135001675037114412) (lf 8707800041680603316260) (lf 26939175854093)) (node (lf 134702591025317) (lf 918821192918990878) (lf 1153056760509939822) (lf 134702591025317)) (node (lf 65426780905495) (lf 91269867290636) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259798) (lf 118753161773068) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 729109) (lf 14362001475) (lf 891813885987192880) (lf 729109)) (node (lf 516147) (lf 8264925065921484406828) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 828744803063103510) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 1153022669206519822) (lf 3473695) (lf 3473695))) (node (node (lf 8412526040113556504708) (lf 9664315408) (lf 8707800052675719594040) (lf 8412526040113556504708)) (node (lf 614467) (lf 11677581358) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 138004279394352) (lf 1990819) (lf 1990819)) (node (lf 3539279) (lf 1062930883168206868) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208417415) (lf 918841536836894748) (lf 8781695096670051434518) (lf 11208417415)) (node (lf 26941189365801) (lf 117658213859356) (lf 1153052359779008582) (lf 26941189365801)) (node (lf 101553310987325458780586000) (lf 117655261069384) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040935598) (lf 1071984265065775208) (lf 16040935598) (lf 16040935598))) (node (node (lf 12013723795) (lf 954862087988478004) (lf 828753594659766310) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 7527046293573482151976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 138004682096652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862825528) (lf 936857579513495564) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 990895282651873428) (lf 6641530507245635469328) (lf 17180426288) (lf 990895282651873428)) (node (lf 2056363) (lf 864785693971841068) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 90170355908644) (lf 15101305037) (lf 15101305037)) (node (lf 3408175) (lf 8707800029585975410702) (lf 3408175) (lf 3408175))) (node (node (lf 8486322024707295297670) (lf 7895918118056491204636) (lf 8781713129760258621496) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 105565196386356) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 1044936279022436408) (lf 15906676901) (lf 15906676901)) (node (lf 3375457) (lf 9002983966861419020308) (lf 3375457) (lf 3375457)))) (node (node (node (lf 909820593553129611) (lf 878297595452440606) (lf 1153012775078117412) (lf 909820593553129611)) (node (lf 62126769446929) (lf 7084324430306089467934) (lf 9003083079038570184784) (lf 62126769446929)) (node (lf 16309215443) (lf 123158993305676) (lf 16309215443) (lf 16309215443)) (node (lf 13577312604388730732592) (lf 1130538762775740532) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136283269) (lf 12886237248) (lf 9076626837863919976486) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 8264952085320225423400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 936833944174329870) (lf 6510288981) (lf 6510288981)) (node (lf 141304224653533) (lf 1071984262045827084) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 794655) (lf 6420241635954756255760) (lf 1071975465952673840) (lf 794655)) (node (lf 12685058221) (lf 9298113870836938735660) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 140754334023716) (lf 15101321375) (lf 15101321375)) (node (lf 3440955) (lf 7674521155976508391444) (lf 3440955) (lf 3440955))) (node (node (lf 15637749927) (lf 6641602571436743295004) (lf 140750776483908) (lf 15637749927)) (node (lf 99135754527527676485877828) (lf 12080513076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 129752774836292) (lf 15638257831) (lf 15638257831)) (node (lf 3408241) (lf 1153011674626949142) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597579) (lf 734172510832263184) (lf 1153022669743390742) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 100066027552796) (lf 1099008059235991620) (lf 90673421238059478307651620)) (node (lf 130306155323595) (lf 918839882334961728) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 1130537660177088582) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 810742501865848876) (lf 936838887815807012) (lf 96216999387271)) (node (lf 64324987297813) (lf 7527136360068471586846) (lf 1153051262549065832) (lf 64324987297813)) (node (lf 1098999269854716114) (lf 14362214486) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664461493) (lf 891802890870751244) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963857191810515078) (lf 13690830915) (lf 8707836071577133973542) (lf 963857191810515078)) (node (lf 466985) (lf 8265096200508301541416) (lf 466985) (lf 466985)) (node (lf 104576584825608356753915930) (lf 1044920335634071572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3547567) (lf 7674593210272011567118) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044026257412) (lf 819734301850910736) (lf 1071957873766465592) (lf 88255274414894044026257412)) (node (lf 4362543153) (lf 7527136368864564609070) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 101165472088112) (lf 1925349) (lf 1925349)) (node (lf 3408201) (lf 140747420860436) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617368583) (lf 1134996725959720976) (lf 8560226081394077073430) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 9298077833243826683932) (lf 8781623065464292442182) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 123158187999296) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135037413930598572) (lf 1071971070926241872) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44533509398543) (lf 107214061240366) (lf 1153035864822644772) (lf 44533509398543)) (node (lf 6936804533563976614036) (lf 10603839518) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 101165472088076) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805122822326) (lf 17180262412) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 237595) (lf 15033172035) (lf 1062950674377408560) (lf 237595)) (node (lf 1548467) (lf 7527082324569524437036) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 1130512368188047382) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 1044913185855406094) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120685952419553314) (lf 123154966773776) (lf 1153035866164822072) (lf 88859811120685952419553314)) (node (lf 1728707) (lf 117659421818926) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 130850138996784) (lf 7852597349) (lf 7852597349)) (node (lf 3424597) (lf 7969885233938512265236) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11342585989) (lf 954870333855924252) (lf 9076861016248450646038) (lf 11342585989)) (node (lf 35737416622121) (lf 10469900316) (lf 8781623070961850581072) (lf 35737416622121)) (node (lf 101553901350691461164236816) (lf 138546787516488) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856946257) (lf 1130538761970434152) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 12080930868) (lf 972868784883105830) (lf 1220629)) (node (lf 101717107957911) (lf 774711502401011752) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 698140415144149006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 1098987168514752524) (lf 1024123) (lf 1024123))) (node (node (lf 86441664369572064459407374) (lf 8264843985735028801552) (lf 1062958370958917680) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 94565516771372) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 936838887815544859) (lf 16980353237) (lf 16980353237)) (node (lf 3178801) (lf 8781623034677966864398) (lf 3178801) (lf 3178801))) (node (node (lf 57727112241189) (lf 86871887822876) (lf 9003083065844430651448) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 7822338320538517733428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 1130534360702631992) (lf 7449944167) (lf 7449944167)) (node (lf 3490145) (lf 1153049057888632852) (lf 3490145) (lf 3490145)))) (node (node (node (lf 81000833945388945089052676) (lf 918841536971112478) (lf 936838887815643172) (lf 81000833945388945089052676)) (node (lf 91882494649641645491159056) (lf 9297933719155262193694) (lf 8707908156658962727000) (lf 91882494649641645491159056)) (node (lf 1744981) (lf 116555749425230) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 78068546912268) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087049461892) (lf 5235081283) (lf 972868784883269670) (lf 954862087049461892)) (node (lf 1515577) (lf 7896026211044618059816) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 1062934733740933134) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513899808129212) (lf 1099008059235991564) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 794653) (lf 7527046280379342618640) (lf 1099005860212703280) (lf 794653)) (node (lf 16980091053) (lf 117659287601196) (lf 16980091053) (lf 16980091053)) (node (lf 123710025179345) (lf 1130504672680280102) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 1153003977911222292) (lf 3350935) (lf 3350935))) (node (node (lf 15637881001) (lf 94568469331996) (lf 1071971067906097220) (lf 15637881001)) (node (lf 15772262603) (lf 7896071254737473241142) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 134150821412932) (lf 16577781959) (lf 16577781959)) (node (lf 3506545) (lf 8781397859094644441110) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 1044917583901753366) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 95667980976156) (lf 1062968266563715140) (lf 11611234443)) (node (lf 42336231399437) (lf 7896125297933001785398) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161865) (lf 17181925444) (lf 7584161865) (lf 7584161865))) (node (node (lf 25840603766799) (lf 10940039198) (lf 1098968476816900132) (lf 25840603766799)) (node (lf 12148170899) (lf 95668115193886) (lf 8781713147352444665944) (lf 12148170899)) (node (lf 64327135043605) (lf 138546787516494) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1098956382188716044) (lf 2007157) (lf 2007157))) (node (node (lf 5838725143) (lf 1597512) (lf 7969885243834116915238) (lf 5838725143)) (node (lf 4362543159) (lf 864783494948585512) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687700) (lf 698140415546802196) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304157438144) (lf 6124994650483552600078) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 303139) (lf 783705504831881232) (lf 1108015258624950320) (lf 303139)) (node (lf 4228309039) (lf 11543642156) (lf 4228309039) (lf 4228309039)) (node (lf 141302345474257) (lf 936839992360697894) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178821) (lf 8707601874500905631764) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 774708755769425936) (lf 1062931982679834646) (lf 1409392645)) (node (lf 1062952877763674276) (lf 7896071240443822080028) (lf 140753863868484) (lf 1062952877763674276)) (node (lf 129757137707210) (lf 1008911876090347584) (lf 129757137707210) (lf 129757137707210)) (node (lf 1941613) (lf 972891874627551259) (lf 1941613) (lf 1941613))) (node (node (lf 711647915559436422) (lf 918828892922937388) (lf 7969885242734605287460) (lf 711647915559436422)) (node (lf 101716973740181) (lf 864777997390446622) (lf 9003083094431732973676) (lf 101716973740181)) (node (lf 1098999269854716052) (lf 16912449648) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1135041812513849524) (lf 140748494503948) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 188437) (lf 639043) (lf 8781713119864653971494) (lf 188437)) (node (lf 864792845495992488) (lf 1134999473396514856) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810587) (lf 1130538756333289492) (lf 1810587) (lf 1810587)) (node (lf 3162383) (lf 936826793187737614) (lf 3162383) (lf 3162383))) (node (node (lf 125906229469349) (lf 105562780467216) (lf 7969885253729721565240) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 105564793733166) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 108862053597232) (lf 1990887) (lf 1990887)) (node (lf 3440973) (lf 8707691946493453205524) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1171591) (lf 774704902311346204) (lf 1153035863883120662) (lf 1171591)) (node (lf 131404458746023) (lf 7896161312436369653788) (lf 9003056051943247773766) (lf 131404458746023)) (node (lf 62128917192783) (lf 954875276826345544) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 1044953871208480856) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 1008913530592428078) (lf 8781695104366632828964) (lf 14026940559)) (node (lf 9002857885867424645268) (lf 1008893185466564638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 114359611817996) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986815065) (lf 140749836845068) (lf 7986815065) (lf 7986815065))) (node (node (lf 1269899) (lf 16912769148) (lf 108856349327408) (lf 1269899)) (node (lf 1564843) (lf 7527091331768779194412) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1098963531296833558) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 7969885230639977381902) (lf 3227943) (lf 3227943))) (node (node (lf 96218610196615) (lf 6420178592157042720796) (lf 9076770962947600744504) (lf 96218610196615)) (node (lf 1630279) (lf 11677859886) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 101165472186424) (lf 7852564549) (lf 7852564549)) (node (lf 3424599) (lf 8707800032884510294036) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11275468934) (lf 1134992876326379548) (lf 747687701318516772) (lf 11275468934)) (node (lf 35737416605737) (lf 7084306415907579953182) (lf 9003056057440805912656) (lf 35737416605737)) (node (lf 15034097808) (lf 1135019264605536332) (lf 15034097808) (lf 15034097808)) (node (lf 62129722695761) (lf 1130537662727225452) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801187861) (lf 918839888039215168) (lf 828753595465138214) (lf 46732801187861)) (node (lf 100617327796375) (lf 7527055300772736909352) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 137998239137806) (lf 5973401685) (lf 5973401685)) (node (lf 14020088513050675347548) (lf 1071971067906097164) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140077751713934) (lf 6715326490739862650896) (lf 1062963868517138480) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 8265060173910305767468) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1044925283906158628) (lf 6510338135) (lf 6510338135)) (node (lf 3424565) (lf 8781713106670514438158) (lf 3424565) (lf 3424565))) (node (node (lf 57727649128485) (lf 756690504137375772) (lf 936857579513495620) (lf 57727649128485)) (node (lf 48933703852103) (lf 7896161325630509187124) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927719) (lf 138001997414468) (lf 7449927719) (lf 7449927719)) (node (lf 3228009) (lf 9076870022348193775636) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 140747555078166) (lf 1335429)) (node (lf 1417261) (lf 7822230220953321111580) (lf 140751984590916) (lf 1417261)) (node (lf 51132458639373) (lf 954863184077553718) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638249700) (lf 1130522267014070342) (lf 15638249700) (lf 15638249700))) (node (node (lf 43433863667727) (lf 878297596123529256) (lf 7305739405685070168100) (lf 43433863667727)) (node (lf 16308920467) (lf 810734801861902366) (lf 9076870059731589120088) (lf 16308920467)) (node (lf 102762974708232082422267924) (lf 1008922872280514644) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852564533) (lf 140747420631052) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532435) (lf 1008918477656555596) (lf 1153030367398641702) (lf 118208171532435)) (node (lf 4362543157) (lf 1008898681950765096) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 85222083657748) (lf 761939) (lf 761939)) (node (lf 3162371) (lf 8781325797102559870990) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 9297942718657935556624) (lf 140753461166128) (lf 1400995)) (node (lf 12953575599) (lf 7084369475098456277038) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 1062940781927301158) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3342661) (lf 8781397857995132813332) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 810737552788455440) (lf 7674737329858134196246) (lf 4630683653)) (node (lf 129754989961380) (lf 954848888547246108) (lf 8707800060372300988486) (lf 129754989961380)) (node (lf 61028197523471) (lf 954868681635692608) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 1044949469739221019) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 1008900885470511148) (lf 1153030367264423972) (lf 783713206178758790)) (node (lf 103916265447589) (lf 10603790366) (lf 1153055660864077932) (lf 103916265447589)) (node (lf 65426915254295) (lf 85222217662476) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 4563795980) (lf 2023543) (lf 2023543))) (node (node (lf 729111) (lf 14228414548) (lf 1153055656166457382) (lf 729111)) (node (lf 105565532897448) (lf 7527055302971760164908) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826971) (lf 85222217875478) (lf 1826971) (lf 1826971)) (node (lf 3490077) (lf 828740401325604878) (lf 3490077) (lf 3490077))) (node (node (lf 8412526040113757855906) (lf 9664266256) (lf 1153030368606601272) (lf 8412526040113757855906)) (node (lf 140750441906360) (lf 112161863598126) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 118757658394672) (lf 1925315) (lf 1925315)) (node (lf 3408207) (lf 936830091722784788) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134610055) (lf 878307490923020316) (lf 9076770944255903072278) (lf 10134610055)) (node (lf 1071952929991475342) (lf 116558702215196) (lf 9003074066341757288518) (lf 1071952929991475342)) (node (lf 62128917192781) (lf 1008922871206674504) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040935654) (lf 140754334449752) (lf 16040935654) (lf 16040935654))) (node (node (lf 10134659219) (lf 98966985834548) (lf 1153051257985663012) (lf 10134659219)) (node (lf 65424767508503) (lf 138549069316126) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 138004279394316) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852597305) (lf 127550328700940) (lf 7852597305) (lf 7852597305))) (node (node (lf 85837127663780156267462668) (lf 6198808649475800924176) (lf 129749620391984) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 864785691690139692) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 1130494776941264932) (lf 6241755165) (lf 6241755165)) (node (lf 3457325) (lf 1153030365788028942) (lf 3457325) (lf 3457325))) (node (node (lf 6715398561535624495238) (lf 7526983236581629083676) (lf 9003056044246666379320) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 7822284277342989189172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 936849887965347896) (lf 16443580645) (lf 16443580645)) (node (lf 3440987) (lf 8560262109091584475156) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11476787339) (lf 878294296917508126) (lf 8560036937906308562980) (lf 11476787339)) (node (lf 62125695672337) (lf 756691606333358110) (lf 9003074071839315427408) (lf 62125695672337)) (node (lf 14430150867) (lf 117661435084876) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510992464) (lf 1130537662861443182) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516339626117) (lf 1008911880586788928) (lf 8560118003799113007142) (lf 99516339626117)) (node (lf 135801968320663) (lf 7084360464600666636328) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 137998239301646) (lf 5973401673) (lf 5973401673)) (node (lf 114852565098911132447113276) (lf 1098997064119549964) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6509813789) (lf 86871082516496) (lf 140751447654448) (lf 6509813789)) (node (lf 12953559213) (lf 1135001672419491884) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 1071946881670430756) (lf 6376054815) (lf 6376054815)) (node (lf 3506487) (lf 1153056754067488782) (lf 3506487) (lf 3506487))) (node (node (lf 128104447402149) (lf 756690506821730332) (lf 1071965570347876420) (lf 128104447402149)) (node (lf 57729796874309) (lf 9298167918430513791028) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 138003205521476) (lf 16040927463) (lf 16040927463)) (node (lf 3162479) (lf 6789140491931134230550) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 8560117995003019984918) (lf 1335431)) (node (lf 59926672416805) (lf 98966515908636) (lf 1108013059601662020) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 12214730806) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638249640) (lf 1130533262130511942) (lf 15638249640) (lf 15638249640))) (node (node (lf 87420906365067) (lf 11275624488) (lf 9002839860469435924516) (lf 87420906365067)) (node (lf 31339638464533) (lf 7527091324072197799966) (lf 8781713156148537688168) (lf 31339638464533)) (node (lf 134705007239381) (lf 14227996756) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664576181) (lf 140747554865164) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782210711) (lf 1135019267223158860) (lf 8781587019075087368230) (lf 118209782210711)) (node (lf 466997) (lf 112161460944936) (lf 466997) (lf 466997)) (node (lf 680011) (lf 891797948303196180) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 7969732108252646506510) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044227608610) (lf 7822230214356251344912) (lf 972878680487919672) (lf 88255274414894044227608610)) (node (lf 12819226783) (lf 8264961095818015064110) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 1130537658029604902) (lf 843877) (lf 843877)) (node (lf 3293511) (lf 1044916484390125588) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 954870333050617872) (lf 9076689879462610255894) (lf 11074183301)) (node (lf 61026184060943) (lf 918820091125661724) (lf 1153035867104346182) (lf 61026184060943)) (node (lf 1712209) (lf 117660629778496) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 1062963868517138459) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361898509) (lf 1135014320024813612) (lf 8781587017975575740452) (lf 44531361898509)) (node (lf 134702591025301) (lf 9298077834343338311710) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 137999849668620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805928259766) (lf 127550328537100) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 729145) (lf 14362894422) (lf 936849882931986480) (lf 729145)) (node (lf 417835) (lf 783720900679024684) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 85222218039318) (lf 2056395) (lf 2056395)) (node (lf 3490079) (lf 891790796243107854) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 9298113855443775946768) (lf 8781587028970692018232) (lf 1368103)) (node (lf 680003) (lf 8265096203806836424750) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 129752774836272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178833) (lf 1098959680724041748) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355901063) (lf 85767142006812) (lf 9003056025554968707094) (lf 13355901063)) (node (lf 35737416622125) (lf 1008892085954936860) (lf 1153056757825585222) (lf 35737416622125)) (node (lf 101553901283135817486237712) (lf 14362001480) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040902830) (lf 1130534363923857512) (lf 16040902830) (lf 16040902830))) (node (node (lf 14161207443) (lf 1008905283517022260) (lf 91264028901414) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 774711500119310376) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 134150821412876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338862694456) (lf 972886377069330444) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 120958896808090) (lf 7084252365015470014480) (lf 936857579513495600) (lf 120958896808090)) (node (lf 2056347) (lf 105564659515436) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 137999715696676) (lf 16980386013) (lf 16980386013)) (node (lf 3457327) (lf 8781587005880947834894) (lf 3457327) (lf 3457327))) (node (node (lf 1384489) (lf 8264852999531353325596) (lf 9003074058645175894072) (lf 1384489)) (node (lf 126458200121538) (lf 954862082686779444) (lf 126458200121538) (lf 126458200121538)) (node (lf 16443547813) (lf 1130531062167699512) (lf 16443547813) (lf 16443547813)) (node (lf 3408225) (lf 8707908119275567382548) (lf 3408225) (lf 3408225)))) (node (node (node (lf 42333143965709) (lf 810737553727979550) (lf 828752495148138532) (lf 42333143965709)) (node (lf 91880723694654925561987088) (lf 7527046288075924013086) (lf 9076870055333542608976) (lf 91880723694654925561987088)) (node (lf 14430134419) (lf 1135019264605814860) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 140753864188020) (lf 7986913395) (lf 7986913395))) (node (node (lf 810733704834072708) (lf 12885450816) (lf 1153022670817132582) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 9297969753449839362088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 1130517865209397262) (lf 5973385289) (lf 5973385289)) (node (lf 141304224653501) (lf 1108013059601661964) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4362330129) (lf 6641602564839673528336) (lf 140751984590896) (lf 4362330129)) (node (lf 12685058205) (lf 116559775957036) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 91269867372582) (lf 14967038111) (lf 14967038111)) (node (lf 3473723) (lf 7969669061156398088212) (lf 3473723) (lf 3473723))) (node (node (lf 12416524453) (lf 7527046286976412385308) (lf 972891874627551300) (lf 12416524453)) (node (lf 12101460473106039095364) (lf 138550545711156) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577847527) (lf 138004547862596) (lf 16577847527) (lf 16577847527)) (node (lf 3441009) (lf 747680004737122326) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335443) (lf 702640711203520528) (lf 891795194289618966) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 864776895194464284) (lf 1108015258624950340) (lf 90673421238059478307651596)) (node (lf 130306960662733) (lf 918839884616663104) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 1107994370387132486) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 819749701120606252) (lf 1044925280483311652) (lf 96217938927759)) (node (lf 93091568025198314593337380) (lf 864777995108745246) (lf 1153052362060709992) (lf 93091568025198314593337380)) (node (lf 990910679573217428) (lf 138552827412566) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139104664330421) (lf 936838887815544844) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386419851410) (lf 13691805772) (lf 8781623047872106397734) (lf 963870386419851410)) (node (lf 106115288719541) (lf 9298113868637915480104) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1130531059751780372) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 7969741115451901263886) (lf 3178765) (lf 3178765))) (node (node (lf 99517413531813) (lf 100065222246416) (lf 1098979471933341752) (lf 99517413531813)) (node (lf 11806208975238779568176) (lf 864786791201767470) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 101163324604464) (lf 1990885) (lf 1990885)) (node (lf 3424585) (lf 828743699860488212) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764852231) (lf 9664225296) (lf 8707800033984021921814) (lf 4764852231)) (node (lf 96218744414351) (lf 112160655638556) (lf 9076770970644182138950) (lf 96218744414351)) (node (lf 44535523155985) (lf 1135012667536048192) (lf 44535523155985) (lf 44535523155985)) (node (lf 1067481769849749676) (lf 1130534362313244752) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3288473613) (lf 918841538044854318) (lf 8560262117887677497380) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 954849989938020382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415315) (lf 10402430988) (lf 135804250415315) (lf 135804250415315)) (node (lf 1112522164304265398) (lf 101159633616908) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 15033983072) (lf 1071957873766367280) (lf 253979)) (node (lf 1548459) (lf 7822230229749414133804) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 1044920335768289302) (lf 6510321749) (lf 6510321749)) (node (lf 3309861) (lf 1062927584633323534) (lf 3309861) (lf 3309861))) (node (node (lf 88859811084653856798556166) (lf 9664593936) (lf 8560262128882793775160) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 1008901981559586862) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 138004682096688) (lf 7047258181) (lf 7047258181)) (node (lf 3473749) (lf 8560181044298291658772) (lf 3473749) (lf 3473749)))) (node (node (node (lf 92368641507460) (lf 963877533110681628) (lf 1153051257046138902) (lf 92368641507460)) (node (lf 62125695688745) (lf 138548935098396) (lf 9002983999846767853648) (lf 62125695688745)) (node (lf 123709085556881) (lf 917576) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946225) (lf 140753058881640) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3556941843) (lf 12080144436) (lf 1044926379994775590) (lf 3556941843)) (node (lf 135802102669491) (lf 9297933724652820332584) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 738675560569667598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 140750776483852) (lf 2072827) (lf 2072827))) (node (node (lf 855771350710796430) (lf 702640714223419408) (lf 1071965570347876400) (lf 855771350710796430)) (node (lf 8389140541) (lf 11543314476) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 936838892849070116) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 9076770939857856561166) (lf 3211569) (lf 3211569))) (node (node (lf 31339370061863) (lf 6346436651858344083484) (lf 1153052358839484472) (lf 31339370061863)) (node (lf 1035945575395639430) (lf 918833287546896436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 1098979471933243419) (lf 7986815079) (lf 7986815079)) (node (lf 3514795) (lf 9003074038853966594068) (lf 3514795) (lf 3514795)))) (node (node (node (lf 81000834017446539126980612) (lf 107212987547678) (lf 972867685371478052) (lf 81000834017446539126980612)) (node (lf 91882494649641645356941328) (lf 94568603549726) (lf 8781695132953935151192) (lf 91882494649641645356941328)) (node (lf 46734814781461) (lf 14227767374) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 828740400519954444) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957683957892) (lf 123156241842248) (lf 1044926379994939430) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 8264961092519480180776) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 1071941932995690510) (lf 6510288969) (lf 6510288969)) (node (lf 9335178535360133824700) (lf 1108015258624950284) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362313745) (lf 774698305979777040) (lf 1108013059601662000) (lf 4362313745)) (node (lf 16980091037) (lf 1008900882047959084) (lf 16980091037) (lf 16980091037)) (node (lf 141302345490649) (lf 91269867536422) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375425) (lf 738671705970737172) (lf 3375425) (lf 3375425))) (node (node (lf 1044936279962468516) (lf 7084333436405832597532) (lf 1098992666072973380) (lf 1044936279962468516)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 138005084799044) (lf 16577781927) (lf 16577781927)) (node (lf 3252619) (lf 1153012774138593302) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p33111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173c30a5373830e4dca9f2c18927c94fbe0c48233037e02449f6c74727d71ffc39553e9801a002408d53e7801204729f2c5e3008207021ebc3b907ad4f8e0fe8066858f014c1ed42c3858e0cf41614eb98aa615cc2c647c380b21f0a091c4c707ad047e0918015023d1ab606780f68d4f3adc75986611d711916356859f0d4d190600d92ce8b3b19142ce86408e9f1fec3a74c318d1a1a4461853e1840608f2407c2ef05ca07fa3aac23d101e20443aa53df8c3a19420b2c341067615d40b241d5872a0e5c0ea53dd82e2060455353db87260bc29ecc5b500454f5e067811ca7ab166c2ce8650a7a746cc8db865b23694eee09b81351f4506660c3802904360662740c0cf01f9030606093bb1d0202fc79346bda6061aa235cc6b90b4e1af29e8d16722d2196c8b253cf82f2060c52c52e182864b8429d53cd831a17fc0ea46fd82f21bf29e5c38f266d4f260bc8a2ca78f0d1c11347858306060461e4595867e0d1c1d545938b2a147c2c9477b86721e143bd53c58b3619429e1c6b70d6a0bbc26b53c1871e19429dfc5750b194ef60c0817102f2272a9ddc0b901663aca73ec4710d09030605d80c1018a39f29dcc24b01594ede0c7820700454ed63608e40a7674aec07b53b1859a07029d7c38f07494eb61188652a75717b4949c3b3079d47868f086cf0d9a471a8f0d1e10da64a4a9d4c5f90c9d4e9e1d9804507a14e9614283588d871b1436191bea74706342fd85b6a743035c260847aa73f07c42fd804b03a126de02380c8933307dc1124997936e26643458996936f1a3434889b68ec31ffc3b0539d8c1a06fc32a87e2a73720243ae5399a70a1eda9cbc20504954e563458af2a72712249c8c8130f7b201c3de47f58dba1fd233fc5b70dc219fc29d538f876606243a1879103821ac41e840278296009c041538d8bde1842600c31b061a3002402c385073d1c5e38b8804a7170d7c37453898a861b9a9c3c3b107814e164048790a6f7149c9bd5383830e0662374c6dd0dd14e0602480608dcf1b74373537f8dba0d94374537d8bde183a9bdc53908454dd63709374a58f174c37892c70c794de61d885bf07de0f029bbc7230e794b1e382836f015a4c0c96392f5040a1a9415a8224a6eb19ec29d5373852e1704016819aa6e31a7c37d536f819e03e29b6c163072e02b2288c69b0d2a16da20dc3690c5e1bb20b1c14302c5105e20b851108351f262a686290fe91cce3e487328dfb05c44ec43af82e22772080c5610df903ee07d800d02010eb60c580350bae0ad40fb81b280d30ebc19d83ac80cf01a40048066a6d7012403353698c42100a1efc05707bd1cb6403872c87bf0ee426985fd07bd4d9e2e881ef0c2507ce0c682e103e6074a9b2c5c103314d561dc9354851b0a341ac43dd877217cc1ee50f5a1da1b1c87a51218da61b248905363850a0bca9b0c01b02394d7e0678120a6bb0ee41ec535b840a08923f7c8090fdd33fe6808cff0a751e363e9878c8e77202c39d53598cf21aea1ecc4c907b14d5e2f9934ca6ab13241ee5353819e1d0601b82bb01f91c5638a874080eb051c03a535180e2029a9a7c3b907b14d361dc83daa69717e49a4c60104994d061dc9340a68f10cc39ac7190e694d1630e864ea68710cc3d6880ca68318041ed533f831a075299ec0d502354cee067811a8e5f156439740f181e203ac01153398b5a1a9299bc20504a14cd61dc83dea6670ee430083dea64b0504992533186e20eaa391c7ff0e454c8e0a093228f5b206c3d647ed8ffe1fb2997c5570ab228f2996c6790d454cae2aa8422a6531b7c37e532790161e223e1c60103a51ec640d87c28e331c643d8474d90221d323e4c7170f8d1dbe3e487df0edd4c6e0a0931aa64b158c991c37102ad4c863c687d30e7d4c7e1b792eea63b158c95b531b8aca4bca98cc78910161f9298bc143028e029a98acb130c1245ea989c68d06ca1baa988c609032a420297bc61d0c7927364e692f726220dc451a53118aaa4bdc51a930f8282055a986c767100e204a985c5f70c9d4c26102824ca60f17c430753058b9e1a942d3860e98a3166c35b461989f6314230bc6170b36186297bc45f25ed4c0e2d385ad0c9d4c062cd859d0c9d4bfe38d8816a5fb17dc35b52fb8c122c4a97cc5ef0c2d1fe638c87f8a5b30d9c96c52f782f226ba97ac36f07494b9e1b192e6939b117c2aa8705139a306c0bf89ae939b306c97a81410286273297aca3525e70dfc0ab52f1831e06441ac52ef840a08aa976c3ff0a754bae19f824ca5d31b7c1be86390dfd19ce3048672a5971b7496552e78dba154434686eaa59b0e0c96652e5a5a60e7a971c19f06ea0892970c0d702c51d964088764a5bf0eec1de853aa5bb0a0c15052db89ca11b424652d98aa218ac37652d7850a4b56102837506b127364ac817713994b4e9608780a5a305ec0c08958a59f055c0a9837701f94b3614182d4a5971544375475b8b9e183a32bc7390cab20243a140ad8caa169432b40ab8156004c056471d8e3a1d6a964c3490676055a3abc7fb0ead4b1e1c787048ea7206c3a952c5819e008a961c14302c9128623784a08feb19c437687f525832044407473190361cc239bc7df0e6d4afe1d2833d05e54af62888434a5770c9495cc36d07494ade0a0872f86f6055a38dc71b0e5d3b9e7728eb30cbe3b9a0aac14102a9) (ReplayFast.packedGroup 6 0x7c49ce90bb0d821b1c85e90b921620ac424d82b70c8a03ec2b28156a5af00e485285e10da642c496b93fb28e600e436786c928c242e485d90bd216a126ca0c52d7a14a50d42f49090848f0e4c96b424183e2012c0c6939f0bf60904123947485630e8c15845e9a73a42ec0f8804b031a00e485285e107660f442f484a91fe20b840e981cf0bf6025485b539d809607c4a10477d807217840f087c7216e17dc9f2939d0e971df43a550b383c242ca3f5c03300720124067940521721b0485d82e509964d7a0e0d473007217841d986cf0d92078c85c90bb217a126c33c9419216a07047f894390e961df43cc87eb07a21834254865b284e42da0e0d4730072178402480cf09960704a138809216e1f8ca34546183d642ca3c8c6c9217617fc26594608e87078ca1c41c183120ecc3a1879103820f4416484a9024151d60e982db06b151ce01c94718b7e4272a03c03925fa42dc83e81890bc20ecc0f08235037e1d2c3be8799280d51be0a5807ca84f17dc35a539d807217843f594268f8f062411a866327390256118811f02420564006805f0162027c78a9453085e1e549f58094890b01c4054447f8da642c21e7c02f07661d143a5880b0efa1e243cc83c107860f441e7848508fe15b41fd851d0f8e12eaa36c00b015151ae0c681d502bd509ea13860c8c83158c3205421831a5082091c5fd02451eee40887baa8d3196c30653f3876216fc9f9545d87665172999c0592665519e0c48239037d51961d883c2a8c706240e054398312178ca1c54098312514c11c9408a8c30bbc01c86cf0d7619e485c54198ba650623e1c18d0f85517e36390baa8bb12b41e853f983124fe2a2dc4b728b314743e3c7c7100e1f3a3e1c2e10f85515e0299334a8ab16fc2ee86630c195036172940ca84317fca105435807217841d983d1095250d2a20c6c92175509e01c86690cc6509c85a543580721b3c36490b9217619e42ff86b4a857174c30e86f10c7542ce334860c807342cc1ed80389327015ca1a47f1892a14ea1edc5f303870ee402683da807350ac85281c3009641ac2f680471e2a01247f88039076642cc848907d03be51443a5877d0f321fc42f785f1216e42ec21784b507a51fc683e9091038600e485280491fe2012c83581df28a21d2c3be87f1008e3c5411985ed216651042e690b5132610bc30d865f0c99510630790b2838750ac0e1472790121c9aa15d44b2165268610c85c3082250da395d39b04f5070e852872b03862684858541183125102395c72b21492676019806493274c0485b472ba1661cac2e690b5213a168c2d0899328aa41ac848907d03be50440678033289e50ac01180b10e8a01ac74f880b00560864208872100fd1cae4c9945520d6424483e81df0bda01140c483b32166515c78a8233037e1d2c3a3877d0ffe1e6439594590c1e17bc85b842f07a60254254815927ae2672a2cc0b51d3d515ea2a90b31ac6357ca0880cf0066513c30785a90b56008c038809727ae131424c90bd0b0a1432a15c045285550467c181332121503e1ce827c9327503c4c990b0a81f070c4d0c3e32139264e84890b313263fc4859909103ea019401981291f05264ea0790bb1326173c4d04993a83642ca3b8c81b0ee20ce20e1c993009a264c85990a528ae012c835804700923fc401c81c3025e42c20e1d07d1e2a02e47f8815b046617b40c481fd024e3e0ca0881c305920b4c85d85f10c2a167c35b541187661d143a5874710161df43ff87890f321cac1e880910952000ca088508a8af0124a2acff1025a4242a14c5cd28455046a149410a8a717942179292a8a30b2ca09544f806601824c9c99320fa02fc74f4993a1664d5c4c944a7831a1f0a251c4a30a42129aa26c36f0449264e8598993289707f430b5449824e3e0a4c9d0a52122264c0328033133b04cc7c1499383ea41ac0eb90911abe264c02e812d28923fc409981371f0642c4a1480cf0a1a4dbc2ac92ce93270184186831b062e00cc4c9899ca89301140968ff11d3e04cc09b8f832162033ca24942ba8264ec4164942b217551262f6804507661d143a5880b0efa1e243cc83d109521424a08802b2139511e949809327d61e52a22c55f02a5268636290b89327264c4d0828506da0af2a21c34d049551060df827d27374e6c3a1543f867e092aa1ec6150b3e1ad2a1dc38d05e20cf41d2543985960702a14c49b28524272158c2b106610a9e15882a706b14ec60c493b0a86f186c31854358be64d52a19c5a90b56008aa18c2dd06b150be11880a8a85b0ecc16985e92826500ea018796a857132c09054298b8e42e2a13d345216d50960c681d2a76317ac9d854238c3a18faa10c2e303a5507e2f78652a7ef4fdc31d541d8b9a183aa0dc5f50c1d506633c86f10d45505e0c485eb05a60702a0ac6790d69504e0c485ed038107ce2fa81f2a82311f41e1909ca80f501c1e8540f85de503626586b8a81708c405754098f2e500c0df540789521ae2a02c49b056e03f2a01c7d30e9150062958420a7cb06240e093e5037e0b2485d823127fb17dc9fe92fca7ff17dc35f93fd8b5a1962262c4c5098214ea9fdd3850fc54fe611a81bea7ef16b435144dd8762171c24083c289b7136c29484dca7eb01649a053f389060f0a9f2c2d327c917a62f484b507a10be6024806485ef0bdc1a282f8a7e3)) (q (ReplayFast.packedGroup 6 0x6b2a22c3db24a1510639d819aa86b50d494d543da6ae494257ec2fd05ee0b2c57e54398b124ac2a1ac6d323b110a63b682d4884b109429184288f3317b4022823508561e62a17c5ed008a50b632a942f037d4b3e12485fb267d08be067822f27ad3fc61248ff08fe34b3c85e449989321fc2a15c04328b950661c683a6a82719b43309084a81b0a1415e5409841a16da55dc15b096a2aeaa03c6f70b3950162d2863aa7f70e441d553f3a65e42f22cbc233017a00f4036802b0816024c3948727264e1c843db938700fe115c2cb826920d54fbe294849ea733127407e47c78bde4fb222ac7c72732115205dc02f017601b4205946ea7db173430853e58aae11fa9e1c33f261d0b7616e81208e8701043a153ab8aa6127a9d0c0ed01b542f601590bca73f171ca32538f846606fa9bcc1f500c94dce19d82faa6e314ac2c850bba17600e2835c23320d54da61b88154a6cf0e440af5365885a2c2a849c28701b52ece2f8943c97272ecc0858b92a0d317c4a0a5067a0ce424c83481e120ed4d762b18152a6ab14c4211532f8f721e2a98cc57502c14c4e026934ea5e701341ee52e987fe01d26adcd591ab614ea96cc7130e914b5e024934ea59f4c6496350bba17642a41f7909aa59b178494952cb807a08cc2f181bea58f16fc30651218bf24cd222dc5e10cda4a4c9cc845aa1eb500c6b050bd88164de285dc3e907c2427a3ccc7990f8d42e603e87210e5142de0648060a16b4c049be50b3a606509a858c395214b15d4961509d8bde4d12848c55920fb0ddc987506f8ab2054a835c09327da06fa3ccc7990e9606fa833d0672102077c837506783c607ac8334ff18bf607427c1c5ff27853c5601e93ee8f931b743e449a182824b3a154c5e30551206e2dd94609023050ca35480b8bca5022404c61d258d201e89090f48fff197c4d047fb808a50b23f0c04528a11b0e36086c28fbf061c9b2441b8dba106a3eec6df26e11bbe36e86ee832f061c0cb419d830e06720cdc1870335053e09e814e878b0ec41e247d385fe4b320aec13f02b906ee0c481ba87a30ecc1e841bf831206fa0dec18903791f4636e92d88f9f1b7498946eb8dba1baa1e9c3b307a51bb636e86ec85630fc415847798fbe1de23e6c7df0fb91f063ef87c08f671f7c3d947ab8fbe1eaa389c7d30e251e5e3e987968e4b1f4c39247a98ff61ea23d0c7fb0f411e7e403879e8ecf201c3b3477790221dda388c8110e211e9640887a48f97206c3e5476b90361daa3dcc7ff0f711c8640587208e1f202438745998fc2166228ec7cf0a391f2e3e5851c8ef31f4428e47778f9a147219cc77906711dd63ba83388ee71ddc19c47118ee60ce2003c711000d1c3e38780068e271c4c0034f138b5a18f275cc14128893a7e2fc83d69cfb00fca294d638a0a3ae26b0c04528250b1e1dc82c683ab06340ea4d5f831a4e7a6aec6e11cf906662e281988fd70ef49d047c7808a4eaa3c8c3bb26d1040636f81008f1307a49b9477d871e4bd2397c05726b91bfe02b93548df717d49b346f982821cba379c555265d036e0a280da8d0b1b8434241d1831a0742201c3bb080505460a0815082a705040a941b5831606d20d9c18b036506be0c581ae8363062c0d841cf831a073a312c6e30c4917a636f86fa88ff1b7c37c429183220a4223dc3bd08f506b60c581ac82c3050c0b041678286059a0afc14302bd0f3e36f86fe87870dac96541f380aa07ca1e0c56125d1091601f80451e2502561a6834705e500e66b180391abe0f0402483c3214a025401f80451e2a41ac0c683cf03ae11fc83e81eb048911fe1e190a5012a011483583c100920f3c0eb80391abe017c0198f831d3e41f40f590bd21220b8419783a302a202fc0a58960879f0f0c8528095008a41ac0c6803f1e2a0f040248d5f1ac60f3c23f85e9048b424417081cf013e091411f933d06b20cb41b6832e8bd30f041e190a5012a01143be906a88ff0f3c74f907d017e25ca1e7c3c3214a0254022906b078207c41e743d988de13521e7c77d21210f0e1e0804907720f3c1ec90b0845f025c011422984520cfc11743c187860f040258ff100864d0485243c38782012c9a0809487833fc483583c1008202541e190b1079f01349a680390bfa517a1e1c041012a00e46af812321761b0485c81271f060adc24d80fb0a1a19142ac92f2878300e4848847f1fe241ac8488039008202540919440856300bc9f942a983c21f1a0e0c04d02af17e49a641238772048a04ac039214a0ac40ab90a500720704848809521621b1c36690bb21724e741728679280e41aa04ad07d02ae070484887eb1f0651cc01c90a50bc20ecc1e790bb0d8242f485c909d005e025483581e10f8e4e3c85b88090f0e1f8c1e090b3080a50ac85a41d38c3a18ea04ac157038242443f58f8300721b0485c909d005e42f4a398049214a0ecc6b18d5f031a17a40f882e10f260cbc19681cf03a6202c1d083a30552169c2d4859b0b4a17ec3c48359216e0f0c1e0820b012a11f420286a308061bcc26243cf83824244a0681568383055c0818039214a17846b08d5d0da61b2418e830d216251cc84e877d20d60704a0983cf1f051df601c86d30f2242c20abcff1289241f4852803902ae0ac61f2909c82af3fc401c815720d651c4852803903c250b43be90ba82af00e46af92d72122) (ReplayFast.packedGroup 6 0x2ca230cc5030c313156278850318a952460a58fb0a91b5114115822900de08242eb835308064dd435254458ba61a9495cc5ad0c753cce1c6831f25713bf624d8644835b00dc0d64e7f88be31e21fcc38d291601a41d285890e02161c2c08617067a0cfc1a0834306da0dbc1b880c707f131de7618eeb0da23bf2632c07914b92f163178b8687f3117c21b90a507f12eb60e2824a87f34c142ce81f500ba0bc4179824b0d5a17c4251860f0b3e1ad4267853b07f22e1c5e28ab518ca2eb463b8bdf011e0c5c3468f32978b52345e2948f28892f1652d8bf3178a01e418b8e7ea91f18bc2a6841b102a1ea420c841300f20efc525548d955a2a3c5658abf0d1a18bc1df921ca9170c8c30b548795ba182c5ae4bc5990e023c5e2547f8ba206baa3dc559264551ce5b68c6500f2290aa36c60b288b05a451954398ab24c3a9fcc5cb29094e7e2e892cf806a06c2962c1e5290948762e7921ca563013c96252a98bda06fa94dc0d1052149c602892ce8e83126c3a052518aee058a3b9c23d0eae1dca90fc05302ad4766243939e9fe301447f8518786e20e9274fc0371d3d44a62bb92c283df07bc0d9467d8cfa0a42866c05505c25092268c4d1266941762e094849fc31d8413d45dd8b82177433194712909130e26184bd0a753da62e494849dff179c9fc4e9f83f21744735c2b303652d1e14c8b469cd3172c9c34b478b92066a2cbc60103a101f6025806480c7165c0eb807d23b207c4894918700c6417402081fd2536178c0fb90cd1dfe00a410a87df0e7219549c78f69008e06fc11a92a904621cec3f2947b02ae49444c99271135b031ca368060932719b41f4860c8b2f018c82e8eff230e165c93880670162031c7b4806d02b6264c026804b24a244a42f68f1503c2185c94d499380c6264c82e4597a30e3bfc061806320ba487c1d8802b081626b47b4806d00762d1c026804b24a244a41f0842d0b2d2d1e031905d1dfe461c4ce80651fc200d406690cd030e0854387871f00fd26b6031905d008e264e4ce81271fc1018e77f8063243e00ac0249187133a019c17c8fe1016200d4866822928e608542e594850e7a1c8c4c99271018e3da4036814b00f5264e21b840b084a2b52031c07d23b2018c8c381d703ee07f40f890cd253644a42e082150bc6521439c873d0e7619543b087e525963da44c992710cda030c306827b07d208d492892a909923a7a4c9c063018e51fc397925080fb2d1c77f89ad256249c4031807d243e10942058b0907c249440268993133a41740948fe0968f4ac4938807d230e07ec8668eff045208541ce921f084a102c5a6830d062e2cf45a3838d257526b603e91871cd639a40f281df219a26b489452b1a90e4aa4a1c9187256244a40ef807d288a185c23380b1018e016c77f8f6926ae01b401e925120d710bc8355487a872461c958912903be01f4a2285ef0c2e119c30781fb018e16e48668eff1ed2521401e8657271d50e6a1c8062a563522403ed29b243e4ac492883e500f94ac6a4593f5225101f694d92b100c6521c938858900fa031c233407d9ed2522c894804b25364ac4031948724e2162490f947b230e07ac23380b11dfe00ac0368461080a4e1c3c5878f0e461c5403e9485029643347f081ed1339522e94d948b2562018ca4392710b12487ca3d918703d602c40638eff1ed200ac965839d0e8a51849938607270e1014230548ba5364ac4031948724e216242335479807a51e2a43d18703d6487ca2283ef0cda1fc477f5445a88a4a6c2ee85e1290d5116a229129291307d430b5487a4a2070495454458bda5112a42c029042a4e0aa41c02f052e066aa40c03503f60be2a3fc0450092461c030800b004a00d48668eff042a4e0ca16d42d0e7151f602082cb28c551ee2df921ea8f301b405a906aa8ef1ef428e54758a3e1362366c03500c9018e03186cca517011c032406380c643340fd8035251604bc17c905c935b07ec01a804b13594ab62e881b08d9b4a6c03190cd25161b3495686d3075a4762a38c73b0fca183222dc42d08b551be10a840b16b150f6294858c80c7018c82e812f2515018e90f80631dfd120e3c78715033504c60fe806480c7461ca398131009200c42e5806301624a2c10a93830e7a1cfc391878d090651dca3293871fc211f4205936f24e20524063807b00da3da2241d43d251504c69458033026a3f82031d28b230e04c4a38925128ea018c866946f004a00cc90f8fe11dfe0f8c241821528d151de241946480c704c4945803500c64a6c36991d903ee5142031c035026201240fd8062a8eb461c0eb9473219a00d4a28547383ce07640f2929b225207cc8ec547182620124945918728de009401a8033243e43347f08eff09060854a3881e707e251a2a38d357253551be9c08130a8c300f411985e32821517e0268060a86b075c03341319dfe4a2c0988f6928c2517c0fb81fb2869517ea2f8047230e4334114821512f650f490f546b806a08a2a34c5cb27064c84a325461808e461c0318035243e43341148215287a02fc4bd543d87e20f8ca1e929aa8bf02fc8c349ad8bea1744a1281d10366091c0d84131a30e02d4945945f026213c44d6413180ce4174989925107d604c494d81fd23b1517e82e928b09b60134030803302563f82a2ec36f074a514e1a3822aa8a3012402f5449806a))) (q (q (ReplayFast.packedGroup 6 0x1232a5ec323074952ee3048674a973117c2aa858ca957067c15e47798ef2205a3e9c76b0d621f4a972d2e50dd5527e141869329195276a4f8412a92b0fec209548d86ca5232a48c47301b5523e2ea81b2a91b0a843b388130dd551ce3788226a8b7067c15f541186de52ca9e3c46f09ad4d1e1fc8592a5730fec21a4e7f8c121b5270fc59f2571326e2318592991b1a2c3468bd698cb011c0574c55902e1f342bd46cd83ee1b323d1c5490f9d186615b8644896f0dcca594417872e52721fcc3f9182e1e8c64b841706de12dc30c8c55086e52cc9fd83ab070239fc5478c8907f62b34632808f178d319662f8c8d19391e8e20b836f096e1e8c1d58c558e02329a3d1c47d0c3212dc20b836f08be10dc1c0838f072231e46538c5f19122b345e383fb0e0217a4994808f0d0e189c64694bb1939186625b8557194d12de20b836f07f212dc29e85870aa6156403483ab05fa0d1c30c8bf514ba305c64b828306ca1a4c07382a10ece204c37786270455186620b84b70b0e01a41b793fb0ab2154c2c183250c321e8a25bc6e5082e0dbc1fc845f261e12dc6328c550b12160464d8bf514ba305c566836505061f3c181868d0722204c8528767291a0a8406e80e70946325a64dc13f18ca1b745fa8c7914ba305c644836505061f3c1fd857106061a3440688130f961d9c23582a101ba039c24f8c9698ab105c1b7930f18a932362b8810b07924d1c0ae47358e6a10d263ec5a50c1d31962a685511475317698682a0896f105c1b7930f096e105c1b78c55a7f6312e52e8c1582d22b323e2d3e905f11e8e30b9411250912de73f841706de4c3c21b83f90b1212dc64483fb0a9a297464b8c5f077e13dc34583c3102620543de87a90922105406e94908c4708ac0398623080512de6448c1707f615341b7930f0dba297409e87a30f8a12dc34383c3101a305424f846b08de1f2c2b68c9c982b0adc1d2816907222b3225bcc5f093a11ac2378c55193a15b41e486b1096d1e8e1fd92c10f460f0c2b68687193a11bc24e4c0fa78e0e923d1d2c10a9a1b7409e83c30eee1a1c235849c882f117c21b8e1f0f461c042c38ca7082e31e25aec5490d161baa20bc36d0a9a105c0798b87083620543d48c890c5e15341fd8c64882f4c3c20b83fb170e523c62f441796da31f4a39862f06d2105a5a4c68b07851e8e70f836d08be1e8c2a987dd18f22d2465340f381e605525a4c45f0f46154c70f836d0fba167454783f90d7232745c38c170c5e1ac403147a388be387c1b687a30b0615642ab8e7f27f601a419286190c2e1674a08927d16ba2d245e2c169157d2d762ce927d16922d740718fce96bb0adc9029281077e52525a4c9fb143718bc52d47a388be31e470f836d261e10dc1fc845f1c3e52ac5e28c150a9a1b742ce8a1b06d218bc3d18417181e323435886b900c5286e5a48b5d16da2de45b989fb09c60fec2b686b1079211b409e945a882f153434586ef102a1ea420c841707f60efc62547a3a8e601e41fd8a331436294c52583bf09c615b435883c908da104c25b87b10f4530566438c5d182a2e1464a8c9b07f60efc27185470ada1ac41e4846d096e52f43e24bc5886e117c1fc8e1f2956329c64b8e1f086e117c1b685730b1e138473f868b178a52e2a5ec7a5082a01e4a3d8a5aa9570db42f493290d2e1a7434386270c7e169435b94ab297715cc2c784e12973317c6448c79192e0fec2a383bf08261e9c3de849101ba038c0aa8a5ca9570f5c62f8c17191231e464b8c9d077e1ac41e491f29c3f0fe460b845f07f252ac2ab870106e617a499485d30c7e16b430f85a50dbe1aa435b8a8f1912317c64e83d70d62387aa59c38f0755387e1e48e1f296615f4a5bc4ed247d52d61c78250a967163ca58c4930a7552ae22f94ab18f152be2ac9368a95752ac65354ad82120b52a55cc89170e2fd41b4862f0a9a0fec21b947b0d1a1bbc40a87a918cb319420c54a98a521272547c573151d5296073814ea93b027c85254878aa6163a547c5050b1d1ed604f82508e6b1cd40ae471d8e3a1ed22f5c6d50e2e204a1fcc45f071a0fe406390a50bd616241d5806906de0dc41b983230b3a2a3ca089487147605a455a5487a93a4a72547c9fb02d229ea2f5c38d018e429479983f908be521c38085eb074a0dbc1b88c790b3a2a3ca5394a5170d529e18b8bf4a94b4704a4ec62f29392ab62fe81c28bd7117c1fc80c7290e161c1c690a507462ab42f5549f8f56205a556d30f151f140c55645eb88be0fe4063948707460c8c17e85870e020e348528f330bd64c3ca4e941122e2527c4ec8a8f25ce1a34a50c8130e2e1b6aa4fcf592946527c1708205223608cca36c16914095046556860b13de05a45374aad946605a455645eb88be0fe4063948707460c8c2c38701071a4294799839b01624c3c2ce949d294251b47ac917129460b84172911b250600f42f5823328220764a2490bea8db51b40b489eea93f392472394312945521e1c690a5075601a41b7837106e60c8ca43858f0aa61864a4f949da93a2b2aa4fc59d293e5282a51cf5902b64122a50cab514de2ab453d860b0c5e49f2a43c59d214a15cc62a949f156a521c565549f8b3a5274a438c78a93b05a452d5487a50a4a343179486a937100c29d5499902a1ea420c5497844a082431d54958d163172a49cc5f0c16) (ReplayFast.packedGroup 6 0xd4c1a48829014e0942a87c487053a2cfa691c73b0ebd22b601a8d5490e70b849f4482986820d4c115813b10e622b4a8588291962348c0eb81e703b233344518cb49a47171432f861b004a05040a193830e7a1fb43b086312a3622dc655823713e629cc0b5827a916f051c0a188b69053149c29c813b084e0d041a9822b10e622b432f861b2a16051c0a188291a4617140cc873d0fda1d843ff86312a36541c45b8cecaa0f08dc05a827a9a47051c0a18d5508222cbc56a823700ba029466f48299a4620a46aa4d2383ae079c0ec8b6b082237c44518d7e915b542c29c852719a635bc69184271bf2104456a81e703b222b2691c5c519a6075c0cc873f0f1a334c01285390282149c2138df9082227dc1e2803301c6348a45fc14b13ed22b66c98e55114717d40e84873806a04ea414c41116d504ee1a08353045614e40a28527028e04ec414818b0326184ca8f8023084e21cc45182192a22543c0fd8ccc9147149c29c842706a605041a48cd11cc607b41268d8f046a22fc03c884a90e70d041a9822b1052051c0a2818b004616840da861302820d240a1887311462122414c13b06820d4c11581450692051ca91952d2a1654744568251049a063401188292a0e334c32f88b2aa0f1044a974829aa1605044248cd11bea01dc2058829018e38e2456d50b028a051ca86952b115a398c6b582351b1e063401185a92a0e074472881d72a2922b6a868147028602bc0a281472a5206344568022aa5f22cc32f8df8aa5754340a3814319a608dc0578caaaa1754aca858cd0aa5b14e42938426aa57085410c8d6aaa5354a411b82331b2554a629c852f0a4e14d46708cff846a33faa93c147028602baa91c34106a608ac29c85271b6e548c65c413b86820d4c11585390a4e04ec6db8cb92a3e548e2138d51043654742088da2aa3f32e46db834106a608ac29c81450a4e051c0c586130046109c6d183b90822369c47d83e503f636ca455cd7f046633b2309c145028e547a09dc13b06820d4c11586130a72051429381471156085c10c8cb10316008c2138cbf0772330ca91951b198e54961f088faaa471fa42d785a906a60d24a90c24b0ca522ae09d834106a608ac30985390a4e109c455951d0fd2546aa8fc1b10316168401148a3a57605b4451551d828a051c45388a90045546ea8d840d081232faa8dccc7082237a2a8cc1450282051c0a19509a816008c43981691091502e0a0814310e205a442248ab86a605141a481470286092ca8688ad004622ac438940b114d22b60a188ad115221cca05c08f19da10446554ca99952079c0f08d4c9953359c0ec8d8a913705bc45747e9818e4c5a09dc34106a608ac3098145028e04ec0118df51b1e062c6b581d919a216ac9fc87390caa1fa49a68e148fd3051c0a185ed008a1fa209dc34106a608ac3098d8f19a2191c0a38143077237d470a802b0bda011409d8d6b042a172c0ec938311361ce209dc5a1036204ec0fd8e50913719543f4d38f037e502c67e413b83ae363c1dc8e15008a17b46fa802b19520d4c09d814106920f942df87e90f1a1e5ca329387217a4a4c1e88547080e11b42b687770f5e10d404282330496212c03c889a8fd301142f6814702861d243f492cb037e264c67e82311c7222de06380a48c2705140a3818d0046168445b8cd10c2654246b546138b4217ec10a95071ca254540eb8612aa2b08540fa888caa0f0ee470a95071be922de2938539084e0ee4a8882170b8a22a4a8a8cbf198600c445b8ccd0cd217841f2951783ce51c43ef48b78a4e14e42138217115217ec1a088b6aa2b085c2fd83410a4e1044a898df1116f22cc31488b70eb60f3aa89c2170cd222caa88c5a12a22086445484112a123552a88d5091961543e6698cd10b760d041a9822b197205141a48147196a093411a950d042e32c40c58023197e0ee4661804507ca0aa2a86c145028e226c44c8022aa17085c658550983da06c2a83c3e511491f762ae83790fb9541637186210a75540e2af80710a7654061a1930ea9ff043c08a8022a9fb082c12854fb8776108234ec6970d3a16daa7cc3950aee045c0b154f78ace30daa7ac5a70b361aa2a6ec3950226057a557caaf02e653723bcc6dd0ef153ce30f8402a9db0dfc2f454cf8aca533a986c781073d0a8e2b294ec84a74c34151424f84a60d1c127441b8a82315420d54f184d252eaa77c46d0f954dd69ba847a8ef31de43765153a2a61b448a54095838a025412654ed86fe0552a6ed4dd18350cde34683690c561ba440988150ece1d3c19b4c538d1a1a4462954df8aae537aa75c38f049953a62a187cea9cf11dc06d4b118c122c42a72c051039d087e12d82030c5a01e410f54e3a0a6056c7b054bfa97e204a39ac70300d11c761c5864b0ae20fec0478734847b023c11e871d0869537e3809328a9bb5374557817529bd4c462a686ec839709a498841c7838e072c19654e18c5a3122a6fd47b18b55376557816914694bfea6892ff029d2a3e2a98a8e866f09a40ca821d066e0a7aa6dc0dd02a153660e2824ca9af06bc3b1c5d70baa0f3a28dc2a10ec61da43b887c10a361232a6ac4f30919534e101825b043d5346317854d0ddd533e1bf9328a99b153420d54cb866a0a7aa64c0dd091510661fd8418a98f1424a62c5730b21530e2e99422a983126c28454bf8f7a)) (q (ReplayFast.packedGroup 6 0x17d40fa93ed027502d605a80b719e909164c5950c816f02d498b80b5014a02dc1a08353044a09144158ca910ba487c44cc5390a5e149c29a8cc3042a356a42ec1412a3200cc90f805d1a2e54ac661482b92fa02d61a980b7016a029409d83490496261c415952910ba22644c48dfd0e7e1e3485e88aa931333e41198d8a913335341198cde90bb1874a0f482b814a261c1a48353049609141a080b7044a20ac2d58899042a4d346ac482b816a02944c380c306920d4c1258245068202dc1128539028a149c0a38423131220ac011885d1952262c10a8d5507de359a4c5c97500ba2b4242ec5390a5e149c29a885d26ae262a4c4c0b5014a261c061834906a6092c1228341016e089429c81450282149c0a384231056008c4d489889317262c6c149a9995214e429785270a6a4d5ca37898b83b2356a4c4c97b00ba2b924c3c34906a6092c12280b7016a02946618cb5195632c40ec80bd04662174460c9952699217629c8527084621744c4898b0872261a42ec05d15d22b9421c8ae6848b02dc05a80a506a605141a4814710ba26a41258245196a32ac65881d9017a10b41198ae91182262c02e8022848b0d241a989a9049614e41a080b7044a02d405285271b8e108c6c3840b2a1e030c6a6824519be17b4216806d0466511a6e3c3e11b0f35546768d7f042a10b41198b30935302d44be8cd707d20f846f8497b9352256403c897a92fb04ec2e6897d0c1d33d61a983492a1521761a08353016e089409d85390a4e16842d784230c7d0a6e10a8d54816f02d40a381450a72149c211818b006a008c41580a50276050c05b829b197d02de0a38145031600d401189950baa02dc6bf8035028221740fb81b30566344c0a5884303c218546f8485d868205041a48143074a371c1ce8879105b05a4427482b877205040a18cc31bca102c42a816910f902d60a28147105a38241dc80b5031600d401140b5816a361c052803903b254b205accc7014a4c5c67a80b5105520b666380a5017e361c66380a5028a05042938535028e20b4a9281e103b2077c71880391b9e062c01a8e9f075a008c6f48d1b1c821294243814b10b954960a28141028e050ca96818b006a008c6f49525108621be0b4886eaa4b050ca92552d998e02941a98145068205040a38143044a00e410a952d2a1122360a2814711162234011552d828200cc02e8d1b2a57052c4ef5527844a18faa92c1fb1c62548e1f28aae905b4c5c415cd87198e02941a9814506820d240a3824b19ea08cc416882b004600d41128039042a25d2a8fccc30856334aa8ecdf919da3fc46bf551b8bea1842a8ac6650856115aa88c2250b3951be6c38d7f28de3532a87c21516b1542e1269526a8670d041a483a4934b07e430b498d931a26044bc825b1349260612b8263130126364ba943313194ce699c863ca86709b44c24c7d8b9a31f431f53d9a6ee01fa9bdc6571dfd4d261a98349028e050c057905da6920b1a731c045055138e62fb93449bfb079c82e4da3a75a06fa0cec61d274502960528db3033a335c1f88da29b5f0b8c35b4d219a42368a0cec0a51b6606746d78cd70066368c68783e51b4e35446d5c1271a5d35460a2814309920472692c1a9044906766d780a51b66368c0a38145033a008c1dc8da71a430f9466b419d9b4626540528db31972062c0c68d511aee077466b83e51b4e1bfc0ab82c71a5e36ec67280b300820672584c145028e16cc9ec40b788165492052c0a5016e26560a28147286525f61a98349028e050c2f785f5049a02ba052c0a503ae185a14dc3e1155d02966d18cb906a60d2405b85ef0bea17cc6dd8d77049a369c01a8033053636ac9bd840b07c20294584429b8066343c0a088b719ca185c0a580b3047201744a940b7a83a04ea052cd511a1e0d4c1a08349069e051c0a1805d03ea07f41268d9d057a029414b8ce5016e26520cec5e700da08e40df874727d6024c217934d1b4d04ee0128da3004a32e46db813b033a086c01a8d50833b149c29c8427004a32e46db841102760d041a9822b028227dc019814b1a1d009609d834106a608ac29c8527053633442138df5006a542c692802481bf030c205897c804b38540128cfd0fd238e420583e116b1009670a80351ad6172c0c380331a420ec4012806d016a00fc0a5807b0e3e1c94387873f01be0672692c157053604ec01a8d6b2a1637d46688e631a4a4fe466b873d0ec24d5c72883ef0cc638e4a8387e919f934961a9834903ae07640f38d8f1ca217d40e882c704a1335e0a18aae905301b405a807e85370d041a9822b02760a6c41448ad8b120eaa14dccd704320504019829b115a344c05f814b12a201744ef81d903ca079c0938d7f1b8e37c40f98d368537149c29c8427006600d410c8411117e10442938539084e0d041a7815716b2345c1f28d1d0bde1d6c162944b053522fe0a088be99af009401a8033197e542c6588d25199a335c2f7875a99af32b46588cbf0682149c1a7853519ae0b14252950e9a4b170c33481e70fbe1cec3f2815719860f942f0860c96d31624230429b8a4e14e42138341028214d41e784a505362cf44fb8b6916c61a4c0738d24853710446e38dfd1a260a6c5a08629168520a61a08353045604ec1a4882904a214e40a08527028600d4213950b2a22031ca8d89f702d229daa88c1470286) (q (ReplayFast.packedGroup 6 0x33b229cc353069214e41dc8e111b160d4c1a4824d1caa22dc11a8cf9108710bc461482b87720d4c1a4882b049a22dca9488bd07ca360c6788e192596198c9cd9506905726543c4c353069214e63f4824b27bd115e0a381450176008c2d783b9027602dc1a98341028632fc661863f044a07eca918ccc817704ec1a98341031616c4a9340b7816e02d4052853906a60d040a0852f0a4e14d40a18065006a00cc11280bb0f120a6c22b8cb11a1202fc0a589c3129e031c66f8aaf02b60f941f88d2b1ab635446b2445780ca0d041a98035044a02ec3c48033014a115c10a8cac88af02ec1a0835300ca00d411280a50282115c65f80b702862abc1f283f11986332c6a88127195d1e260a0814314c205a44ef4457842a54aa05dc065006a02dc30b80a519ae32a49a081e713160f946ac40b7816e185c66680a506a60d040c5800f031a08946b38ca9042a223205bc617199a02d4052813b06a605141a08141028e02dc3f480bb08ae20ac1128d670f12085468e88490066008a415c353028a05041a481470baa00d40d989950046218c12f82711096213c1258f3328491e266548d670bf607940938dd5219a34fa22bc14b133a347206fc3e31c8d02ee30b8ccd028a051c0a180bb02963474019886f004502ee30b8ccd014a0d4c0a283410282051c4218023006a08946b3821513bd02de30b8ccd014a04ec05b80df0c2e395405283530692094467c82370175037e3f480b48177185c72a8ccd016a02941a98341116e165c0e88cf91c2226542178035044a359c10a8b30816f39546f88353028a0d242938535028e362c1268235016e32a40ef85d5006a06cc6ea8023075a0acc72c84a51a3a121c46240b7828a05040a389e1111e008c019814b1a3902d609d80b5016e02ec06f8e3103ea1f1a06fc0b5031a02ec6f480a5028a051c06f8457006a008c1dc8e0907ca224c0f58dcf28420eb49da8e4288af02ec05280b701be37a409d861d0a72149c2118353068214d4112882b0072079c4468ad500662b4c1df863f15b2174c25240df816a063405d8cc7027602dc30e85390a4e108c0528353028a0d040a381f103da089441580df0046168431f40df8072373c1a08141069e00cc02e8d1b057a22fc14b89f500ee25da05dc5390a4e02d40c68423014a0d4c0a2834102820d3c0a38789018602ec0eb81f503e207b411284570772008c019805d057a25ec06f83ef0536344c4a880e112ed037e6f88d67042a037a22bc4571be2359c7088855881600ac10a85cb27060f843dcd321270d115e29c852f0a4e14d433687b908ae42f43f8878f0bc21c546fe8d5a88af37946aa85e11bfa1704a3840bb90aa02ec22b87b987d20fbc6f244578176215405a80b70bf6074411880a50f12030c32381b708ae3794a8e85e1007e01b4216944688af051c0a280b5031a115c01180a5016e3fc43c480c30a72149c211840b019220ca22bc0bb014a2154336813b016a02dc3e38ff10f12030c1a98341006a089444a840b217a1e2c3c787b90e2a115c6fe8cdf085a356205dc0a510aa04ec05a818d016e1f1c7f8878906a605141a081470772008c01a8033044a217444a90bd0f161e3c39187151bfa337c05d8d08912b00d414d898b15a5217633683ef0536262c56e4855827602d429c8527031a108c05b87c71fe202943c48353028a0d040a38df1081621541dc8023006a00cc1128d671a3a085445f485599f237c470883e1085a31123c4c0b702761e2442a87c71999215605280b5016e1e247f88cab017a17ec0e88231031a05140a38855006a008c1dc8cc3085a032441a4855831a32fc1f7866d195602f40a281471962079c42a80230772330c216889490ab32c40f38cbf006216fc42a942119b2177c96387e50fce1cec3b0819b04fa0a4c1cd833090ab00cc6568cb106820d3c65e82bd052e2bc23c4c0b5197e050c0fa8ccd0c270fbc55740b7816a02940a28141016e184c0eb81f103da215442e8cb1199a334c65f8cbd006217041f794550fca4c9c39d946503361e2423e8293195a00cc07f485d814a02d405b861303ae07c40f6885506820d4c11285390a4e108c9a088e912fa0a6c44c83ef10b925f629c80a5016a149c0c68423016e184c1a0835303da08940eb81f110aa4d04061813b12fa01744c4897e91d338446b38e551be210ac10a840b16c121566638de91c7a38c46e780390bba0fc41f28e291c12048c3648e428c2702dc29c8527016a063421180a506a605141a08141028e184c42a8cc71c7a38c433188e90772165c0118231006a089401c81e71bfa277c56a873d00ee3f82474c0b710aa38c46f481432a46382242ac0b5031a04ec0a28141028e050c4d485d5006a06cc4ca8023284a0ee4799885511d2102ca8f887c91d30ee40a08143130e21f642c887f02da23aa42ac5390a4e108c0a0814310aa21f40b688e89353029405a80b70c260d4c1a08225268214e4293842313122d8456b898b081632c40f38ccc931737c40f38d549313547c4c3840b16b20f841f78e10930f37942158df892fb05140a38023115716842d7863e8c27083c30988ab1055184e01a861291570a6c45583ef199a08546b348ab91564d0444c48ab85360f1c42e8cb1199a547c0f38b0a90bb030c10a840b1ace35bc9f995149057331c10a803885370a6c65f40b7816a) (ReplayFast.packedGroup 6 0x4824efc04b039d27460d482289353089c4d2c2a506b1264e2af930e88e311c424e498b872a0d62079c37701e526263149310930f0d34116498186ee0552437c205044d09162f6886e817b02f4122497f8282540a4bec53f29a925ee0f0946092ef17844c9464180161902130c26113010cde18a833692eb0dd4a2d45dd83ce17724b8c03128d10b7606a82dc92bb00f49c74957806239a24a9c045255125462e6921c929f00bc8ec44d18bf213424a6c04927ad23a61b494d081e7157c07941ef8ba207ba463c1e1259523161c890a48c9b10bc32f85e5046e186c326467da3c21b0436486c723890ab6156867c91830dcca6f48bf8aca53b245ec1fb273d22de0e293da915b0d1c19d822691330e4c5d64895a5862aba449c34d067a067c113488f86be2d7219ac4ab1e190b662b1930e820318e408042d785b20cd416b488d83aa058a33ec0d10cf921d6024935e90df50aca01947c90c7174c9fb484b8de21624381482b852619123e3c487053a2bca29cc04f015d120e02380a488af172c3e3429b8b9600c424140b5816a013442588c0816b218c14d81e3016a029429c84571a42369a22bc0490096115c6c18cc31a76178c4154539808e050c29c8aae88af012402585e102862abc1f284571afe20ac69b48638536078c6d98e11016a0294666804b008e01246c58cf91a7e17b4415c06d02b63c523e3c0310f8d202e022880a8907476414e8482869317b402286551b450a6e09d85cd283604ec2e6937d03c60d4c1a4824d0536029402395291056218c05a8353068225d44b881fb044920ae05a83410692083c30b805b03fa20aa431c05b0c2d1fa601885cb27050a6e1a98349049a369c6bb87e9014a369c0228dbb0286011c0248ce5053634bc21782390e922a0c3cb810707a51fa62f285ed1b251f1e9c3932127050d3e2e594828537179c77f81bf047233920f1c1e3027507ae3058aae83c70294026804b008e0d243e38341074a22343f4834f053607ac431842f1b26078c72a41eb9baa07ac6ce434f814a01342978047111a0d241a9804b04961f1c1a7887505e2075c29a814327da17c426f886f1a6633a46bd8dcb1062376a446c349014a011c1a9804b277121be052804b10ea04b4437487580920292437cd2d03be34ba431cd8303be369a0f5c1eb03c235ea42ec42f157520c611c842f17262a0a3e3c1d706a60d24293853510620294023804b009a01241258d2d1a5e337469d81e103b208cc69f8d2b0f8e3a7c1d68d451a0e351c252842f1a6e121c5d8484f82d22802418c831109700240524849885a2aea14dc29b19c920c60eb80a50096013441885d503660acc425483183ae185c0a18ca9155e36cc6bb883107ca2122425c0a50096049c6858d0f03c2269468e48499c2207746ac48319aaa07746f8413b827637d2411c15b14c504ee0a18aaf027600241a98341008e012c026804919fa363c70a85ed07ca394441181fb04564ab2411cd431b1e33446b5815b00da02cc6db81d91e291fc62f3866107de07743f8482180aa0b840e747e98282050c3c4c72b0e9f288c0b989d08e5705ec0b48a9e8e4b00240574635946e05b455845978aa20dac3764539809a33b41f28cf080b301642cb445b8e9e1e0a14dccf903c23382122c3e908b505be6fe80bb9a4609ea05bc2350e563bfa05ac0a5016a32e4059804719c902d605f80b9008e32aa052c13b016a02dc0528353068205041a481430176091411281a3034218d40c581ed03ee265458485b705360e940b7429b827602dc1a08353048a08940d089950346062c58480bb0c6a16dc1dc81f703f602941a483a50e4a240413a88e4848b02ec09d80b5016e02940a28349028e09140c585d5006a07b40fd81b500460ee414d92bb0a721c9605f84568a73239413588a4853726541a981410692050c95d816f8536031c22f824b27be54a4463884b02de21d214dc14102862084411816d1061091605d813b016a02dc052834102820d240a18789155e02fc122829b042a14e439280331a12052c4a6817502e604d44ae8957115a3592392c143155e029410a813b132a4d3444c83e5283a359a29cc21503ae031c02e8cdf132a4d34036889907ca00fc6b381f5213a35346b785ed20d50a6e0a28141028e050c14d805d2a110a6e0a081430a71091605280bf080a02d405b8d5505361fa401481d706a60d2467688290e4a1cfc6fe8df103ea092c6bf82330489210e33189008f7300c42e587b927f11e2605a80a502862abc42188b71956212405c8788909302d40a18aaf108622dc655813b016e02941a0834900ba26549ef934d19a6115c661823703fa10bc65e83a5073a2e7a421c0b706a60d244248251049a4d244214849816a02dc1a983490fd2055c125884383ea115a3c4c0b5014a0d041a488b719561e2411b823319a632d46af882b874a26323c4c1410286254c0b489648a73258c0b4895088af32fc66683e5198502ee05d80b5016e017423140df88ae037c1f283f11c19115e6f28df107d637b206fc0df1c2102ee0a28147017616842d18022817704ec05b8353028a0d040a380bb004616bc22b81fb2a4d115e0a381450176008c2d7813b0c7e115c0a381450176008c1dc8995027602d405b81d7014a0d4c1a08349041e08940f68539105637946bf8789049a37e445b82351086))))) (q (q (q (ReplayFast.packedGroup 6 0x39f46c254d18b7e16f46ff54cf8bda07644ae86570fd150861b99420a85b50b43f454c3842e4e0aa5fd4bf07ca0fac76654bf9d920fc476b54bd817225ea750c2171d4152c6691827ea95b160c261535586e205422adc55b26aa1292a52c163155d523e2ba839102c509160ed8244a91b01244ce54838cca02daa38c95d10521c8c3a3539b8592358213cc045046a3bfc9cd8278a8df011405b5469808e01829d3c5ed274d51868d283e32329516e14c8217032d4c860189320a88f0a648ff508f882e194a846d08d07c6423aa17c195062641da635c37113252dce5b9862f18d550ae2b993c6a84b156c24e41d1809607426c3c0151b0d4c8699083c495bf18b456f4b6787222d9aa10c7010bd112862a985050941507e1b987010755506e3fc87da873f09b41cf45458a8a25828ecc7a30d2652fa028c0511145372e1918dca9a1715bc68540bd807e02f2320c1410c810e261c491d888f30a3c23c44d180ae13421a0c353016a189c1a0822a8ef30d7c3bc4afd82062bf2117c04f045d50260f381d9222550060be89dca7f7035c26a53f782ea05f44e14383870a0e0c5cc53f382ea21e295fd2ad1e3e3d7411a8f28a55b4afc95690dc89ff15ac2b38ac489eb13fc27a53db86f20f3a9e6c6c522d54ee61a2833b057d4ed606980f8a6b3062c9ac53a18aca0f3a34ccfc502963b8a143c473050d0a2614486989317050c4c5539f8d6e13529c7cb9302a94d660c78226a69326c422489aea38f085c10a8ee4a1db173c2e882be99eb0de467a5015a02a471c16990eca59705d44b74cd986ee3362143c2872741357615992ca8d331a646ae4497892e52c29a0c34501b54ce60ba818502fa272a98bc34506760b12988c03305894b662088b58934b029429d42af855e2692969c34d067e0b12965c2b5094530862a1854118414afe11b8233223d4ab611c9174a553169c2cd86a2a43b3ad410d907e935707844a944f589ea26aa4f0c01313c147862af92b6a3b315bc085815c8477095411d51c5917e530ca67517f845600dca47423b840608ea835cd8b22fd3fc60b48a789ca32b240b48a589b3b1a346ce4c91835a054216dc35905b6092a33cc6790d4a166c9ac4bef9ca232445f74e518d1a39427f0c5d503691a06333916e85d30ba43404d3f801634fa786c00b0012029a340c0d50d020a42756c3630a965292734c55d09393966a1787389cab4b4c4024b678aee2d9a524c0e1149139463458be88dd318ac3744e4384724392720c037044938f61af86ec98bb3174377467f8bfa19fa638c38918251c4610183610e212e061b893fa8dd31a3437446ef86ca1bba3a6c00b003603f214ac0ad0c0508763a68711052a08725bfd30103a52b9e5738c73170218b46504ae796fe18a45734b7f98e22dfa080c37d020138a61be835885ab0c0416a4c918d22324270cc68308ee0a4214fc283053d1a160e28393261111e623c86849c2b1a4c2a480e52919384638194109c130e34a5e4a4981ca29226fcc18b031a07fa6f2cde5178537d60d082289be30e441b783aa9bb70ecc6ed468f871a0c8c1d346898d121a3c2cc4ded8d220a826f2cccd1945045e1ca81169bb7011496c89529bab0c8c0344dcf867e0e926e5c1c507224afa6e3c5d3267136ee2e882289b6f00cc07b4db38b361a926d3c0d50521368e2e786a49b3b1544a464d938a56108a67cc37919f20ea26c7cc131b171ac464c4d87801203e20d8c37903620f3a6c1c3790d3e15741e740a3872e028a6bfc55b084e14c425240a380be028c024815e989f140c27d8c4e9aef18246bb8b5c860f0c1c18d8bfe860f0c1c61e4d7b86da4eba6bbc4fb0d165282638c62f18e1084610886e89adf17442e782c29ad7174c31e46bb8bfe1aea6b3c055049d359689e907704363ab26afc63d084d35662ea863c9aab07241274d518b4a18f2683cd07049d3536089810d0045351e6a2805504952b463708ad09a8b09441258d438bf6509269fc009015134ee6098b2503722f0a67cccf9117d34de35894ac9a6711dc29d4d2f86ee0b624c5c285131506c615f85d5036134b61b48b5c9a4b00cc07c4d218a9634824abc40912ad348607184fb0921346e1c892c2822f15dc08b81669a2f17f435b4d13870e304a685c6b108da139408584ba9a0f17fc35b4cfd83d2437a67cc2b7054533d62b282a3056e0f3a670c0470096092a152c375054a3382678c0e325b533b62d485af0c9d33a61ba8d2499cb004c0e74ad3a19a2b4c0af4ce184420d6266fc163009e4b0a66ec37519b303bc0a8405f80be00cc0a84a019402089266bc0490235334e1a6822499a317c435b4ccd8c963212155c2ab06b1332e0248120998f094412585fb1987012ca124cbf871e4aea65ed17522e2196c8b94cb983fe012c9e64cb580660b0a658c2b3044932be00481ce995b04540b04cab869a0b124c3c375130e0af2654c19f045131162f785b697631484298842695cb06445724bad8a3e50025c9c0e901de008a5b3d4ff02c52c2e1ba834d05560892182c1b9060a4352584c34d067e0d4c56b4af1869a0cfc15f4ae982c64b8409041b1857e0b0401b81b095cf18ac5b34ae5850e008a56cc24d15a6094256bd2f128120d62569c05128492b4614483589507167c2cd86ba93530dd44d44a01840e02a24fac1632586013c05449e18036) (ReplayFast.packedGroup 6 0x5540df83d1155a19fa328c6511bde0fbc716467f8cfe0d441a582f10a5a14cc26b86b88cff048c1a8834b05e219fc1f28d391b921b8436f86cf0d6e37fc2cd86a30252126c68a467f86a20d2c17886e10dbe373469e81291a321b3c35b8e1d0b36196624d86a28ca30fc41f98dea8baf08d45ca43d183ee0f440aa44d3a672134c0b981691451134e552817b13ad0f461a1834b074a1b7c38283579bc61b2473d41bf837e1cbc0fb81bf07be05541ab81bf03ee0f7ca6a8154837f055400081f703da00d40eb81bf00920d2c1a882b109024e0426583d105e64cec26983e51b9a04cc68c44d39b9204cc68a41bf806a0d2c1a881bf05e64e0408f83d1090312041f483ef1bcd120670583e51bd50f46296834b018e4b0a1abd4d11ba506fe0df82b185620f941f58dee8563383c1f88de6837f540c01a9381016206fc6e68da91b0a37642fb8e1b0cc608d435c82c9037a1d1c3b0940e837f1b841f283e90d6a17dc2858da51bd600d49c080b10b12031c0df8d811b9233bc1ce897a837f198c739415583ee07ec1a1834b074a1b7c3828e60800307dc0f681fb03ae0d2c1a887870caa00046eb8d8d1b6a06fc6a081551c260ac40918e5d05e626ac37f4155800207ec0eb87870caa07dc6eb81ed1b1a36d40df8d41270a01142f689531ac24e9c77f895d04620b240aa84a927fe395a158c00103f6075c3c3865503ee375c0f68d8d1b6a06fc6a086e1056233ec119803d12ba06ec9d885db05920f4472e42b183f607b40fb80011b6a0ee40eb87870caa375c6c686e306aa14dc1ab852d069614940c5921f049a395c2f38235037a0ac4166867f1cb90ac672b8df31c9236d429285330baa175c7298e5b093a120432f8bb8837f1b8c020947d05963bfc2ed81bb275a395a000c001034f14b41a594a48003075c0f681f70f0e1d0c42587e5264e00042ed85e3034e540a000c1d703da07dc3c387430caa1b8400082b1118e518c1648155037e17f41e8c4d30d7d06fe9c281d70caa3bfca3182c9037e08c435c86e309520f4432841558592075c3c386551dfe4e140fb83430696149432c8ceb1bba487c1d28dcd274e12a443a815518361e5e0bd8a348cb3075c3c386551dfe4e149d88d031ce2487c71093a7095221d40998d26856300040eb81ed03ee1e1c3a19385006a0ac46c283d1252612a43cb89850cb11e5e6c280491cfa3654671842b1016362232cc1ed03ee53b2158c1ed03ee35f41ef94de834f0d441a581ed03ee0f7c17983b9006a1b8c37085250a66062c2db8d810bae069c6cb894f1a1a21d406784c92731000632c83df0cb200040eb81ed03ee1e1c3a1884b0fca4c9c32a86e3100e01141588797046a19463288e1a8f2f1e5c1a1834b074a13761ce8b9a85630d54370834b046209340de85f705921afc6f384cb0b7e5194707847d0562137468c93531c39201e0f681f703ae1e1c3a180350316201c6c2803f19c61e5c024834306960e941ce8aaf11ca018404b8d4c900f361401f8ce30f2e0d0c1a583a5073a273232cc1ed03ee19643cb880729bd273602481331a1a21d499d88e500c2025ca7f4807808a1b2471047979b9a01146be465983da07dc32c872f100e1cbc4e687971bc1273639782cd0da63932405c0c700c119661a8834b03da07dc17981d70f0e1d0c32a86e306aa202c1258b91139a231c11a86591a0127363718ce3046e19646ca480b86a20d2c0f681f705e60d544058b91243e0932405c1d703da07dc3c387430dc608c44058d99046a39c432cc5f90cb1202e0fb872f0f2f1b243638dd28e8719546bc8da10e8634c43648dc30da636c409184cb1b524e6c35c478783ee07ec36f87870f2e36d46d086cf1b82175c3648dc30da636c46d2932d0b7e11f4a32849b005e34423cbc7e30f0e07dc0f681fb03ae0d2c1a8884b1bae36344e68e13008a202c35787fb27620bcc6a087490f2e4e9c25488751a3e04cc6eb480b83f607b40eb81f70fc6212c6c68787139a384c2f680451cba37440df87490f2e4e9c254880b130b17dc6ec480b9b1a0d541a5824d1cae202c3cc8cfb1c6a031c6678dd706860d2c1d280bf073a26126ecc6e10d6937460fd8e5d03da36343718231046a194472b49cd83f61b8c29b83570a5a14940c583b91be6273472e867f0246175c7248e5b09ba00ac66749cd83f607b40fb83b91bae1b8c370834b06a2062c35782f3135616dc2eb86c51cb526ae6c682cd06aa0d2c2fc824d1cae08d45c8484b90961b8c4d58dc928aa4ea46ee49ab87721b8c29b86e106ae14b4292818b135619fc2db85f9139a1b2470049cda8aa1b2473849ab8baa175c4d585e30d9e365a4d5c81b0d9e399a425c6e31cde540c0568231139a212c98594de90971b3c40d89ab1c2e379c70e92c70da619b47078e251096382a4d5c6e113561d243cb93a70952374436494271c013746367881b0b7e1b4c4bb86c92166018c7268e451cf6212c73a49cdaa061b8c36f8dcd1b9216fc96389770cd24c046e88de31bb21c0c4e6863aaa0717842f18d848ca317dc32854ed9afa537e3648d98a9ab1b4c3638de0a9a31b247264e6f9cde386ca2a8de69cdf1784a688ddd10361b3c7328e6f1bf616fc36989771c9638fc4258e72a9a3178433194550c1a16eca688dc91b0237dc36987991bde381c4258dea9cfb4e1432a88c71b2a)) (q (ReplayFast.packedGroup 6 0xee436491eb07e6479a364c3eb07ce47e2053c835014e368441c40a79b42029a234c2170fd102ce10b94ce814f21f41dc80df014e20d46ee81d701660f94903883b1bc21b243348ddb045222ca059c0b3014e20d47ac927d19da49fc21789230cbe37820c9c5750a7502ce00880191015029e05384690b5e16a46d0864f24fd029e2348193080a20d46ee81d70c8e029c063845f016607ec0fa824f10663cec7948e831e2e3c7c9fc804526f520ce323842f255a230a059c0b1106a3ba49028f591bc200ac01f806d085e08dc490809302fa42e2053c3bb0326107c1de8627016a02cc29d8881014e119a059c5af0b421b7c1a183550002089431e40a7803200742968575014e232441a8eb51e5202cc41948c9803a00642ba80a70a5a20d44648e83017220ca464c52d106a02fc41948819bde20ea234c83507720f94a5f8469229520ee2338dcd241d11a641a83e50b5e16a4234864f241111a63318469018e3cec217892288d302fc41d41938326189c05a846890fb0ee41588e4888d316844d584688327064c2d785a10c7618fc98d887d1192430a43ecddd106a075c010801103ee07ec0cf80f710fa0f94364487da37e04cc7e741938b5e168431f863b06fa064c11283470c4e02d42d785a10c764c6c06386df106a0eec1de88c90b2a118485285570a7615cc44083c910f9220647681731101232631380b50b5e168431d86df1b9a118241acddd03ae16bc2d083b9004200448f488c9220e07c40f681f5234e4564853923900620fbc91588f10e7a1c8c64d80b1018e38347a38ed70cd201b410a8829248248ec03d84050292052c31d8fbd0de220d407c4c9b87723774464910703ea48e471691e888d311a46e68c9a91e30ee44784e0d81623b5c1ce8215296237f2552ce3f12b923261dc91e90b521684464922b07de183c91c48c98772383c70688c9018e3872464c3b9154a429c6ee8f471192469c0fe91592472231c3a2873b11e337f476b48c9877245641dc8f471c9a2a94853823311920bf41dc8ed7073a0854478877d1165348e69182769c9b0ee43038da1247138fe32b8dfc954b0ee48f48ddd0b5e16a40fb81fb234e48e48ac83ef245638fc55286630c9e48f271fc3b923d237740fd92391c5b0fbc91583b91c1e383470ed2411b9a119a552c0c7154a3d1a705c1df2221379e8ac8de1a2e20f948a54ddd802200640324ddb8772376c1f294bf0432481a6edd0bf042e49f26ecc2151dd520e641c91f707ca496241cc3e907c2481241bc5a90b42185241ac3bd1cd120ce6e6883310720f2441a4833951e15cc41b92df077e15544194dd7872e4b0a6e9c55529f5374621589289b9b0eec1de85810b0e14ea6e4c215299d36be32b8b469b4316a42d0860e99570dd40cf8cab25c5365e1428375295536162a8949d0b2d36063fc866e9afb0e5c0b14d4184be19ca69ec5850afe4b7a69cc36d07552436345890c9a4f121c1e24d1f8cc602da68cc59b0b4a18fa552c39d2979292607280e113d525ee57980e313c51f9e5248af48f33012c4ce46c98bc202c4364879907d247dc0638ecd22963cec3f390fd12ef00d403e47e780da00d478a815b05f2408a3ccc6c9006a4a2c4bb91f70d924d9479d46c99d9a452c0fb919703da43f405886c907d247dc0638f3b073a181c4bd46c983da43f48a581f7232e25dc8fb879924121b249068e39240e109410c85bb081a1f9c5ac49778bc202c40638ecd22963cec036897703da43f455781591e2925de8a58ecd018e3cec03685e1006a02c479d8aaf02b23c5403e90fc8fcf452c01a820f016247dc4bb866d0fc61f9c9c28761154a09fc79d8047073a465c0fb80648c1b17043064d1786e252ca68ac5750b1d34361b4862b0a861bb2681c2190e8d1e2e391878b07893406305860714dd07a60f381e899ef154c2c64cf380d20e941b9870283d331640f4913698b346cc0f291648c3b18749e2863a961f31645918607161d3166304860b18b133be018946499d7155ca10435786ae3982673c52d0696487c44a4c45881231e23c3d3f50f0d2e6e10c8b6a954b00fc21692cc94c711b4a3b92da945335144ef43d18dc217fc6d7400187a20004296834b294a275e01a82f8939b00dc73549c7989a192c62f49ab8dc61b7c31d494f8b12208e36f870287a30d2c4d580470a5a01240b3804b129e00044e383d107ca34e41a58355049636046778da50466078441143d1929e26ac023804b0092000400c83d10c2e35021e8c9c7069614b40b386e30dc214cc0c583d11b1a338c2e885b70be217bc26f8d9910ba36521e8c9c706960d5412586e30dc214b41a885330316273467d8ce70ba216dc2f885ef05f6137c68183d11a01273637186e10316056c4e68233047236d46df85d1188927361a5835504960d2c2968167150d271e2928343261e0d2c1aa824b0a5a059c0008cf31b0a34f46628da90466056c4e38a63029604b40f08d191b9a3a7c70949ab806a000403249858312376a4a7c0010d7f00d402680648c63186c32d863085df1b842ff82ef0d7d131e37084c690971b8468b44c78bfa131c35a48079c7e382c90f8cf68f0f1b8c1aa834b0bf2487ca9047478cbe02da3a1c6e10d6a1adc25482c90cff43d49d345d789961ad21e8c2d3096a175a0dfc6df074a1c120aac6e119a100060f681f70002) (ReplayFast.packedGroup 6 0x183c0088705014e15f42ba8e0f105a16bc2218937077310e448a40a79102154c2d085b311524b7c352865906a20d0c00088ed057900662d080110b6615e442c80a718b2142c6ee83b90aee157c079801912461a94454485980220614472483b802220ec42c470b81be00442ab81930b2220b42b982a3298222fa2d7c01111d605cc43f40198e16004600c893f077200442d785a1264a373498d93550c7632a4a2e89cd045121b618f936290bf3cb4721918e90870e3c98446c98a0215ea008c01110da00640be893e896f1c0c5c0401180224c9400c846083b7419c0ed81e503ce076487741db9c5a076c67e43bd84de19d21dcc17d10d900466f78019127e247c2d485a1077a18541de81fd077a07d400888ab236a47ec25b80390b96075c676926d077248bc88a804522ce3bfc3a2873b258a3b9225bc8bd077b16bc2d0863f002233b41dc922f24da47ec93183e51086459a008cda1077a189c67680110cd24f42008cda10c4e1b2425b83bd003224fc2d08011122a22cc6f09513043200e40da8d8312560efc76543bd99da49948fc83bd22c912de45288fb0c5a24021dec6c90c4e1684008865f122a240445983bf042e24ac01c8d8303690eee10d821522cd0ea60f883a4827714b41a58894824b000401c82171b5900762088cc8803333b42d785a10772037c00c87010b0a15fc2c4801d0c7a374c364813b25be385c7328dd11c7500860f890cc803b037c00c857f0b0a393200cc5a90772008400c85b3077a007428f812506de37c41d5838d0d6e046c26f8e5a824b00742ab85530b4216cc3518ced0772037c2aa85af0c861b2443c92531e024aac91092af0856102c4868924803b217c2b983a911c600841dd8193003204942d485b30d6a12dc00e43a987760dcc00c8011071a0ea4191806490bf16441dd88c10c4e1b7c06f857d016a4b7a1ddc0df077615f445485a10b661a9400c80111cb90eee735947b0b5e168401080190b2215cc2ba811d077618ec72d86c91e023f8c82f814b10bd396e2d485b30d6a0dbca0883ab071a396a1ddc3bb084539aea3d80210032004407b8e5d954a019232cc0df0b4216cc32c487d90fa18ea72dc8e3003b00642d4933f003a02bc67683b9256a495c8328f6f106244c2464c54908da03948ec48a9919222a2726c019014a4b7c1a1835500020892716d0d503ba44ea711d1bd073a45ba120c36f0481387632c82bc925346cc8ca83e52349247e494891e9bc30ee4224916522920f948ab4929887624a24d5c36d1355375e04f8dd696170cfc170824a92eb027c6a249378776378243cc5af0b4218f42aa85830d9249ca420c325161625d2416c82d10f22102471c8e30d6224da707c3b91c1b480c91b83e524d5090641b82410ef9380e00083550686089a6f7c5af0b420eec21184250ac218f26f0c563084537760c293f298b3143405341e983d231626edc43d07f652626e6c02100220dec691d1e101fa054220cc43d0831326e30491cc954b0c9403449ab863e50624a5c35f25c924ce2ae849e92471b7c0a0856525bd2486142831f071a0bc2478c43b083521e6416817b10f1232646488f125bd217e42f8107108123c670183b91c46050c2d485a1155e0f943078e5e9193232436f868b12952326499800106860d441de84a511920afc476c90707723894703801900220f940988e6091930084008950101ed22a61dd83bd1cee39e429d482d82e620b20c9c5570dbe0eec1de819291030064052487da63a18f241dc17b11d5064e0a181928d93252c36489150c5e22ca364c6290c5622a2329c1e703b2446a06fc907014f16a42d0860f014e194c1f183eb0d9221f46f983b901be373441d487d814e13f449f4833872244a23add15d20f6086c75846d386de303a329cda110fa004400c80a70eb6018400c801100ca0ee47649147016247ac2d785a903ae1b4c84d8dfd042a1cf43b0827f04ee198c118865323dd1b4e1dc91eb03ee1b4c419487d8d921d6c05383b9003200441f8806100ca02c406381d722b63d2476c8881221208cc46190a903ee21f2461c2151a464fe2440c3b903e221f609b91a8906f0e3c9cb46c9814e0ee46d086c907c60fc41f6922c8eb7029c46183e710fa1d6c36483b9106e51841ce91488eb7220405388c307d621f42d485a10eb6183c1ce914c8eb7031c05880a711860fac43e8ddd03ae1d6c41b81f1229a3cf476790ff00da17b40b98f148eb7075c06385a9077220cc75f8f2f226607ec0fa875b211a439c8cf85ed12ba195c7b448c380320044032887d0772230c8f588c903ae23b48c981f703e2451c84d90f90bc622040638f37154a3b22476c87d07720e748a348c390fa0ee446148c990fa0ee405386c91187451c41b839d232521f643e888180220064030487d814e0f8c1f885a90b420ee443e839d0c1e456a43ec0a707da0fc41f185a90b420ee443e922d234a07f430a487d90fa029c1f883e3077244d441b915a90fb031c05880a707e20f8c1dc887d106e3b647a4802b00da37740eb81f703e242a4884821527f200f411987390e7a1c9c391809102da01ea41bc1fd106d21f61f883e30b5216841dc860f235120ee41d83e307d6486241dc3b923ea0fc492548398aea15642c748358b8a530a419c83307c60fac8cc4833877246a41f891929017456c1f891468d93))) (q (q (ReplayFast.packedGroup 6 0xbbe00081e703c2353a02cc01d02aa07c403381f10a660bbc1e886e306aa14b41a580c706920d4402c84df02760ac42c4850a86a309440e6864e8693012c1aa834b14510bbe02581f106aa0d2c177429b803a05541aa834b053635e40f8804b05de07c43cc83571a210a6e1a481dd0dbe0a6c1a8870286af049c69843518b1236c41f586c71b522ab46e1429b868614b41a585250dbe2254a528047018e01840338cbb261e003401992d11a2236940a5829b143e25646e083250646060c09a8645199628c42828db0869300046a9401d86ae0554a25801d06920d440008d791b5a354c6df8da50fe232ea1abd44b003a36d21a8cdb51b5a0d5c6da80011aa635e40ee85e31b5a1b846738da906a2358433f865509521f8ca13860d1b86199c3608db9101237021a8cdb51b5a339c6d480011aa635e437082c925fa370c36086b11b824e9c3c98809264e36e44ab8da486930074a2583510a5a0d2c6da8dad069222541abc3ef1b490d26296834b243e49c41a482e129490d46a25801d06a236b46df83571b5210ac626435786a207c4296834b0f8652921a8d3f5069336d46d683e91b510afe11b82bf19c50bc60f381d91b190afe29b852d0a4a14cc1198cfe848b0d541a5921f20b9007600e800106aa14dc1a185250dbe108ca88407d83e201f2092c1f104950076a25815500020d541a18227003a355c6fb821716be04942cd8df303861202092cdf30002355c0f38df7042e17146f5866d0dc21b7c12281251bfe1a940628293032e1cf43b0827f07361c12122c0011aae37dc10b8deb0a4a14dc21083550686089c1788b58824b120432884c70d82380200ed44b0692149429b842100020d541a18227024a00742ef85e3048a0afc2048b59042e35cc1e88d4e857f39141e88d88848b0fbc2408651098e3912092c00106aa0d0c113944b1ad2091471a401d8b86149429b842100020d541a182270cd20afc1f283ef0072049401881e70fbe1ce439e86550fda00740928ad5286e07c4403895d1b110afe00083510072102415f8b5886a319a42e18031042e545a1a4c0010dbe38ec6b68e530cda00c42e581e707de0d241a892c70fca4c9c39d8cef033611f441543518bbe178c03183d11b210d260088e5300021b8c37085d91cce0d242ed85e30b6e06346c84349800235b42e58031258e1f94993873b19de1a440cd42f1881a330215fc21919650a5e02588a2848b085c2048b6a845b32045de864b1939069e4e38ba882ab069c730944b02a9069e0d38e25052e055411683d11b3609140008d750b82069c71287430bee39cc7318dc4845b09140aa835506960afc024822d03e20bbe170806705f2277c4ba93e8845b069c7128d9b008a09140008d750b821b8c1aa83431b8a0bbc1548e731c0e336c112822d0f724fe420287391a320d22177c1a7052e389215fce7b034e389429685331a96137c25a82bf1b360a5c3fd42bf834e38940aa81f1161a0a5e1f28e06848b00046ba81e71b89069e0008d75048a0a5c73081dd034d0a5e12288591a52075c0008d75068614941a885330be64fc473c82c5053a381c252848717d509160008d75048a39840e08e7319b6070c3008d9b1b8a198c11a80bf02dd09162f98e0702aa00046ba83430a4a0d44299804d03fa26749f88d29058a39e425287c6834f4fd46cd41559bc600046ba83550a5a0d2c1a885331b8a07940aa8047009601340248d050496366c7128d4b05e208cc16588ab1cf6137c25a8b9482ab378c0d3824505de05540008d751b8a07941a185250dbe0d4429982971cf20afc1ab81f5133a2bdc252939486af1b841a5835105e60bc42f885d6852f000437083430dbe0d4414b42ef800235d437086df05260a646d18e7882ab09140d3800106861b8436f835102aa0a5e2e78e1d1b4505560aa8e7b1bc61b1473c42459bc6069c12280011aea1b7c1498299052e39e477e8d28848b39840d38357024638942f080011aea17046f18dc503ca1b7c1228e0700620f940cd873f0e761e343f28cef270e206c23e840510c639b2122ce611bc61b3c73c41a7848a366c9fa86e10a5a14cc0d38f8309a9069e7278e2510fe069c6f182ef1149091672780011aea378c1d38d4b07ba389443f824487bb0d2c1a881b705e2212c6a581b71c9e00046ba8de31b8a079429685331cf6136425783dd03fe2bf21d3ce4f1bc60e9c1ef88a4874f378c6e28e4f036e0d0c1a583a706aa389445488811ce6093411a887f09b922ae00086e115c6334465c48a99c9e378c452c6cb1cf522060008d751b8a07942fb874310ff0f8c703487980664e0242ccdc503ae00046ba81d90f32366a116ce071cda00046ba83550a6e0d0c2928cdb045a109c10d92d89077314c6468bd8905b11bc282849c8f6b0dac03c92fe8e170d3419f82bc82df079c10a816e8d470c5c18d8aee8cb329244bd45b3802217540ce45af801a4f9a2d4c6c524dd16862d085a91dc2102476645a9881a10448fb45a1a4b63bac2059206877305d40be89c483271ef43d340df813e0e5c99b40a7872e1ed200cc5771bad00464838019127e037c00880a70dbe064c4168141124634f42be870a814f16a42d0860f003224fc2d780df0b66029c28486a30ae60ee22d7c0110e090ee606f88a90aaa160c2ac8e0f1076110c1dc40a7803224fc06f85a90b42) (ReplayFast.packedGroup 6 0xb2e3bd82cb0b8a4002165c2d3059643523bdd1430596403239bc017003e046a19cc00f071a2382150c00f071a23843e1813f0e6e1b7419c800f071e0e0446e88b911960d94141820306061dec3ba88190ece23a4150891b01c24c9443447c3801e0e444434737801e0e44443894702d21f1a2b5c64710be08dc11a8f20867322e43f285b5001e0e342d586b70d0e0cec19c85e90aba2374348892e86730e441c6838f0d0e33ac49d83810b6216ac0c683a1278223744708943110e232c1b082830606096c09f856b0406450c86a913f1b3e0ce411c82d30e6e0572007c01d001d1ee641788b5116218a4453400f801e005c3dc83730f8621dc1d247c38f721fc40c7819106e60d6405a86271182050c3e18845113621c23e1c373074a1fc4415818b103602d23dcc5a30b6a1f7c3e187e310fe0db41b883a30d4a062c41387b9107a18ac414483d90ca21342a9817902d220f444188c50aea031c2c8487f8fc61f0c3ef818f03220d6443f818b028220ac40dc0170286007c40d811b1101206e191881a9103220410b8d09024e34aa440cdab1a1d21fe007801710ef0c9403247e3831e06443f1836d28160d623f1c7c30fbe063c00b81910fc602941ac48599d76052c7cd482b801e007c07b47e3874622c42d1818d0b6a062c35287e3232244bc869866903b24a8c0fe888a8f8720ac0c5818d03b6075c3e1484d90ca05f449c482f905e25043168916905f18bc31589109057225c43f8df8904f209c10d8219210d209e75282171d751f0e2d585a30c291ee63e1868d0f71209604f824a8fbf1f7c40d481da0da078485f481b801e005c03247df816a4bc41b6837110b222041d1881b05fa16c42d585a3001e007c19193b30fbe213444e88cf02d205f443b88d7118a19fc46980c70c86234421c807911b2423c77347df8b4616d435280b525e20d6c2d8818b0fbe2074413882b104a03843218f86904f062c86947df908a22d43ef889f0aa20a0c3468c5c903b16c42d1881d053a3e7410a882b104a190c745482582d205f4411867f0d1a220a40ec5a30b6a1a942d8881d0c7a461240ec5a30b6a1a9410a8f049037168c007801f0b6a062c40e882f104e225441293b30d4a206c0708e8d1f1208547cd4825905e168c0c685b5031620940ca86a51036422c86481e120e5225641785a30b6a062c0fe86a5104a065440d90d291234254448913c910316c42d1800f003e062c440863d01ee425489e8fa70fbe224610a8ec2910306340c5887f1bf2076c18b889090ff16ac2d1860e9097003c4254859801e02c4425c01700c120ae34688649053236434689409047235c3468938903720f4346882e90130e441b992f0900f0dbc0c7818b0449201647a817b10d11fee2d885a3263a0dec31d93588fe3050436f837f25e11f9646e868d128d1f8e44e868d11691f7e44e80e110891f1e98d88688f87236c348892c8f731a2c46a42d585060b523c9c43d25711e1e2f99456833b09440ce824a8eef0e44a0f4743879252da34ec6dd0a921dda33fc575098d19461cb90a48c1b0e5c04f815e8bbf095c40245dd8d2212322eccccb001a4e022d9c2050b65175e10293370b67092c97785b304490b3e2ba90a50022058a111c22104460d62165c2cf0596438a2e2d00d059a3fda2dbc21900fd14de96492c28a230dfca1c44dd80a64d3a1ecc57307b1131e2aa845f0b21004600892b0890f00445b3448180224e3a210c01115c90f760088b9287a300446a643b980222b5a1d3c01116110676008819c86af0044a7f435180221a72078c01101e108be008822e869300449db434380224e8a178c0110a210afe00885b68047004401142b1a69a169420142a9a9f214220dfcaad09ad05560aa81bf167a18a45a041bf8c5e18ac5ef415597c22d0c3168bf2803b05541a5801d037d0a6e0198049019e04846b180fc837f0d0c0df42458b9a18f209dc04b03ea267202cc5f503ea330a00ec1552896007402c813b1c2636d412280c7008e00046b4806700c2075c0f88ccf0016363410a8df30bda0114a1642459b6a384c0008d6906aa0d0c296834b0a4a333c112930f2586085444a82ef0b1239241f18df282770164a25801d027633ec12280b91b69091602c944b003a04ec67d87871cae00046b4843706aa0d2c6da93f5049a0bc415f8d8d1b6a179c4ae87450e761c8401e80011ad20d541a186df199e0894014806d28f208544148d0327f20fec03d8d85167104ee122834880b30aa400e80590f0e0d541a5824d05360d2409d429b82aa00743c3805905360d444a782b086a30d541a58787049a0d0c296834b0a4a1b7c98783492586208c38283f90dfa25b40b4895e869301344d642ef87723fc44fc42b18cc6392c1f88dfa85530aa40aa801d129e0ac2154c29b00b2007415486af003a0554296853305de1ac462b894f09a90bbe0aa829b00b20bbc36f8c0516260c8c38242a985de00041548351069217042df8d5686a30004370852d0696353ca5282e525fa32dc2ee8d948693000429b852d0a4a14cc1a48d5b0e86398c2fb8d7086931b84296834b0692529417292fd198a177470d43498a5a0d2c3a18e630bee529444a8049018e018466a800b1cb25212154c0010dc60d5429b83430a5a0d2c29286df1b3235cc71080450b82225415480c71ce24c041128d5f08c5)) (q (ReplayFast.packedGroup 6 0x20ba20ac179107d0fde09e890500ee24d422f83f9123a249c2a7882d0f350ef60a488448203117c9df4077909a1414498886d082a0fdc6f8810100ee0ef4071894911761a2c3184415909a14144988101109a13841de8415109622121dec3bd00ee15cc2ab8829086e164220ac169020101de03b857307ee131c48e43f7909a141449883bd82022134436870109c2212c4a4410182020ef442888610886215a1dec86d077a0fd6992891c80ef01dc41f43bd90da51ec08088510872215a080c84d0a0a13841d883b30202219442d88511052219c3df87a107ed040642684e107620ecc08087bf0f420ef420a88f907ea181c4894415a64a21b21dec1010f7e1e8442684e107620ecc42883f50c0e2182080c07710da213428284e10ae60404429885b10ce207c38084c6820321b4426850502024c94485410190da15649b480dd109a13841d883b70916123c2a4868719d64c9448c407790da213428284e10762040421f884700ee242c244879d0f76207448c83bd0de633ac42993690d0e03742474077908e10fc436884d0a0a138443784890f3a1e943cf83b1076a01dc2a7841490df10fc436884d09c20ec41db88290a8e21bc3df848b01ba52bc1de8867903a219a437c847087e213427087a10911211e436817928f62142414c54710da213427083b1076e0ed44608ceb0c4e1a1c0c9443f820220a421f88f8905304042268445121104064268505020221b40bc879fa8f6216a080c17902010ef62a5884d09c20ec41db80e309150406432886d109a1384428886f09121e743cf87bb0fee20744338701118220a408086270c0e0ef4423481d87620edc40e486f90ca21442228856905f20bc4a4443f887e23f2426c865082623dc2b9886f128a2474435884d10e22522426c84d120921c62ab87010b1d21be2b985550b1a117c432883f02f221aa436c41311ed2196209947b11ed104e209817b10d520b61d88e048827104c48e890510da20b4432486da63a251448286070a0624c445d80f311be1ba4432d31b129120b627b882c8f370edc1da88650ada1f2c3cd4869812e03c49ae486587620ecc303844307e920262b988088f53007429d448987620ecc1fb44138f5225120c9c413032612223d4c17b10d64c6c4a483b1076a18a42a6835f131220543d4841308962192417c3b1076a20ba426c6291099219621e88fc909b0ec41da844b1b09212e2a883b1076e2d243459392908b51ec435483d8ab216323bcc6290ef120d63148596905f18a46c2482d87620edc34585492726223a414c3b119d61a1c24780dd295e218240ec68b0a921222247c48f0a1e1242329c65310391a8e18e86a2904b155c1e74823a78601d21ddd1c7077520162ba87b586ae058a1cfc35d073d02561c983230129190e10580748b6b03dc4c980fc8b63027c12745ab9b0220522d1c5a301c2039451745a39416038c5eb41bb846600f40dd448783da25da167c5d30c3e0afa007c00f059d004600780108903003c24343dd801e12021e8c00f07b90d5e00783d086a3003c1ab42f1801e0d42078c00f01e108be007822e85a7003c17842bf801e0afa011c00f0045063e02094168317147c0b1401f83ce3e32007c805105e212c00f82d3100a16ac2bc800f031e062c1c085b10b46208c2da837705b2190c8c48825105116d62d185b50d4a1ed48c848238af2003c38347b5830a20b447945ab8f6a20bc402884b003f003c00f85ab11ea095c46547b9893214223dac2d3105e20144118805105e0b4c00787b50aea156438285a30b6218f42c891890f72117c4254823801e23bc18d85a30b6a20d4286850b01e653e435288230656450241ac8ff0a061c1c8bb482f900a003c47a8173110d20b634688cc801f063c0c58381001d2016402818f03165134007482b86f21aa2412c185104920a645088f30c5e239a412c939115e18bc48747f58c56111c2a187f4903701b419c4819862e1a348eb480988de141426c4807872e162a0d1c1a310dd1fee2b083ce85d700d40ff42e785d60b9c1ac403b819a00ec38747f18de2218a3f2c28b29cd1f8e2d6863e817720d410b80ba8dd30c5c34694a10dd11f7e1bf93a08f8f05840af851f2591048600680090241175e2eb89c302f6299a2ebc16902e627920f4c1e900710a361be86df072608141a0828d0bad0eee1dd8eb28f6b0b4c3fd42238002088a318c54f0f6900be0178d268b7716ec31841918aa606423e1c03328a10f6628283d88f330e34436477b8aa620b23bac1f10f310e9e1a383a6843b0d8410e475599be2ba216dc39305b512061bb84808dd30d843744737861a34da152c00105490abe00082ae874f0d541d345c588e6127a2d5c8b90316063c1c08807100915ae2b58f6d046644b22c5c6df1c510e061bd8224867300a49ec938285a74c6c402931b05a6221c0b4886885a7050c36f880885a32abc303929c857b080c32587550fa10a862ba816284ab33dc2a994a884270a0c70a41918ae614142c5418d847208dc86d401f831a063c1cb8824802f132c285400f86720a84007838f071a0e441c0833b0b56005c00f85b50d6e22e444388cb0322046c0c682cb064a0b4c44b4191910e04fc101818d0322062c12a8897064a0af439b890301ba041418685031ff23fbc80d8d3502720b44109872d0ee90b4e0dc81051fed) (q (ReplayFast.packedGroup 6 0x5f4a7c89dc91c318b450d48df8c5e329a46ec7491339236e1b8838122fe4d5246ccacf299a29fa338c1a111510636338818d1e4e08d478e488b8c5218b453e4671a2d2445c1198f5684c310f4338425984b202c413043b18cd6222a15cc3630761000615c8000900b0e5440248c989ce2322017c5c7005d22d6192864490cf1df4102838f06820dbc45a42bd84b60af2429ce03135111260f08d1e822b11246348449022a11046244449822a112421d8c4c8f9301d401142f186f20bc42f44209840e082420146718c9619c23ddc0e3179d19c631686708de70d440b145df86ba177a08ac185022910ce2bb846f07ea25fc04d80f0876b0d7c219436986d2096c3e4426b8aee0ed466c86f306a214fc1354115822a53e4383c1751555045608a817d0af21c1c516411591ae23646118c2102ea05f408a9339152a2aa454f830d0a0215a42bd841b0fae29d43dd92c106f64784433815115420374345848f271210443138ca9065e3b1a08acc21185614045168c430ad215ec20d87d716ae4b0495b88530a460ed466e86f30a7e045246cc17d11b119c612d867091b34c6c5164707a6361c1a46bc183134d23565c386291711214663c8d0d18f5096612c8ba504de2cb212cc26504b22d52135d2c3068e214429b426184ea09841358b3691a748c493283e523f900de0da803705450abe1578d7a91a317cc26a4117a9ca045a45dc67d2501059e45d8038822f045c672816690df0dbc704483f857e20fc437485f8cd249ca2b5c56b10bd233e7a082351e35227e44f84da919b0d2411248bba81222ea465c5d3058922fe2f683d28b2b0dbc2ca48bba1b607748b245958b2a089237ac6f50c66526a45cc691158122d61578224916711bc49948b18b9a36ea457c34d01b60d22455d1631c1646c2454c39129f2229e19683a4914b167c62848a3976250920b3c117195e059a450c6b305ed227e23a86b6913b067c38592e290db11bc312855d00c1215e1038074908f1bc443646258066127a2aec049009a4f1a169c55d107e0f3c31282d28fcb067c42346538456221431d41bf837e215a088c65f24b9022e08887e48113194c83f90dd03ba45c2043c08b010e0222045cabd01162a1a44dc51f0a56109a44bc59b280914ce29a8532912b4f44447c88b24c6198c936488b8cbe19a49324889a92e08a2442c22b0baa0892299c5331c320d62044c08917690e661cc8885153d0e66044808b15010bb61768398910f07644f44885810e2e7a441c34713e922063468bea900f0814403487f83f608a243bc1451a6521be104822a90db08ac1148037069121ae310886980e2100a432c31b061a2192433ca890f9e2aa208cc1190222008a432c317179521866188bd30d162f3a42dc30d15f5215e29094748d3b0a1417d433386661a72155c68b0919000600082aa822b04541a8834900e9214e5ea94e9188521462918074909b006c23b949a85170a2c2c5481d880616b42d286b68ce7150c2b4864b0af6506c33945b58b6a060c96544f389e6113c2a0868b0c524e2440988170f7a1f342bd851529b625f22dac57710960dec2da8397040a4b0c0b180a106a239040a845b5909621342bb839102c6043c41985b510a220722dac39119be0dec054800b0b6a4d52428c5770722058c0878cdf028633741a4932326aa1494153484d83060c060c289a684270c0410944d989ae2ab426c484b830605f44b048478e1651cc16147e3833e4b8c11486f115e10ab6156929b0fbe167c3f14749802a002407e47138e261d222eec4fb0bb9211632593e0853b0a7436d483f8c6e18cc15f482f87265362416c38f10531c0c99848238b3e3c4a40fc20506de4c7c11285d5139a128a40ec391230d1ebe30483150db5144e314862b16c901de2898181137500ee03b803a8d1301dc344400780ee001a387c0770e1d166603b85988e2701dc38945138a261eba3fac6691cbd1f1e30386d88f7f0e3c1b7820528621df23d7c9bb02f229523d0c0e101c62f9a289c7a128f630da10ed2c10dba38f49c5851304390b561c382d48f431e8464c47a586d21fd23d0c18313751e7e27d868b29422d2202ad4e5039e01549b3479d871a0c8c8c345dd81ca17721dec70119f101de03b817d07790d5e10583568abf14fc96143b181c20c5c96e407780ee0ec449e448b895e47ca0b3c57706a2059a20ac6110827173c2e687de876314041d843f58aee157c29b43b786f605421d8c077127a21ac1d8854107ea122a1d8c3b710d6122c0ba83b111110ede2098934876715a447843b1a64a247403b893d07620edc4198c6b124e0214498843b07664d5420a87ae8867533412b8e54876b11dc08780e921250ece1d983b50ad210ca3cdc4470af51bce3e3853f8136025c01144b989120e542af92c30a56208c078448981365372209c86b077a104c244848b830a23da244cc6b126103c60788eb8887f026c43444158f765322209c077127a0ec41db83b30ace061429f886b11ee4c9448e8927087615ec3ea87d70f621eec25c812709150fde0dc82d6877b24f403bc41311ee0ef4435807712921ddc0b4888880ef0fdc21f84e1027a241403b89350dba154420a8944887f04f44828077126a164c3808945124e252427686dd0aa21e6a20ac79b124d0fde4828077126a13bc21b841508be0fe41fb891d0e02) (ReplayFast.packedGroup 6 0x4aec04493af00321834799821f164a1ae45c18c1304d21824835421fa5f207cc2d84089871200dc100839125760dcc056876301120e945c18b251a7609a430490e122f617d456940898712080401b839125760dcc18f80890ec602b410f8b24840339441c48201006e3ccc65f8373275e4c9415180e919ea346420a8b8315922c94609810504d2182466b900684032e0c7288389264a080210fc31d1935080611e8ac881130c7c14290ed0c22546c2f88798806f080410f8019006e142c1eb86b91826321464c8c5b1b161d0a01bc21f1bae14a43068019013e050c1c48373275e00dc99285610dbe382424482db021a0b84a6b820b004616c4980938d00662c3c285849f189e02243f38fce843f2e0c01b8389043e08040568bf10ec64c941b08c1317862964141825b0406344c09e8dbd0e221dcc3b680850e6e20cc64c42018712080401b421f871200dc2b083731c12535c0568bf10ec62f0c592825b061508069928e50806f2e0c10f82611ca22fc436f838906e6087c1c78141054600dc1568359040203749d782fd18ea0d845648c1318e20a0c6358c930a8e23fc27d86910ed2146c3e085190bb900de01b8e5086cf29b40b489ec806f0e241b98e09043e0e3c01b8bf1164a31d41b38269032a18b4209951b11e2420a1b3cbf103962c9210fcb8326362f0c52c8c75043e321211ecbc3190a08f463a421f8c5a087c2a780790ea21eac20c421f86ce087a3b7c26906151d8e6668bc28e6744eca3f907687130e2461e4565841a4c2a22dc4ed0f8d0fde30384430ce90e260bd931b14b10d761ae845a86ff510c17d403786fe15943b1803686bf342c399838885ff0d7c17f821d26190c2e0ca908482171ac4185810b1a161dbc1fb490fa3120e748ed490d84e2098c575490b85861bc44c34909a822167247ec5570e02164247ac25b2305239e912929107e24a7a155c46d05552366852816528a5232e2b694ee88b7116ca6944f7877e13dc8aa85892295116e22d85de8de715dc379423d887a15c411e485180ba025c40247a59e1a51a21ebc7a507ad0cce13583328faf0a14162447589ae136c23a92fd1a0d1f561be822a8f970df431b85cf079d1efe19888f5065d1e9626e87a0851708141c9828a8f4317e49fa824e848309049e5479391120d3446545418212041c54b452d886228340728a38886303840718bdc811b02342188185184510c6046811502fa28fc0ba8ab90f4a10c45b58c6f0ace13ac63c8c69088e4c6c63d88510a863152283cbfb07922fe227fc109020e2a5225cc4890972025c078435786263e02199c37b06660d5a279c259131912de542826d14e5119613189fa85ab042435882d4889f0424083896688371e8450880e5148d0d5e66e92b702a2147c074853f120d0cce1bd8cdd256e0544244852501d20d244c5408d830a023216bc357131502360468183022a212c03b84eb0ace15042bc93490af61f5416b899b01e626e4283846d136a11941fd8e2b1c4e1f2a16bc0770ace13ac2a093490af61f5c96087cf26362702046c115011a0b5ca7b8c37188213ac6158541089e15ec3eb83fb06662d5c20d890886674b0498d91e1188630cc4c4846d06650b5e16b931b096d12ee08486b1097512de2bc84b685af045427f854105ae113c29684eb0af61f5c960817509e64c6c3c944f3a63613ca3d2c57907991e4e0ba88d88a5b05d4562443187224adc9aa851f19be4d7c0b141b1863e0a140d843cd871a1e9216bc1751599023647288fd120a13ac2b381590a8204542bc839102fa2974227857b0faa1f6c3d6876b0ff214b450e8109011a098604f84610191023652283fb14ba02c450380ad04c2192c4fe879308620dbc04683cd074a0bf450e86b90d6235048c68f1505ad14b62278a450722050c3df852d140d1efe130864b13fa0dbc1d283231a8227c2296cdd70c1a14b43df89fd11ce18b41b983a5064653c44f848fd822a23f2484d31b1885241e43a8160920b05f4516490397ca232463f4901813e351c30648fd82fa295246dc6b1153516d6084810715350c061df8a24822b0454180818311b600644d843b38c5a30fa180c18311fa16d4425931b060231ac1d948ff861a0d8414180e51bd923be43588ef080523f646d85771bae045247dc269032a420a47cca7b0c5e2b2a47bcb6f0c522db247ac393274923ce0e681c90659236e0c288db0e0d23c6a14863f11df083412648ed8132027401148db91ca4c6c2bc8115105a23923d2d33126361c0a38cc20511b51b267998a168877192c12d87a486d352843e742bd870e0af211dc25f297506e61c381b8822b0da408a817d02ea060c51f8ab913624c6c13594f918f62f8c6358c09042631b20dcc1b904750da608a836902fa05d40c18a07150e264498d826b29f22f245c68c6b1732084c5dd438b90ee008a11ec25b04060e2c1fd864b04790da608a843b06d231ac98d818311d216d41d94369887604541b4931b08750da60ba8acd089e2b3c2798a7f06d2192c55e44f3959e2b341b891e109e62b0a21dc11502fa05d44ee8833010a291452e85690c961e4c38c87db148a10ec2b485410d9123ae0be8a0689eb05d44ee43b389ea27044c183b3136923a61c8857702c6043c68d837104d614fc02e88a891cf297c52283b313f913f627e857a91cb05d4a0048e382ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c3ed845b022a0f0498d8a2d14aa29740ba9401003220cc4888a07010a025c1c3835126362914223864b0852023428081b90eb21ff43108d4113fa27c431c8df488b70f042b3835f0fb64c6c52e84eb148a1f1c50b84890ad2143c25d87b11002116a244d31b14ba285c3ec871708b7116c51a435f8ff60d7c2a283c1011a4c6c5168a5d06e605d4704940113e229142448f330a86185c50b9449039627f22a2c9c1263615123fdc7fb263616cc62147fb91c6295208ac961134e04544dd47db980616cc50e435f86be0f0662185b314bd0d7e046931b145a29741b984eb1c1227c418e8609148a111c2b487db0fb21fe438b86db0d0e0f043fd835f13f90d0e98d896081d70d0c075491b867e4ba207ec0d301f924661968068922f17d417b49158e2229520d6c0490239054e0d6815292230e4492844d385b2134a1abc0fb149e27c448980e506ad1eee3e687ba91d71ac4601415fa69e4b5c029815e8f9b03840728a24891302b43e6818502fa13ac2bc88eb0912297a475c4a90d72281c32587110a164a3a244c0ad0f9a05f42758579091223ac3258a2d06e6382448849138f3627f2488c4a90a164d3c30b923d24fe0f2430489e6921b18e421247cd82fa29722a1c63906fa4bba051c57909a6028c4e440eb85b20cec075935c8883150ca7488170f9a29142208a34920b121c114429f827a0a7a47fcba7070e300a426c39d234515ee302866e8923152424844bb89e212ea1b1c1d70af5094e1b1825286cf4fdc1b342ab8a920aaa403c549293d0f3637c83cc8a97152c678411586e2045238cc8670e311a862808c4e81eb1a8407a428b828a0a2a3f2c143100d188e3118b8a8523036414846f58dbe1bd2169c37d05a5020e1ba87e48103051442640038106000c04048f1940e192c52248e5877600e246ac0c7198d227e3058315294111462b384508ea71d4c5434845908a487410c8ea0908b43046ec91728fef0c540ca8609212e51fc8e743b38c5e0eca3d1c62b18f5124634987a3272212423f9d26323f21044771479b942e06544f844b784ae12da2b4c5690f35116e18186b108b51f4e8229261095a48d2274d1b5042e44da228c4e908a11dfe3e9877e8fcf0c5473f47118d62287221dcc431856310421d8b5687eb0fd438847c7811a028c697818512090d7e31394f081470a4c1af80a30f8e0064799860d024232fc17c40a38f8e0a4c1af8cbf06da028c42547c78b662392085c10b13dd144e5bc851316f51f0646a8b6a8f6b013c6b341cd839a1a720d5c20b01324ba207ac0f503564b4a3d9d34b28ad1eae952924b096a416a3ccc03526211e0633481e715b91dce127824b0bde0e9a0d2c1a519691dc681d84b524551c2e43a870a8edb32f43b6865f0cc649f23b6d2870cd249fa3b4d20d096a408a3b2c89f09ad1d4613489828e4b0814674435f83621c92047c08f06bd1c960ba808d0e4a05f43a84753957a192c5664751a64a277239bd28b01911cce63280c884af1ccc131825714f51cce553825b14e911462a18d0d08a23152392c08d0af234bc269471193e609b450246738e0634e20d8c1b10c472e340468d2f11d5188612d8844887f169c6d941b1836210fc2d98620887f05f450b40eb897210fc0758ccb02bd0a4634182908c4306c40c28bd48b331d2c2cc45dd85d64e022d8cd3f28d115eea2481da8ac307fc1758fe084cf1ac44cf41b98f9a1ecc95e857a836306140be85dd0b620e4495d8579011a29144f88501063a2974325844704be18246a086730fe61fdc52f87530e2e158413386db13fa1a1c0dc81b1143917762d885b3a64a02322d8c08d1a5e28b229cc6b1181513f63258c2a822b0b6408a4267878218e41338228888315a422084fc8a37038c4dc451984c609744f7446596fa1ac45a544298ad229121fac25708c90e2600a806486c300cc356429f85060e1c388842884230a0c1b0878104221d9414f42118dba1dfc3c0877125820842129c7a30d26039c1294343887e0fd218fc3950f69087610e8780854f0cf49b942a5809e4d8429c40bd80161c9202ad23d22ea49fc7ae80bd24b900de01b8055071218e411483c1075a517202ac03706fa0d0c18f814300aa0814053809f072e2b442d94055863e050c1a1803706fa0e241c88df1074a146479982a700aa1a7c6c182a519a60b1202ac0551bca02b469d8f8f026a143488f42a7806e0df41c4831f07220e941a18f331be2146498d81430dbe0a9c15982070a3603b407a853f090221d49b3451b9bca02b46c381cf0a3634ec8388b2503ce185c892451b9bca02b469d90e08a330c943f14419883224345df825d164510665d18c3904be2c121a1c03706860c7c1028143014e027c403860d26060a346d3434397e20d0c01b838926360df436f8ca314b203847288143072237c42bb80ad0ec620cc4548163012e0d440d082290dea11bc26080fb192613ec7e9434386864c6c05686b9194629646098c990ec603846c581091fce418420ac1210d590d0e1c4803706fa0c7ca7c8e09015a328c5e18c99164a1d8c278825f0a1645d218fd31b1ca10c2e00480f685b714ec37a8622856b082429d42ad88da51646854267856a33ca130c59b26022b6211ec6210685087e133825715d5080602e8022806f00dc65140898c120c54399403787120dcc01b82010722) (ReplayFast.packedGroup 6 0x1154325848d162611b6304825f22f5115630b8b1b0c12097c0b390df229a456c1f08454886b007427b8d63082e02b430b88c5012e1ddca478139028610d42c284c9098a100c30f83b10a2a181c8bc88950896110c1d88097090200d423686a72176086c5b04515815a185c0d39314886b025c2408617291a00d421a859d0fe20dbc444888525a622a221ac0ad04521db428181a7086913de06388c4886b16743b684fb188e10d45ad44cf899e207429d448d8c96110c469446d86de27443388228886b18b447a413d948a0f2451a4139873e04e400e813d0aa6231404b809b0aea050ca7c8d6308de117c29d8403056216b42d286b707b104f61cf839102be105c3bb813d08be2ed45de8bc91752110c1e48607245a185c95d8b8d260a1a34919413d873e1ddc46280850226105c5e48bb5177a2ea42b684430792281c5d7883507f64d0a09cc46d0dba0e7c0898391082e04e427b848d086a15245d78a0717320fec41a813d29f220344658bbc891b2eec1098b8d061a4aec5768a070c121e7a09cc43502720e7c089841701c6281a21ac417177504e620b8bb5073e044c20b8a0708da105c5a4868b0272204c3de854b045a53e45cc8ba9061a181c3cf413988da152408084e1073e2314042948f02062d24345880d10261eb439687bd091a145c28a84350886151c18681388a8f0404284841729f22e42236c39f0eee105c5e4439f882e11b45dd841713520e7c1c184b913590e7e4d48547082e2ef44d6831b082e1be425c80f316762e645c6839f02121dfa2a3c9a908da105c5dd8433135911b623689a9082e26b2236c46d0a8e53e420b826b26362e645e482131719151e20b8bbc88db11b427bc417176911b64d4867f08da105c5d4817b140e1be459d826d09ed11b633f840507f610f42a384170ada11b44d4817b140e26f437c86e50c521de42ce8e36937b26a40bd841717924c6c503467f882e26a45d7867f0e0a4c6c4d6c17b140d26a620b8ba686bf0d7c5ba499391c60cdc495498d832a0f024b6c59b1aa1237e81e91b302523f12028c1f500a11f063e087a391be18b43d148df91be31e247cc9f70c5628f2445c88b14ee18ac55b48e991f22ad23d3c9fb11c228ea1e8c10702122a62089d47b07a205d447481128a4b528437343d1a8f60dc41c881130aee02c46358cdf263653e40dc845b1292084c1e092bb00bd062e4be896d0426188a0a9c2b302a5044e089839106e24c3c0c5851f19bd044e089839107a2058a089c1131a360f4628f932282274d540898c6b06e24c3c292898d0f4e0f424c6c0331d01062e0a8930f26be062a4c5c31b02291e9e037898a8d6700dc38643bda4d23bdc205921687630ec444a86650cda4a5a1bcc33d19a507361c986b30399023e1bc808f1881064e1fd8547077e10e40c9408f992e32243bb8c150eee2b3452e8c9d077a0e3c1c68bc7011e305a1bcc4e106f217a434393290c4e15cc2c8848f886e118c1fc8c29185e307c60c8547077e52543d387bd1a42123c51580dd0b65023622f842480ab023402a4763811a1d8a20cc08d0831087e046821e806f023401b4987811a2fba4c0c08d15cd0c1e046830688ab023422a497f811a2cd24bec08d178125ee0468ca092ef02346394975811a318a22ec08d08b925b60468b9692cf02345e6495f811a2ffa4acc08d1819255e0468c2c929f02345db4949811a324a4a3c08d14a125160468a8c928702345634941811a30ea49fc08d187124f60468be8927702345e84939811a29e249bc08d16a524d60468af4926702345754931811a2b6a497c08d15fd24b60468b04925702345094927811a2c72492c08d16451166046845892470234641491f811a290248ec08d1405246e0468ba291c7023452b48d7811a323a45dc08d194522e60468c74912349fca5187529097002400a8d229067026408c90b28ffb3ebc3fdcfc507ca3eea050c0a110091fde2258443146d1f6e0bd81690e562a7421e8aa68fb328ac0b989d88f8f28b40b989ce811703ec04585088f6301744764743a77a1d0a3acd285241e0f949204743934e05cc4b74725a6061a92383cc4302e605ec4ed46e38016002439280ae8dc30f2422192308d970d2497146c38dc21b8c15f467d8676514a31cd13b22660f9489a46219122085c10c8e988b6715644c044e394a6290c51d8a3314960efc1e484e323d104062aa81008af3023452c4569993a317c60b8c890d621d0a2b3c56715161a2c54845678d1a22e22b1c563117619f48e786cb2541158e34386c30cfa4a0c36891d08a8b53845af45438c5a2a72287c5630046246c9874501811a316a27ac4f5163e1a3457944f58d161a4457b44eba0aa056c7b144e587c646a2214c4e5085234b225dcc9716421fdc5bb448987260814670445b811a3292228c08d1649111e0468ac8888302345c1443b89ca10a69c882aa878302345f8435f96e618ac3148b628373023460941b1a63a118a0c2c08d1b1d060e3158629169905f60468bc282eb02344de4115811a30f2051cc27011b06140be8115011a060c051884b09ea027c306838f0dca15e43818cf329660cfc053824b0bf60082051c175088206c40514183945a02362d981830e0e235c00c8c37022a023498e8c4116ae114460d41838b66023498e81150dca10ec5d3405780a6015c9b341158306)) (q (ReplayFast.packedGroup 6 0x110c2258ab086bb13f45d343078a7e4c6217fc0ad05fd0ad61a982b485ff2a8c3a986e1153d0b762919370855b49ec9518613244d0aae2aa8d932971042e10380750802194a051ca2b00ae294a047c8bb0556042c0518171137e05cc0b48c7907f228ac61a8c1901e6156437c8573185e163c5aa808f09f20ecc621868b091d0aae0b48a5d02d2042c0b980a305564c8c2ac88ba855728ac49f8c350ab25312085c16902e226fc08580de827f292c3458a5a8217424452e40a382e226fc0b9816918f2028c06f8c41021629740798c9682171c042738ca714ba52bc37c80dd05561ef440994cd170d028e0b889bf02e605a41568c97027e310405182ad192e0db44d58aa52966305c9a3810b0ab2023c65342ad81e6297209fcc790a9a1b742b7817302d204fc1568a2b127e16cc06e8c2907f61a2c53142ad98f226ac1568c168217042c50242ad8a9a1b742b7813f055a0fec64442d789de40c202bc2d714ba05b456680b102f6015a16bc0b102920b5602b8173159907e65fa80e51495015e4df80572636297202bc39b0e0a0c6c278805709520e6c0fc82d5182e1ac494a91e506562974079850885ab12a452e82d5107107e625486b9072a0a841ef82e5235e47240fc82d5897214220fcca43079228ca02bc1f909520e6c47188d7006e262c38680f3097225ec5fa8c1706561a3402b41f991762974848851117ea232465340a3806e25ea02bc6b123ca19e48f1401981460e4401b8057013e0064306819d02420124032870319e60eac0f8943e833b183404f8391006e06163818cf316160eaa06fc0370e05015e01b8703015a1d8c0518185006e069c6f88069231e015c92a80df253e067495582d503f2434410b844085ab51fc1ae8414833b25b4a0e40df87ca489202bc057269a4d5c4b6929f0cd24aaa051c037034e050c38480df0ec602b416b918f05aa0b7498e80a3088649e40ce8627083e107417f8579060e165c92a88150ff215ec00e88e709864c4a17fc94104c625f20cec0370e12463c95582290cd24a7c0fc898b23bd037e1cb809f01be4c0498182ff040a092c0ce890485ff00dc38480df034e0bfc01b930125ee226c6eb40df806e1c240d380df014e0bfc19f82d9074d0c1e2cb88150ff248941f2866e830b00dc0d381850c8e1d8c06f83070e120bfc69783a78af205ec08a4307872e00dc3394185806e06141c88672830b00dc0d38709030a02b418382d485af463c16b8440860f34bc05680370e120c1c8c740a3814605ec48f42d588c20b5493c4307822a098c0bd891c85af096c136891a830b00dc38481a7030a027c127839704a2375c30680190a3e1ed483e93f5090e0b5c0e281f10e150b5e4ce8456848f46243409180830b4c0c980809f072e00740a18185040a4b54123819d112624020c2c60d1bae1344295851f260200dc38481a725ee061497c842708c20b5470641858c1a375c268801926064c0404f8397006e0074384805d08da120416b824b113207c435d8307030a479216bc33f074e0b5c2fb818524ae4a541f592a4890307d43b9446d8032142a22bd2551fd23c0c0a5891f0792251a16ec70905b910669268669248910564bf89330ede188a1aec25f04b624c217fc9810b3a118416a927285bb10648c742d58886112c4ba42bd91d630da14fc443089630720d3c29f0a020af414f8797034e140409c8b5f04060b54602829f070a098c98d8d2f18c22f6c31582fe834f2d7c28081010a8a0b7451a81a726361c120d3c50102720a7c1318417015a069c8c742dd98920b54602829f0a0204e403c830906b90b562808139053e0e141318417072a42940d3808505aa2d7c9f087570f06177c0bd830f146a42445ed42d5853e140415ec6f90f2d0a7e28081011835057e334918e8203105c05681010c0e11b41c881172576075c462809b010a1ddc089948f0272031c14d81a702be11f414f820f06de0e9436682bd0cda504c4b89150857b00e44b891fc82bf191405681a71076057a14fca35189a31845af82bd1809057e2d18fe48203045c4628097090204042368391022e4aec3bb811302be27f45a58b4517121194181868d0bd64b9a0afc13902261ddca4781030722045c95d846d0202057c4628085053e327c52a82bd18210a7e08b841708da02b409c81130eee523c0818391257604040af864b04b623148bd878722be1ae48c683c90d6230120afcc811816322c5228be516e21ac418186dd053d04062368391022e4aec0eb88c50136044ca478139082e15d40a1820f06de02b41d282fd09ee105416e85170aa6057c00e83590eaa0824202845f0202138436681fd0ab61a1c36d88010ed6115c6408c0b05aa2f9222bc64b091a431c22b92128a2f044ca47846d0722045c95d84f7082a0dbc1d28417015a23143bb8139018e07f498985170c9612342d18fd88a2f32044818c8a8a2b4634335927689ef231404b848180ba1202236c11710a2231208bc113291e04e430b84f708aa045c3258b1b148a097c7998be5291a03847cb4117882e04e446281170722057c27b8097100a02b430b9245018e00d477a926508da45ec9098855218d13de08b88c50136523c090806488ab181c97d4117872253e408b84359a72246208bc4f7082e0e44a7c8117118a025c240948f015a185c09c80b1086a101408084c9006a) (ReplayFast.packedGroup 6 0x5a404a8417071e507c56740a78c0e2c4204ac0a702d2025412483f90191092604a80c9012a3ccc0448323014e0e3ca0f8417086e117c5578d0102de23cc12493cb0b3a0b42124c4370c8e4d142cb931f111505be41b824f1116191c2cb40959e66022419180a702de0e3ca0f841705fa027419b864704920e4c04a930326021a94140843708be4c7c557888b1a02165a140cd63152603843468d9d05020bec9eb8fcb10b219ac7ef4393882e2b3219bc417159a3ccc0448323014e02541688417066e185c557837f8a061db219bc55106d6138430b8aaf1a020cdc1d8889506c345e432e917a866f2fd419b8a6e85a30224191838f283e105c22f83f9263e185c44583610eda162416843618a062aba04ac16f071e507c04483231e66025422f836106fd025679984171526029c1b585510c4e1bb4409871701120c8c0b7841705fa1a3404a8aaf09c2340436d437f8b3a511440f40958aa6022419180950a4210021b0c38f283e117c2c48908812b012404a43378d1a227c37543158aae00da04fc089014e1b941c9809f1e660c8c17a814906ce09060a481690ec609044a142f58dca3842120c149066e0bba0b7c0a702921b9479980fb0c8a05bc120898705ea0c5449e42f59e661b944c38645029203ec0718fea848305bc79986e50c8a029c0a480fb082e090417a831581c23faa17ac6e50c8a3fac129c0e302d22a2a120c417014e3ccc37281690acd0656a63859282df0224053816f1e661b944c383c310261c5c322814906460bf40ca41c7890603220cac0fb0a1a1a8436d8fd50cb2182c2d1416f81123ccc3728645014e105c081858907f2522c0b48aaf0ace181c28192808207105c79986e50c8a052407d855105fa08c4058810317ea1a343e788170e362f1412980e71d5a3e6c0b7879e8207105c79986e50c8a052407d82fd020605a456141038d161e7c0718fcb0cda3e6a053c08906460bf4799819514ba029c4f88a17149e0d946bb40a79e66065450b80a70206358c0448323032a297452a84f113e21a3419b87af13fa200c960937f0c4e4c7a0cad47b014d05765f194cd1689040e04480a708be040ca4583f90b120c8c17e8f3328f600740ae8a350c12140c723917104d2031c12089fc82bb278c4f389e90d1a181c28186290a9a1492081cd171e66285c79980890646029ca0894491a2e27f43cd86e50d1a434c3228a8f020504f62d7806482071b94346891314aa27c451a813d07ae182c85690a9087e4fc2053c0a71a2e15e2053c6e50e0502560448f33038e02741bf40899e660e4c8c38361012a4ebc3be8373014e27f40448a5d142e0cdc4f84089942a022452d40a7a75e0dcc3ab8ca70eae0fdc1b093af067e52d40428393067a0bd408180a706b61df404a8c8916522e1c5668195062a15c434692e7101a204c3988767299605723abcf3306c202543be93af06e60cfc05383f7011205a4538833714fd02265c48b2b032a09a404443f7a75e0dcc7998bf71e661df45a28f3317ea0d8404a862b0fa220543fc8af917ca09a41fb8bda8e9f18846b243618726461c79993af067a0dbc17982f5038a0924a24874f0eae0d841b3819d05de1d8c0ca8313285e3e0413480e111c51d8e4a2816912550d9e492801906cd1d5e22f80c88e9f3ccc1c993af067a0bcc1b781c528920dcc2ce874f0eae4be43964757a75e0dcc1b787c08eab1d543ab8adf16291d5e315862915a91d5663c8add0c5e2c9a3a7c39305e60714594839305e60714570839305e607148c3818593e22c5c595818516351cb618e913d2396079c84a437f87260dfa22ec40b217a4cbc22e471d8bce519a385c1271f551c263dd87cd14111b8689b81331f2507e65fa80e103f11b7676b923b082247a2353c6a71f5a3efc1f88fbc8d4f1a9c7e783e31f651a9e1f586a68d7705ec0bc89a68d031a040998135232e46fc1f291a68d031a047de8fcf0d4f0f947d84681826e3e841f58fa48cff19fc340926907c2485a340c3e907ca480233fd23523e60fbc924405183fa0144875412991be19fc7d78129204119fe1f283ef0ff604a4817460d927625044ab821312bd062e0c5894e870b43cc8ee82352281087610e9195232e0fcc8cc421d843a46c41f791be843b0fc41f691b284070e14101821d0bbd06a61ba89d103521e4c11245ab8642365a1efc03708b506162a8807907bd027e04f81850c19165e2d585968cf303ec1988fa48ce31f7434f890b0a960cba337d3d30cde475433391cc8cdf4f4c3378661239519be32e93d28bcb17942f0929e8ca7159c0b988608c4b2a840bd89d28a2314440bd86090fb1105620a8625139d123e0b98169091e289c4ff8a23020e1c72312c17b153910f63ed87d90e9e10f43e3435d86ba3102311c5eb0c271d4c0b9835d091d17ae2f58137025a41322f5d1c3025e4062290c521287915ee80b81271f4915be18d885a8a970dd43eb4547858a0a1419745458036100a295c4ab095a4162291c5570f9507ae0f585d68a2f05a455545118c12123a27bc17302f62772273d03d20660f84812448f891e28aa246c48d155e24a420684091d7d13463ec848f82f605a4553445788ae0af2246d19b236a102c761441582e61052236c541020a2aca22bc17b1229107e8dd8ec50816468220ac16914411006312806487bf18a46ed8834874f))) (q (q (ReplayFast.packedGroup 6 0xd341a9820d0416100c29d80f5002a0124026804b08ea093c981847a81eb019400693e90f324aa433d934d0eca11ea053c11f0236133c9fd40a586de08143be89990149023604680a700b61df4102836f0d9a0892053c08d014b1df404488670659023620b8c6b155e02946b19313071e023419f83a5014a0224a0f80c92896090c11f8d630d720bf410684170c06029c476805d065a0a2407a82be814f358c08f86b9050e029c33f416f8d7215a2092c8ed019102962a9808d06a609042c08355041a082c22f84030a7611bc1eb8089071e507c2ce858907f210dc19f83a5082e047c0528617065a03cc14080c7024a2abc3538127026a052c74841258eea2abc0b48d0102de2b3a052c553011a0d4c120858106aa0834105845f080614ec23980ec811b09041c7841701120294046858911aa338406382f5049607d40f88681155d02366b180a50aa60e3ca0f84170112047c046828708e6524419e828f074a0cb40f8824d26021a94252408d9ac6022404680a5071e06bc0e587b10249072e20b811f00ba23b412581f526662abc09482e505c6112c1e88c9c825304a449441af838e02241c7826103960abc0d741cb9ac6022420b811f011a0e3ca0f86b9014a52bc06487b30c2e0726557867f122a11940d5d0bb0b3a0eec0b482e51a020e9c09388e91fad02360448d630d7202941c7941f03560a242a9808d0846156c4b682ce835702941c7941f011a371c2ad40ed80b60802053cd63122a05a454980e1039502962a98241071e507c20b808901ba029499281ab08be358c0198ce10046051407680d3011a25b46e3849d0afe007499a849907fa09146b186b9155e19fc48a8169014e0c5c0e5419d80c6145432f865d22d902961c78ce1133a017405240d186062112052c553071e02240e488ed01a232fc20b933b014a51eca0f82410b3a031c00e82f51ac60d641d182d1049a07d40f6819c860704dc3a7419d8d720374557867f122a0cdc77e80a702d2039454c830303390cde10e812d026e0b9481d42d1a4e24c049be81b503fd0726052947b048202241c7824b04a2351406481c9197e160402e864f01ee034ca8242418482155422f82dd08450906044838f086a0eac19f806905a2090217ad34b269909061c7806907560cfc0448435024a090419e9331082e07f402e81f111da093490f82f5151e047ca4842f5871e34e417a8aae84a7038412942f585ea3ee47e683ef1fb90bd60fc8e0d0fee0bae225843085cb139c1f783e9203d0b8e2368541180d0b7e2ce86590eaa3ed47e383ef1fad09061c793311a7203ec547855307560cfc0349411283e105c044843505be0904171859105d60b92053c6b9155e19fc053891485d72fd498092f7175a029c14042e583e20932171c089071e10d41d5833f05a201a216fc38f07564cc469c80fb067e507c24d8593018e09449808724848302241c78435266234e407d855307560cfc03482410b220b460638124848302241c7843507560cfc03481250a520e3c9988d3901f6154c120849c8507018c0b4888a85031ae448a89fd00c6092647088f884830e3c9988d3901f62a3c1d5833f0f66022435c843500d2105c2be8241122a2abc0fe867e84830e3c044841701ba01a417e941f02d2072e54d819d85063674567418591b62b120aec56702d21a34081c6911499039e07d8499290d03961d8866f112a039414c917d0cce4612072d4132101025634686911929022604a808902ba105c625408982ba02541c7941f082e0224567816914bd02260ae80e5012a105c04486af06ca1a340738103064606143f3880325824b9c4c48a3e830b27c40b48a708207039c072868d012a0e3ca0f80890d5e1df41d287c1067a0cfc9bf88130e2e1f9c08188b71132536402e8832820702543be838f283e05740c28ae081cf0394346815d012a0e3ca0f841701123ccc22f819d02061df4a2480e721660b42073c45f0d1a15cc6b194b90c8a03ec1ab861709c212ec0738491155e3f6c1f78fca8207067404a845f0aaa0394346836502ba0e3ca0f80891e660bf417182df0492120c1408843039609046b18103149e35dc4f842d18482072e2f8843f12da072a140c38f0bee42cc9809303298a1b0c1d183b88493092c2b2824e8483505435a859f104618440e5c3b1112a45f4330918a833b02241c781c506463824a1d833f11325364419930126fa0baa0aec0e5071e0254a0f80890d5e4c948c3879d0e320bf40ae819d0d1a1f049bf88130e2e115436a419d82ba1e7438c809506e23ccc648932501ca0e3ca0f859d17122cac3d188fa82bb02541c7918705fa4c94072941f01121abc1fc8c79194e0d94346854d0dd6204c38b86d709c213c441e857319390396799838f012a507c5fb8f3317ea0e3c04a941f01121abc0729325230e1e7438c859d02aa0bf41728af90c122d140ae82691026402438b812f0db103963648f33012a105c053c1691525027e22381690af1025601b838f1052025417a83de812b0254228809507be3ccc04f819d07be3ccc120409f86ce264c4fe409581be3752044c089006e027c22d4089871e507c04a8ca701120c8c04a838f283e3ccc12480a718d6297a053c38f283e185c32280a7142a2374a5740a7871e507c05381cb01ca1a4446e8fda8397293458f83710e3232440e58b748493) (ReplayFast.packedGroup 6 0xb5c48683cf0c6633ac37c86df0c4e02d41d3805705be0f5c01a92d319d10b7e17281f906620b7c33c43a780ae017402d85090102008c0648cab00e207e426181c881070c541be83cf0c6e17a401b82d70df202c410783db2896185c9be81d7010607d40fc83ba85af243401b831506fa0e9c16b83cf0bd209541e48617051e0b2c02e805b11990b5e48683a707b60c543e580370df202c4107869f0772126ca2586170c1e0c4c0eb81f50bde0b5c1ddd4a71f163ea47c8946f1f410ee601b86f9062a4efc2c9870109a10e9e01b8d630df20c541be83a70e020ee41e783bb00ae4c4c1e483f705ae07221fbc0370e0232ac1eb80350ce10f5e0648cab25150f2601b857f0c4e02d436f849509321bd41e1c07101910eee18a80370df20e9c38083b90a4212721dcc0371ac60c5434f82d707524efc26843a98936015c98981c8874f00dc6b186f9062a0df42f485930fba126c5fa8057262607240708a5c87270d0430b828f00ba016c11283490412020424b8508870f1bd41154363a2c649640fa81fb06c50d5e07d93b5056a4b8a1aac341062a0df436f801b08e60b6a095c0370df20c5448685930a421c0424f8357072613ec095835501c60e1c4f84393992e2c841c3c60904e210f48b24357986613ec09580e3145904ae0f58fce80ab017401a85af044a015c9898617061208140e481cb015a04ac1ab805486ff1a5423843678cd619948ea436589ee1c221b1c0391ea248ac88894cf23ed0d5e3a9810704590d5664b80e301450d4e00d8015015d0cde1a3820925c10c4e01b870100d10c269ad80bc860b006c37a401f83b2007a181c44b00ad0af618182bd226d0c0e3368663236d0bae553810718690b9618e831b160d0b8e18e85d685bf3e8c1f78f9e85af2fd40fc80e11ac6028a168c66b18890b2e23984a4857f03844f742bd8cc244fa108c3150aae0842157c53108ee215c01141b3806a013415781b3033e0192157c589216d06ce0e1859b006a06cc0fb85a7262601341ed8aad0df20af4157859b0b4e1aac2b142bd8aa611bc40486ad093d0abe1be803503660abc37886a90456202445980cf06910abe0fb8562851f07ec30b428980ba016c06387c885070f2402b428181c2038c59f42678d162202130c2671375094e3ad82511d3a085c76d4251842a0864855424b82264f3c0ba4245922a05fc15e4243863a15ba11fc417047b006445d421182ea4c6c9e7420d877e015a101c62b0405082e2818056834f015c5c78bfd0a0e047c1eb84ff05ad015e55781a700ae082a04cc31d1aed015e3cb8aaf0a02015c20b820d135d015e02b8aaf0a020e6ca7c8c050612084437c843304d64c6c19586451076377c5d48bdb16be02646304211830226ba02bcaaf00ae069e51a8179135e069c62f405798ae2abc1068113135e306c0d38056841b2abc0c081131835082e60d8113155d080607d93130d0107b61659137226a44cc1f08c04839307243fe41dd83ba0c64189893a83bb24b41878934839307247df83e11f6507261f481c883970b940e541cf954605a451341cba07a40841f2902e83930fbc7d641af835e202c6f341c78d7625820dfc66d253906660ee819904361cf43f685ba835f0f1c6f383e307d645320d5d1af23460f848de4095812a2fd20b7c78502e905560fa824e81eb08c412e81cf060903961a884de814f15dc04d8cac813b00dc0ba4099870e08442ef408f8482007404780a5071e507c2ce947b011a105c07d81af013a16242bf85850a12032404c80a700ca23b443b886b11de0ac40fa81f1155e03941d8889503920bac0e540e597ea31e418b848c814f0234120809d0b12023c0d7947b01f60e3ca0f8645014a167420b808900ba00d430b832d155e0e9416f833f06c61cb417a8d4302aa0394189848d18f10276a3d808d011e03ec052838f283e105c044809d07ae2abc07a81ab014d03d62ce828109c5029e044809d0d7202941c7941f0b3a105c0538063050605a447440a7811e06bc032808d0112105ca3d80fb013a2abc1eb838f283e1914052859d02de029c06380f508ca512c3668845026a1a9a0d7c089071e338402d833f114d029e1c78075014e008a0d5c05d0c2e0cb43404075841653f403a824b26024c0c11e40a787ae1ae41c7800d08f20194053930104a2093c19f83a8814f120412986a6813b090400e8417011215cc04e8587018e046c23a8cd70092006c0a280a682371e840e1409d8ae614842c681bf01920274a3d80a5038e02340478241003a0e3ca0f86450b3a105c04493e9267a01940d780f50746512c1ac8aaf04860dfa07ac38f074a0b4419f824d03ea07b43b680e5155e034427c8b3e811f51ec052808d04820e3ca0f8417011232fc6bd80f50b121f14064809d0b3a105c08d944b133a023c44a81ab03971fdc557408f98f2317c0478abf1a02276407183bf1f65046e064809d082e49c412182f526024b3c97c82fd133a046c62f808f157e34044ec879f1595046e08d89fd02d206ac0b38a6083572abc0b483a68237167455790bb03561fdc1dd40f586da35ec65f80a5071e507c120947b011a105c04480f50192027408d41af98f229742d08169035d07267cb86671f3106be27d8abe82371484a2586cd00ca26749f4811b0ae6136208dc6b907ae072207ac4170b0e160446a80c7003a)) (q (ReplayFast.packedGroup 6 0x6541be845f018e015c37c86df043a0724a2581af02da017402d81f7055e0ad4112421d806e015418a80750ae6031c22f837d0dbe0872100c03700aa117c18a80750ae60df406386df014e080410ec28d25de11d466b86330101029e02b80a7214a0d1c11286cd051e1a02100c03700aa02b422f805709f2049437c8613082a0efc90441c9806e015422f831500ea15cc2c78341018e049437c86df02560124100805d0fc60abc0e484d505d20bb42c5420180ae185c340416d840227ac0b68a6a840309741388bb8839731e412f8b9c81ab13948cc4075806e015418a80750b1e15d41be9329018e049437c80d50396080402c944b0256427412742018396035401b831500ea163c294837d0bd2049402b868101060cbc02e805b115d072e06a803700aa0c5403a858f0aea031c09280570df20a34056812b2896072c26840d5806e015418a80750b1e15d41be85e9032a031c02b86f90356047c09e80d50b5608041a3821d03fa07d483482f2843b1a9c20d84ef0eb1080618a837d0bd2015c112808303f61a0203ac03700aa117c1a080c70b0201d410090a50cfa0e540d589e101ae1bd2100c049006e01542c08341018e117c18a837d0dbe06ac2d7801b01ae07241c3413d809204f20e4c2b501ae0d2206cd27f209248e47ac885d250501d601b8055018e4c6409286f906fa01d441292ef04520eb40954075806e015403a801500361be422f8195024a031c98c84d10b020df41a080570de21bd406c81c926b602b4095944b0397140c303889083930a3c36681ca80eb00dc37c8055032a0494063931909a216041be834100ae1b7c0e486f100ea0d141a38225051e072c0fb87bf0c0e02b428188908397015c160820080eb065401b80550b02072406393190682049422f86f9062a0df436f81cb056a1bd4112801300ea1b3409541cb832a00dc02a858103921bc431b86f9024a0df41a0805708f6169c341860f04461a9c1628364839301541a0803708be0c541be86df104a08ac10493750569065601b805506fa031c09286f9062a065425185c51166160437892ef0cfa08a40d580ad02c60eb431141ab8092332c858811c832b4fbc2c7419391da093a094c72b02d2064c3124125806e0df46758313283e0d1c041c3ad044901560ca812500aa081436f837d0faa189c05a8037121a1be430b82d680ab00dc0568125032a01546b1890d01061be402b8617053e0bdc09c8607077104960ca803700aa358c04186f9062a015c9898125277e164c290849f04aa25343788129015a04aca2583b1035d04ae0568622825300dc37c81250a420c5402a837d093e095434f8db70d36358c9898057032a072c145937d0656219410e4125806e243402e80551ac64c4c02b8195025604a411f81250516047c1438865035600dc2bf8354825301540e4812b006e243402e8315015a089c09485750b221bc41e482cb0a7e0322094c12b00aa072401b80ad044e0df44868d632626015c02d81950df20c5415286f107920b2c08e8225051e10f40944227806e01546b1808306fa2094113828f0cde04cc1d442a5806e04ac48680551ac64c4c02b819501061be420a843d091e388c17f41c980b601744868315006e1b7c1028207069211cc15a8575015e0322095c037121a017402a8d632626015c0ca86f9289607241028207015a04ac402843d05c9072602d86cd06fa08920cac03700aa358c052870119d60c4ca0f80ad05ba1f7434a944b068e0e34169832d0d724c4c0f8860280ab0c5401b80550e02065202ac90d006e1be418a837d0dbe07249df858d0a5e15cc1528055040a1efc21e82d70bae0b8c3e5951b11564eec097894d202501561528055006e072418a858d0ae64efc48680830df20bde20a843d0bae184c247916904be13dc54042a580aa00dc18a81c90b1a15cc9df890d01061be41be80572626072c152829f05cb184c46942a586fa00dc37c890d01060c540e4858d0ae6015498981cb00ae4efc10786050f964c1ca2581f505ca0bdc4a682a5053e4eec1b142e5823e188a0e5c0570d0a04ac147935a82571ae40e5405586fa00dc0e48315277e16342b980550df24c0485980ad0256016c890812500ae4df414581cb88ae19fa095c03706fa072418a93bf0b1a15cc02a86f925f204ac6c38064825700dc18a93bf0b1a15cc0954055806601520e4c90d006e1be418a837d0dbe14242b9833705ca02b411f83bb039200d418480c883930e2402b806505f203e402681cb024e07221c4c00d07110eee02e8341024a020423b9504866f00dc2b9890d062a0df436f87cb0c2e0a3c307805d00b6169404088cc85cb0c541be890d006e1b7c041850900ae15cc37c8337053e22543198081077638c416b82e5077204e21ddc05d00b60d0407c834900463f14064822500e2049c09981f7098a405a14fc29f02f61fda1dcd26522ca0e9e131835c866f020c182c60700ad0b96056843d0c26499216fd1cd2366199489d42d7847e08143df843d0bae0b8c28891b281070ee416b80830a11026e051817b1881020e4868083006e1be418a837d0dbe15cca6288fd0de2134446c809b045208ac01a83370691020e01b831501064efc67586f909a1020e18a837d079e189c05a85e905ae243401b86f90afe020c01980f9276a0c12041c083006e0df418a85e90afe) (q (ReplayFast.packedGroup 6 0xcd425784b51e8d0cd619a8f0a87b33d347af84ad1e210f3e1e78f3b1e8e0b4c7ac43cf879e3cdc02b8f48879f0b0416f8f3c87970f2c76083cf1ddd0f2e05883cb039205ac52743cf8d8a3bc21e5c2e3039201dc56183db07b106be0bf8ee91db20b04767417f82fe3b341698ed682ff0b7c02b8ec882ef06bc0bb817e879300d41bc434f8cae0d3a1dcc3b9184903fe07f82df0582485a07fd28305a64832000c00101fd0efe04a827510c10eee3588c1682ff05fc4ec43b9841a30721d8c1870bce0a1c30d87450e961a24a2043af802e41fc1d7907b058241e21d7c1c3002e41fc2f985fd21021b1c844404f815602a4027948e875b0b9401c40178762005c84083af075a141418288ba875b0eb428643b1875e0eb428543af802e420401c82e520f1005e1ed907b002e00e415e9078802f0eb4a25907702663dfc00b812d1fd9005e286849b210e1b1400b9088875b1624845439f86061fca1bfc0e306fd0e4e1c9839f046e08cc7fe439f9e0e08d478743939fee402c11c8f08871705e41d743878c2e0bb4141830524590e0e91782c123f50dfe21d8b5c86fb0154382437b8cfa4cda1b2c687094213d21b1c305137d0d867d9814b1d9d0d6616d82d323fd0d5e85f90a90582427a1aad215043a4a021a4c8ed0c850d060b6830514dd0cde8a6915b058245c218ad14b05be451a185c76923d10c068ad910903b242a217fd0ff229a076484f42f7a1b20b0486b405787e2015a178c44d00ad0bb6221805685d310e402b42e788a6015a172c3ef00ad0b8e276805685bf0fac02b42db87d2015a16bc3e700ad0b4e1f2805685830f8c02b42bd87c2015a15ac3cb00ad0aae1f9805682db182c02b412982da04a2152c2bd05bd0a7e0898446852b117c155428d86f6212a145c3ef08b902860508650850f00f438e4117822e006212bc39f003109561c188fe8203040400c413982720062115c21127b5089e09381332025088e2ac906f00662682110c0150615087e1c48db6843b0fb402b4209843e25fc12e8930840f44dc89e86672275080612b84b71501072627c805683674ca4415847e835f28ac0b58aa6832b469489a8665235905b62959049096a4a0a095c20506de0e3c1ac4129a06648e42579248824b0d740c0807580ea26fa07cc44500ad035644588e881070ec444a8361112a1984333918280eb26d4325899080ab0df436f8037062a1be402a845f024a031c03a9313009a046c0e185730b4a0204041858f036608a41bc82250de20d1c10382b50692429407684cd0f320cc40954083806e015403a81c30b36169c989804d0682117c18a837d0dbe162426185050bd208243548ce925c6019203ac37d062a015401b80750b1217a42be845f0df21b7c041849b1b0e05b2041c6df06fa0c5401b805508be01d42be85890bd24ca431983930682031c07c8493092e141415a84030106006c0d580d5034e15ea06ac03701aa049402b86f90c0e134207cc6df06fa0c5401b805508be01d42be85890bd24ca4319839301aa189c27081250df203e417886970a1206540e481af034e04a20e4c03700aa117c18a837d00ea162499486330afa1b7c04085e9072603541a087eb19ae132c15a82e7052904a60408687018e015c2bd8083040e0ad405680ed08d6105426886130bae04a4275917b04e2272a0d7c45f0afa142404086f9035e020c10380ed03d506be44e81ea832b00dc02a845f062a0df403a8589265218cc2be86df01f2142404085e90726035406381250df20814146808325c6335c12181eb0af503e61be8315006e015403a85890bd24ca431b80c701f2081411284870d7a093a07cc075032a00dc02a80d50b12049437c80f8834f04cc0968f78832b0df418a8055006e16242f4857d024a117c36f80830662081c104850900ba016c1c540f9815a03e430981331fd103e630991de81ab0c541be8055006e01d42c485e90afa031c09280570df208fc8528161015a0d1c1ca8225010652044eb92e310ca18e48e980d3235a0f948ce40d38cc60d74053c17b14b901d602a80c7006e01d405380d30aea42941ca890681a7029c03a8033006e01541be80c7024a015c37c894d01a603e400a805b009603dc30b8d83032a08946ae812b051a090c0f580d5237d065602b8617035e081411080ad03d6175c309912503b2431a07cc07501a6029c4a6803300ca03e414386ca81f300dc02a845f06fa01d4069831506fe029c4a68341024a015c37c86df1b6e006c2398e690d3620fc2d284030a76160407c8205015a04aca25861311cd03e601b805501a61be41be80751b6e11cc1a086df062a006c22f837f1cd21a6c41f85a5080614ec2c080a7129a031c0928057044a020c243812b04620a3435c886501f2140c80a81a681f31ae40b9817b23ca1c444ea40d386fa0c5401b805501a616042f48075014e253409286f901f60adc15d935b0255034e03a8033006e1be418a858f01f201541a0803708be0c541be86df0036034c16d416d806605b2053c0750066015401b845f0df20c5436f8573014e361c0b6c35700c9029e01b8055062a15cc2c7837d08be15743bd8355108d01d601b805506fa117c063812500ae1be40ca807502da140c053821d015a0d7477692091fa610540a5830082db00dc02a807506fa031c0538201006e015418a80750ae6) (ReplayFast.packedGroup 6 0x75c22f93e5034602a40db8259075e3af479684110436206a12cc25304b241d47538f190bda104410c802b28e1096614c8217032e2dac47b873908220ad432a8eab12ba3a22129d0f7213202cc79a41b784a62dac2088ede8153117c9f2806922aa47d4054821704323a6a054cb6b11ee0a0c289877b06be02a4314884d1885068e4138b6b244e10447548e871dba3aec0598ea48337166c0e1808703fa17342e7819b0346493c4a882c12512162495741a38b9a07f404381f50b36070c0cd8259034601a42c483a5216a01d4943924d0582486a0d1c1f503fa17442e680c700d206dc0d142598b9e17342e881fd010e07d42cd81c30336096420993e50a46162421a828709e6031c236820101a205a44fe42598b9a07f4043859b0386066c12c91ab23360b048e0858923b509662e681f50e0a09648959189046208d49ea92aa850f453c8ae82c122e509662e685d103ea166c0e181d72256488492990cf077e254a0dbc58901a206dc1059207218248ec7ad94cf223906de09b9172834743c48d5919b212a44f47988621299d066e0ba803703361c344c591da833700dc39a4177a64211a2054c68b1709013e1d2804e810f05dc054808703ea439405c8f2082ef02a404380b108ce166c2c481f50386066c17b80b902ed066e78f80b921b902a60588467033616240548085010e07d40bb90dc8337021c0fe85cd0b9e07d403481a321c902a604280b10b9a02a40cd808703ea05dc86b419b89c2118c2338555008e0fa422140a98b360b1c04381fd0b9e0b040fa90e90da24432043c3b1010e066c2e680b108c6119c2aa83cb036e173c02384350151066e1d880b108ce162412c859b0336070c132419b8b9e17340588467076211b40cd8087036e10d20cdc0870162119c1d8858904b207f42e885cf0b3616e40eb93d5073211ac14387450e76070c1d782790622066c018915288d7070c21340878162119c1d8858904b206dc23181fd0b9a173c1d2804f08da021a213d15f22a20b048ba40878b9a02c40fe81b7074a013c2cd81c3010e0992027c555009e0f2e038842687630ec405885cf04b2118c20281fd0ba216e40eb9191005f0ebc0239155228a0a64018819b0e7e513c3c6802f1f390ec612c81d707610efe0188dae876342d42e685cf0ba216e41d783359e5a46248aa9191231e00c41d84279a26644d4160913884cb3ca479182c11e4909660db81fd0ba217342e7859b017205dc0e181d7216a01a40d18f4f1ed63c647b68f35042e197c1ce8278834702c423393e508c6155402384430aea163ca34944f034a35fc28483bf29f221948f141778b3607f40e180b108ce118c2e685cf0b121604235846d04b201240bb943b114a1d9419a807682ef05dc9ee931d04ea09bc0b88a7482ef17340bb826504ea09bc1e581a314ea05ac4fe43cb950205ac4ff42598b9e1734058846708d611b40fe858908c642d4127825907960dc405f86fd18ee197c74243cb8b9e07f405f80b10b9a3824452944f11464d741e5425988120962236c8c502ca2094382446b816216c405881fd0b9a119c2e783a50869110e9a88426886b42d4382882506764baa1d2c38f074a42d497544098a461c121f1c045117d068e1f281a286d3161c3d4433f84161a341b4424d8b9a166c02c824d18f20cfc20482bd0816070c76d433f80b2093463c82e90b9a0cfc8a7840d1d5d0cfe45885d10b9a0cfc20683e3042e2db219fd0a11da208545b6427d83ae0e7419f827d0ebe1d7439d865512a6516c84d433f846208cc05688ce80b310dc2e6842500b10c06335865d08d5016618188b906020c0c2e68059067e2dac1768303183a09b418d81fd22790cfe18082ed06061be460e817b146d016602c83030c5622c45b5430180b21b9417683030ba217342e78301088607f419f881917c50cfe9dc92ba860317442e688ad03fa4bd202cc2ed05ce173c02c830102ea33ac4d9430186060934180803712ed0c06126805905da0c0c2e78ceb18cd093621b85cd0849016617682e700b205d401b892280b30c0c17384370b9a016421289b080b30bb418184370b9a173c02c93e50601016621a87050b9a173c2cd8055104a0cec19f930103860bb402c81fd049a09b41318b30849b11ac32e831b22790166126882f00b111ae8a882bd22bd0c066338bad098d0bfe17f82bd0601119622f873288bb15649918203986e05cc101430f841a480a101cc9d158a04e4101909117d9080e64e8559256e2df4136830f04064c6c64f41cf839e05cc0bd89d48887110c633862d16dd10ee20a862d13fa05ec0b4843a88af151c1984455a6361672229c1731571113617687888207040c50a444b98460c0c6204445a2563dac95592531062417a221c62b0c522d8221fcc79190e18bc5b6443b94ea150c553443987e248421ddc3bb193910d61768c2a8867033c0d542498f4e09244fe43b39886060c5aa862b076631e2140c28113f910c619d936288372b0c0b48173144907360e680ae882f35bca068615067607d49b144019fa204cc8e043f785061b721f9d1b3232a0b4c8d243f180ae0b0492143ef85a645721f6c2d324d50fae182852487d3155468a41bf8cd606fa1f3d3dd137d0cde19b8315862a0b4c02b915887cb0ceca1f43e38ba23a6a1f0c0d719ad0f663e98771095e12ac817433587b2))))) (q (q (q (ReplayFast.packedGroup 6 0xdb419292bb033e4ee44318c0e81d351ec0ba405f82e6269a007c2d901d64d7419d8641001d00de01b80f50b6603a4077805f04d614fc0d5830681eb03d40c4400f8066003a0c4c03700bf017c3e1906e80bf15d498c8163008e0cec02f40f5806e50e401b833b02ca0a8407a833b054212e4086822281eb031c14d906e806f03d40c4818b006e0ddc11f8209031a51241d7403781ea06240c582d9047e00dc22d844108a205f445c831907690636220898d08a1062e0c4818102e903d608986f901ea05ba0c4c113022903d608991e1076e4adc06e851f0a7a0ccc0ee874d03120f7c07a8935125e201c493418980660c7a07ac333047e00dc1db91e102260f7c3a481dd04aa0c9c306818b04ba03d44a589670d2625620acc17903022882088c55300c20484282886c819b109443540a981520e0c10e82d723d902a692d9207057a48ea01ec0a90c2d001e003803d0bde02a6008860e807b185c003c0070382031c035803d015203347b082d31e9503360e081590222012406686cd03123bcc9218dc92189062616988c71db638fc855415987de45e2066c1c1022201240588233019a3bcc92191cb005601b42f681df073a04cc78a898511863f5c0ac80cb218a1d049eb929909961b1403140cd818e070416992530b1203342304111a2460b4c88540cd88be22ec00c80ad07ca4ebc26940a980d6012406380b1229e3cfc76891ed2202484403685e103c2231c78a87450e7637f485080350d9a466c910858908c204cc0b48fb50af2033c287403d800e070403580c7016217ec24380210e5a00f4054914f1e7e3b4485085c1042a206c2028b69244102a624385fb00421cb40e080b105a6457476d90ab04a246ac6fe839d0e7a1d84182827e807b02a42c4929c800f07040638007009617ec40880cd007a414c093812d1fae1dd48e5403d85a600f2066d027024e3ed43ba812d233500f67a5903502b63b6c8ae8487045242ac12881e714c204b40f891aa800f031c0c680b1007a001c06682d31e96457476d910b206a01b42f18110819b02c48bc8ef31ec2490ca71912300da17b478a81df03ae07648e5899d218a0acca24828d043d00f601e82d3007e3d8201ecf4b007a442a003c0b1031a065c8bc8ef31ec2448c8298fd7005601b41198189019a001c9f594e30121065e1698f4b22ba3b6c7e0910b206a231c015806d03120334389418d8162453c79f8ed123da409c880921100da17b4088c15b03c23c52054c23d218a45e40638ef30452085449c82ef02e6538c49b804926aa0dc4a468e092675021e04380a924860af493140a985ca0b4c9174087a42247b416d91fa80d701ac1f8843905be47b2035d20724fa0b4c91d405185ce0bc463c404f8222458a017c21b16d500460fa859b038607f4126802f0b9a00448da85cf24de174401c81d723f600c45a387390caa4454917804512a6014477f80a880230044017859b03861744126803903fa17342e781d700d61d1439d804f229101ae0fe824d03ae014689b914921b6455c16080450fc235848b193b120060b248b684cb150500462e8824d005e00e40fe85cd0b9e166c2dc81c3002202c4980805103ae085c0cb87390caa01ac8758953234901ae0eb8217032e1cf43f687390fde1954035895323ce48c43ff8ed480d702c488c9105222e0a64326865f1e3a2fd40d294688023075c2dc85cf0b9a09340fe802f0ba200e410b81970e7a1d8439c86550b36070c00893010336014611885b1031900460eb85b90b9e173412681fd005e174401c8217032e1cf43b087230e7219542cd81c300ba4c040cd8231031a0044043805080230e7413f812d0266197c77390411f9247f401584110b6e01ac008419b84f6197c9188953222d065e0278197288e4652054c23127aa49b2043c235236d013e01887e909d22d1c8b5821724dd00be2e885cd0b36021c0fa81c3033602a40ba89bf009e00bc6fa88ad036e15f49c08163216a4c2405580b300ea463a059c65f24aa44b4868922501663db20dbc1fd009e021c05489bf0336166c0e185cf01be197c980929123be1b44959402f810e07d4054804f033607f42e885cd0b9e16e40eb802e8307197c948925505824892017d0b508c610144df806903060ebc8c8802f066a43920c1c65f23be43441ce821712f1037e8aa9161058245da027c087015205d42cd81c303ea07f42e885cd0b9e1624027818301be17342e881fd010e02a40ba804f0812060e3698982809f021c05481750b12118c4df819b0b36070c0fa81fd0b9a173c3158183036e33ac1d2804f216a4afc4c741b7841e05d42c481f501bf05d485a843500ea037a0c1c17503920b8c03b877b1371037e27984268153066c2cd81c3010e07f42e885cd0b72075c06380a903060ebc06f858901a209941058eb52296104440d4183815222c4063819b03fa17342e7818306261c0c189845f08da51ec0d1c0d502d209220c1c0a91162016c063819b0b36070c0fa808703fa17442e685cf0b721acc22f858908da03440c18413104a27f41f281690401060e5b585890346082c8cb920b21fa0e7413e81831885068e06a8411041a0d7c3bd84a30a264f5c17181071d2102a6063819b0b36070c0fa81fd0ba201a4054898b228a468c12991ae815307f445880c70336166c0e181f5010e17442e685cf0b72) (ReplayFast.packedGroup 6 0x64231833482b30064095c463043903660ac89b08033189c05a8253086a0a2413e837d018e070c2ce812b2636036400c8021268a187c02e84030c7e006c2cf85d505220c1c1bb81ab072a4e7a148c47109ae13544078cd68513070c10e412b853e167468c86f1076e0a6424e847303864c6c2ce82f1053e346463e827d268a06ac0b0847081b30364075c43508c5036629a853100420a7c06c8d190b3a0bc423180c7268a0264075835f06ee11d41a3828881d70cdc02e8531082a082c238841b08ee0834076920524120d2406940d981b2094c23140d9853e14d4010801d05be0bc44378e1f01d61adc148812b27be118c063805d00b60db41c182af04160f8418280d885bf0df4231425987ca4d6a010c617053e118c12980c703860e240108033291a0c1c032804b013236dc692847908120964178934508e1096618382530b3a11449ef84711e661ae410580d88133027c22a4021853e185c231825303860cdc06383cf071209f419f82df05f206ac01a83550fe2008423c823f07060594a7c93df01a6115c12183c704b2470a010c46106ae04d40998099247248148df8215299e008488d447983d60c141b642df8c2e0f3c0b082df026a049c1a0d03120460b4c82442df8c2e118416f834102b63dda185c30b08f212ac256902a88f3122c80f447584fa006c06b94f3003111c619b878909a2073c17182832472198c91e446d857a0b940d391a8844f237c11384479f760b4c7d74197832e082c93086c124b110d6129803c86d30c9c188886c843b08741b443b3888e10d219ac3352625035606a8173076511ae0c093c8848b0914130427584ea098c4b2446185be3f3a1e3c3c7237e0b048cc43c7878e0b4c23044198832198c32f924288bb1524373445b80ae198c90d42d785ae47ac2e3924685af16fc2de91f0855719b4335927c843b0874155845a843b117416b821d23d5117622e91f888cf3ef47d882d31f9d0b7e16f82c100ae3efa16fcfb305be3eb2232cf9f05823e82230d19705be464a22fc2d305824a1222ec2c12459116e1b482df00ae479a07cc2ed01f226fa0a3c26b028e4bb21fcc327007a053c468435588de0fe20cbc19706aa0aac172920a88a301545bf819288730ec404780bc84bb10e422882d704b911468ca82c12349111e22382d7043a451a223d15705824522221c30529251106035866924964a14160921884a3015c12842699e56015c79140f581ea45c2132c2530385095693f82d32479072e12a839d04ca083463c8b01039609a41278b4d0df608a221cd1a723620af48cb4435a2b2458c15e914a86d30da48fb91e905b648121b4c36924560b4c92c4369857a0b9491c401986d20062077c0ef0031044608880188407080c00c443388ba0062007c00f0031109e84880188827119400c4409a85600621fcd3ab00310d961b280188447088c00c41ab835600621f8d32b0031039e0738018811f023c00c408d811a0062120c24100310fbe3bb801887d3531400c4307860e006214ac29500310b7616e801887bf148400c42a185420062050c0a100310f3647e80188797236400c43c990e200621e0c825003106460c88018877f131c00c429b853600621dbc77b00310ed667b80188763523c00c43a599d600621ccd4ad00310e0e46280188703230400c437ba87200621bbd0a500310dc6547801886db0fe400c435fa632006219fd06f00310cd66b1801882cb059400c4333a77e0062193c57300310c7e2bf8018863315f400c43138a0a0062188c55300310bde2ba801885e31c0400c42ef88be0062173c59300310ad62c880188567163c00c429f8b12006214cc58700310a362c28018850f160c00c427d8b02006213dc559003109ae2aa801884cb2c0c617826904be2d441bd8ba084bb08748c94259a326015c30b91a884ab4fb4129cd1900aa225a128c1c1229e196c8a8424d803216240968133201e3e740638432848f1a8c19882a4837f091c0df885f24d508f67aa9263245e10bc85a926c84130b4c918420180461bcc1a8934083bb006422f932a833f08fc05640598032117c06480470aaa4c6c9ae899d00b2109421183fd10f901d60cf807481fb14ec24c80fc837300642b985ff0c02137a0cdd025242e12d48f5417da04240bc169903c82a321940ba411585a640c2028c051033626c204fc6f900310276a3d801983ba027422d811502fa08042bc83cd23c200640dc8213129100661e081150032027c11e81dd013a19cc1a3817d06ea0544159838082fb08240ee809d022a20b40be424b824e3f1a0bec17d1176110412d88bb0496077404e83050e064602125c61703fa077404e870300d2045211ec1dd013a1cd2104c579040300640b4844683c321ac0644115803204540b9844683bf46bc15e91a283bb4f3c0b8829f0f0906de005800901e106961e4812a833f05c43a9419b860601444df4197a4ce47fc02b925e831b4fd4450934c82ff053c48b860e829f185c0089306813305fc77440798a3601e44df836b133e26e41868807013225cc075899a80f326fc4d88835102e1c6c1b5854f130601e428d814e831705a44b74189862e0cfa088c049022105d68e991a305a646ba0b7d16105a6455207ac0f5043a015c8b240f5a2920aac8a6401981ea22ec00c816e81eb22ec00c824a81df01ac2c4808681d7)) (q (ReplayFast.packedGroup 6 0xdda0e8c56b0271066e177816d81aa027c20a84d10c521c1a0a8c32b02a105061b6801d0a76050c0a084d0821308fc1d38138820b042408289d4822f064408b816d158a10cc0b48a5482db064408b8203157a06440e881070406045c0cd824100d2087c1c6832307560cf458d816d20b62ecc14b82fa843f064408b81d103364c4c35c8539206e064408b81d10336411415e8191022e07440cd902a84070a0c101810703224c4c08b81d1033640e2101c1d118d60a0c0c8811703a2066c0349313246e458481c8109024e3f0c3ba910f23ea0b9492581fd1d3e087c85789ab03b229920e8c1910512045c989820303a20ba418882dd0846308a148d02d057a411a0e7c1cf05061e22144c173022e0c4416e842308a62af41cd811726260ba40e84203985605cc55e41ed86060c3a0e8d2370506080c0e7419b823e01a4191813c822f0bdc17382b50622142206cd035057a409a011c4730a11006600e862700320a7c146831f0046036408b80b5033606a629d84c501ae06b208bc0d92702008a06cc02300320a3400e80d905e2167408b800b0c4e019c43785d9016a0a2208bc0230032036417888970dfe00f42ce836f041e0e6c14f80b1014a01740f68033006a074444481a902b2174c037828505fe0d942d7811718f20ba458c42858072059c15191f91dc6230c8b240d98016006418f8033006a0cfc06c843518fa00f43a1889706f21bdc3f288830449036601180190e5e0362123cfc5026646ca06cc033067e00d40118019051a0a7c270801d05220c4c2d78121048e014403b806701b203dc01c880f077a38cc7e28699245a3b8c8b291f91c5e01d409984b3096202fc20784070b5614744aa87170539091e1898627016a00cc19f8035063e0a7c129805d047e4f7c0cd84970136091c142854b280e1e62151d11322ca08d493242918c4e02d40058509051353cc26241ad835614fc0d6427f929a21d4019810d872a04342af41c788d6071a132c17b12c101be037826505ca0af49234265a3e20b6c90a42598036088a12ad149229a0b6c8a34227888e3f12104c2db2049065e8c991eb23de451c0fb81f1213643e410a844882b3056416d82e51d92426c0cb91471bfa079ca584159807204940f3815904fe1d7c39d8dfd0fd23b2a0acc12502b2198c10441ed80aa029430e4125a2ae0b4c8a4407581ee459434c8ee3042a27f2037d26706b248ca011c06f04aa008c03a8019008e513c028829f004203de09282d322ae03dc76a41259d96452407bc0bf06c5030691a926905a6480203ac04718fa00f430b81fb112e1bdc9ad8a0080df008c0288019053e01bc85a803d0c2e355444b82f1024a4104a25812d236d01be00c831f02c2008c033806f00c201d4060809f01ed064e88282d321f5042e8fc922d22ca444ca678f5281ef00546c3874301ee126c42040c18b3a0bc498d874280eb006414f831f04aa008c03780610096019c0b08051044e07dc03a859d05e20a8c3a1407580a2006414f825900ea02b4918926505a647f2037c02300320a7c18f825500ce05840288033044e0cfc0f8874301820bc41d089bf16fe1674984830500ea4992011c019063e0a3414f801d0336064c43b831300460264692402380320a7c064801903260c4c3f8828d063e007414f819b10ee10d412a804700de008c0768439006a042c113845706621bdc1ba859c8217095400c829f008e0a340c9831f003a066c43b806f004600d421c80ed04ca0c4c3f88627016a14ec25f8253087a112c11f8163111a53e40bd831b0e0a4c5c19481ed00aa0fd2037c43504aa006414f804704ca064c18987f1051a0c7c00e819b10ee189c05a853b04a6002c04b834900de01949ef828905e216741eb836f10de14cc1d0822708da042c7d982db1f590a2620d843d082a184c10691fc8327006414f819b0c4e02d418f801d0f7209940c9419b878653ca0c9c43504aa006414f8253063e0a340cd859d05e21bc437b9345051214243c4843d09a2073c1658227070e0a0c02e81f122ae48b4918819301a50a261af8163068a0e5435c80970a120b2c29f80ed006a1e641238457048631e41dd841e833701540cd83b10e09066e02a8289086a095400c829f0336142411386cd01920de40429491045a0d6c1d187070f12134420a81cf13120fec2b68283268508b618488cc833701543828289086a095400c829f063e00741b780a5045a015470f82530d6a4d14052836f01920d4c05e88cd00ca07dc437846d0336065c16d83bb07a240da116c253268a08b431380b50a1203243998353017a01c44668065092e07dc236919d24261b3c911428980320a7c4db4265813e0a8c2ce425584ca007400c828d063e09540268019051a4d3444b8d1905e24adc3a1425582860d7c0b1805309ba0e5c24284c2832f1984336915082b347f4331914882572b0c0b98c2e821707e4181852c804340f40938fc48033008400c82f101d7225c0e1402180320bc444b803d0b3a0dbc70f8627043a008443780b5066e1adc075836d014a031c9ef810b01da11d426d812b045a082c182927e825704a418582e30cc60952075c01905e2225c01e812a8033006402881590b9a4c1c01e80eb0be6225c1ef821107f20ccc03b83d90e862534151415985121fc40ac801900a20a44556819685230064231428982b2) (ReplayFast.packedGroup 6 0xf4015c20b00020874036802b22c63d4492c921f05ce0a5492e80190cc601ea015c00100560b9c14a8019055601ea042c17b07e901ee2d08c7880db0214035c001019100ee02593788057000407a82e52295001e13381028003000406a82ef000e0f6c0e193130382094c189820b0ed9001e06a82ef000e0a7c00c802b007601aa015d489216a0004003802b28960a7c1778019018e093c036828f045203445988b33165e082c1fb402b853e00aa036c00728960a7c13e80c700024afc09b8135025e11941c9827f005711bc1fc4007818e0354015800700da024403d803d0bea074400080d50122512c00e861702aa016c02e803d0b4a0c6405a8371018e0c441778093023a15140d44093807a17d42cd817f088901b61778253007a00ac05a800106e2031c18882ef00da0bdc1bb839502c20acc00e812113c253cc0d4406d81aa001c036800105de02641b880c7039e090404982d302de198c9124093a53e46047b28753085e08dc427406da49649543319160800f00ac177812b000d00ae063802b216a024a015c627000211f405881b31df246047b2921900da0864208802b0b861e2c03f40938c4e031c06a815f00f600f414785f5016603540af944b00020dc4126914481230a240af814880e7098c12d8b568003000485a807305de094c01e800080e700041ed8073053e000406a80932896032c06b865f012246aa06bd23d026e46b2065c0910196197c8e082c12335032e8e182c12339024609b81330196197c2f580911fa5032e0968137080202448254093853e0004a258279026e04b409990051f2a02460198e81084e4dba039c0912312024406a807305de01ec000918f22aa3af48b080c7289610447968069085e307404988bd16c2086c1d7409386320bbc04f867d258618d2048c0d505de0004048865f1e064894063944b0432104403491df073a072c43f8b4c812301cc17780010122494c91080c728963dac034890f085e0ee2048c07305de0004926921b1df6031ca258f6700d247540e581f503f6449c6e490ca80f7037c0c1925324420b04946407387b6000606a81d500f60004039829f03820a22039c00127ea01ec0ea82ef00e645e475b914d0386437c8b884110bf2031c134917b023608e40e48baa80e7000403d81d505de03540e082890eda09f414c801d03864c4c2d2808104463494039865f026a3f5a039c1351fb1000603d82ef01aa00040358337088200ee0b2819f0076066c02a931b087500ee177808f0159000603d81d501aa0a7c14480c702120a7c18c828705de01ec0ea80d50162001c0cf87f51df248649258f6504321044015806d007e01fc38f80910f5254143c88203003601cc06b905b02b621ec53b803b013e08a433e80011fb9024614f8ef90162031c7b2806d00fe1c7c39380d505de14c4049905b02b621ec53b80910e1e215c12f80cb01da29a2084c29f03aa460206bc01b053e0bbc17c8cd704b2375420a407b83aa0bbc00c807b2301024e26080d7035501ee177825303860bbc0848627016a074c129801903aa02c494f8ef92432492c063845f0bca3d94143831900da10bc11b803f01261ca49f587210f2a0f4c254807b0c7e16b430f87a90fd61ad43d5407b83aa0bbc00c8ef9018e3d940368319050e042490c802b0132189c05a80b1041e015403d863b0296187c7ee87a900664ed20eac2ef021203540d9801904a6074c0e1816f0cc608320e9c2ef03a60154a1141b38366001c06a866903aa07040b741d5853e070418a41b381aa06cc0af865b0cd20a7c8a880570ed906ce06a8149053e03bc3b6845b04a1052695586632311042606a82ef260206cc0ea81090292087c144c15f253905262ea85d3074a16542ce410981aa4c040d981d502be0bbc10f929f23024a7408480990291087e06a81b30b36087c33181c302dd087e98081b30b36070c106d22505a649520afc20d0cb6057a106d29f0cbe46020eac59b007906ce980859b01aa0bbc14f8019038600f40b2c76d01de0cdc32f866908320b04909414981aa0bbc20a841b041a48948aa866324310506383868b0835035606a819f01aa05241778141053e001c1b6819b09a201548e2414181aa05940d9823f216a05020d9c0ad01a905960e080d482930354177812b84a64d1206ac21f0256070c0a4829f06da0bbc0b284d1013e026498d80d5253a494c169922082cb04ac0e18149053e031c18c828706da08fc620835f0a6e05ec0248a0503aa15aa0a4c21f06da031c0a0816518810506177836d053a0264268412b85120a1c2cd82ef04a6050414f85a70366031c14f8319050e0db41778c79025608fc62083cb0a6e05ec1fa89fd11c24622095c36d05de31e4095819b041a48820a0c2ef05120a7c12985a50626031c0a08403003606ac1af836d05de02c42688149013e4c6c21980d505aa0bac82f414185120c4c18c828706da050424a833f01350a2614493f505de094c10f8297053b0db414e806a852f0db462080c702cb05ec0b2837b14b90a2614480c7052d0a260638288853b134498d819a8513093c5e3421f85de00f412985f506da031c144824f051e512c10f829784164afa144c03d0bea031c12782ef04a60db4a25829f051e15ac10fc229174a2cdc18d874e84070c64143800b0012007420189a482ab031c0aa41d583aa))) (q (q (ReplayFast.packedGroup 6 0xb1c02981cc815f0f6c989817f097a1cbc0eb8017064e4fd41d89435077e076c1d083a305e2070c00e806b07aa4aa40a380af05ea02241a6832d133a0b120bfc1d7020300ac0334007800e02ac0bc8101132d05f66c3944e82d7098448a816b0309059e01e90b50bea53aa0b2c43300ed04be0978a2302f2268a097c181025d057e000846282bb0cfc019887928d20d7a094c2f728d201840b080150355008e23b8022822b1ae4094830b0b6a04520acc31306d10556284802a829b000408b414986aa00ac43c8408827b48dc92582e523e904ee150813706760d1c65880fa826f046c09380ca826b07d43d2824e825f05ec4ad40cf824a033c0d6412ba62604b4051411da08e0b9482d411b82fa047408d901e81af04cc06b41258266032a086c395021a058a090c2912071047617282bd2065046e104817c821723c452e410586de07ec0fe8c0f003201a2055c56702ba05a4507868b1429004e1b78013014a4c7c1028f0d044a219c0f7909d1085004e1b780ab06a600043998013051e08b2077c0170a11023e9b582f9291a00d4047823f0e5e02a406581330146208406a81011652037e0778166811f037c17c936b002e04f426480a9011e5234065838919ae0be401a82230209023e005808f0e65037e17c800b07124dac06f8cd702160224399410b81be0e2466b948d05f21cbc9b58035019602a49ae81058bae04140b3887303d1041609980a305c203be08282ff05ca0b6c84d40df85f21cbc9b5823f291a032c01a81330146208406a81011652059c22182fe81ab005c154832e8197032c11340cd820e25aa05ec18b12c1005e00b80668147037c1f9408da3ea0b6c90c40178002032400b8001019a045c058831301460e6c178808d264a02b430b8103006600d421280bd07e2156c1d8839102020ff41d48d6b02424bd41078f33104205645fa828505fe0afa051c389002e000406681170626138430b8103008e00cc0db84250ab602a431386870de20ea406a817b0146146413881390bad035609980d518862c1c4f2814d07d5035630b80d5024e03bc0f581cf023a40ca077cc4104be095a054c001021602a2066c3132625005e1899313002e000408b80190c2e02a40438103000251ac0198035036e00e447289fd0f021a62017c3310d46037a00bc001022e00641898103006a06dca35861701de005c0669313005d033600c83810346040463c82e9087d005e00b80cd023503be000811700324c4c077411b9d460b9474d40cd881a2e6a017c001022e0064a3581b7005e033410a811a819b00bc066821702372dac4fe82e902f62d3a085c25502130af4172915a820b079c17f40cd9da20af476d402f820a0334206802e820b3abc15e8eb08207000439b40d18002034206fc0df057a0b948d440ff8016004c03240fd8276121c2fa841681bf466416d919280fb000413d82b480430004010807d01be512c0a7803d236a018ca7a85a881bf000406f407d8042000403e80df810e0704041407d8042512c0a790b5007a018c2f994f500fa03368ae82bd229d01f633283670d8a4a9a010c00101be19140818083004219ac333914d057a07048ad402181be1914081801d0002041433481bf051a0c7c04180ff00fa01243a4802080fb000403e800d006651ac11184250d32092203ec0010d9a00e410b8e31038247e4058806500fa075c0858469019a1cf477187f301fa1c8c34c800281ff091c01980fe820b000404181c10151040e000944b029e42d401e819d0be60c0407a865f279a44da07ad1b70d8a49d206fc0010702015407a805d0206512c01d814f216a00f42f994f506020f043ef833d067603ec17986e110ca197c06f8fa882070e0407a805b0002020c08186670cd2055c09241038002020c1c080f500b6040c335914d057a055c8ad41038002020c1c080f500b601740eb91f922ca03fc366807d065600e488982c908d21ce432a8d61037648b490f8f5281ff46cc123812d1d0240f207ac0010c2e0cc435182070cd219ac8d940df8e1207e4136828081b30c4c06c9313010d036606c831300664bcc07a80df204e47b4096919b03fa4f8c0988389008e0c1c5d98f3f1092018a07ac31325e6181481f922f025a46d40fe93e302620e240238307176608f47aa8abb00c5037e18992f3057a40d4096944b2355036606c8f7b025e3f4418980f501be03fc7eb92f31f820af47da40ff85ca3ed207ac12f1fa20a7c7f140d981ea0c4c07a81270206037c07f905325e60362081c29f20bd03fe172902681eb04d4093904a81bf092c81f40d7825a04dc7bb80d71ee6037c07a40d7825a04dc7bb80d701eb3dd414f8f7c81af035c17283db034d037e15e8f7081af04b47b840d5800200d40658fc50072079c09240cb81960b6c1728fac81973efc15e8fb28183032c06a80c105ca0b6c8f940d584160354065829f24520b4c92b40d581fe48fa068c31f022d032e92480cb24d20af490b40cb84164a0c14f92a4818f107415840b58002045c015850907d209ec04c40b3a36e42748da40a98002029e09291648133029c62040938c8a025403740918ac20a9c195407b86360c345fd406d820a2862027c3310d3a0cba015c00105ce01b401582950032168463c807b076602a433590b5009d01ee1ed802a80db00ac000806d0be604dca25825c80db) (ReplayFast.packedGroup 6 0x451484c8f3507ce533c0ad80b904da25a2022c00100d60b7401581170a12077400e80450906130c108804d006a0f6c09380471222012c4ce8fb91f9a0b947ee404787b603ac023404b800200ac08b8509064e0fa4108807d00d22a9445a80ab055901160c58001006a0c9c0c8807d008a000409e8127025a3f0c8d78d87009501160008035064e0efc093812d07d20114293801d05ba01f406580e70322361c4ce8175064a011c108859d0276134420a81ed0835011e00081bf01690116000806b008e013c15e8fcd00660112027cfb92346012e0fe899c808b0c9c03e800103223f348de8d87026100d601a905b008a0f6c81c4045808a4144160902c808b00d482d8045208e02bc0fe901d201e000418c90b500d2418c1ce835d1afa04d201ac03520720b4c8164035809e41440229047009610140008d491a96070402693f528be4c4c8318fff001600d41cc8e971fea031c0cc905e809f015c816404b808a057c8234045a05a10dc08e83db0241010e17e8035006601a402e808f04861a8c07e8431281900c61c580bc8053134421d805502d900260048001006203bc2848287008a012c0218029038a1d0c0db946907ca4c3a014c029008a002400084f3008606c43a140438096011402180090062142407780290002013c27991e1038d013e18c839502c60a7c0008231014207142ee805103ae0a7c00081f702ba11ac09789bf13060a0c136804e80a308c40eb809f034211ac0978961050605ec027cedf23ea230c857404b8096011400480010d720914060404b808a0024018829f0a1203cc0a84045813a00c40778009053e01a41918001008a17641d84045806203bc004829f00d20c8c35c803101de002414f8069064600040b580c0808700240008076806300240008077006200a40048001035e02fc1718467035e052c19f8960806300a40048001289e21e407f8047079e01dc171803102ba0d0408380b9137e113c3ce896904ea09b4244896280630024000944f009601dc171803310f20884094874312420452016cfb905a63f72014c009066e0a7c8c08009066e0a7c0b740098012003612a8109014d0026012821d03661424077800d01f201441f883ff0012513c0788137024a04bc2ec80a307463822004c025001a03e406280770012012409480cd0235003610e85090366009403b8029010e00640168311001a012c024811b026e00c404e931d261e0f942794031801204a407782210e860c94095400d804a513c030800d035604da016c04728d2513c0db819b019603dc0a580bf245a0a0c4ad4029804a087428486270052011ca34944f006a06dca358075007100a63138025005200b405c89bf0cd210941cf89b0805b069c1698f52805347e479c8669017226fa012c1b3003a087418f8509062203bc0eb80b1015201740148019010e00c405181f103ee010c13f81ad01960b2c0a28497009e00e410b8025005a479c8fc90fb0cd201143a380bb23fa08cc4358f38809f06cc0148019010e013c0544043836600a400c80870152010c027c66b05a231e4206819d05b63b3a021c21d036604dc08d80ef0062028c0fb81f10052006404380a90162007418f85090072085c0128de923ce47e487d8499008611240f091fc80630874077805d019d009610e80ef036600a400c8509063e007404380a9043a00940ce841118f219a4335922c804b016c01280c90b860174188847d03ae0b4c15e87f318f205dc447803910d607dc24c81a911bd00a610e80ef0152142423e81d7080a013c0fb802900fe02b415e85cb00620f143c7871527f2066a056c21d01de013c0fb802900fe02a40c782db015a1d1439d8dfd1d9502b6014818f043a03bc02781f105b6064c02280a903ae254c77f8231015a47f20c7c21d01de013c0fb802900fe07c405481d721fe01140c780dd032e1d144a98eff046202b49094197880a02a405887211d9e0d8410a8002831f0874077804f03ee00a403f80a903660c7c0eb850901960ea413f806f023617240c787450e765214767418f80520874077804f03e243fc0eb8d61031e0b2435c80c080ff00e415e82db213d00a610e80ef009e07dc014909b075a42a2014c21d01de14240d9831f07e20ffc076819d0192013c17e840500ba02a4058847d03ae085401481b90e7a1cfc39187610f1a000c03f817b0296001413b80cb075208c411782d706a64db41e2819683734fe46fe91ea809f0874077805d014604ac02741b3836606e4028813d07da480a0cdc19b033906e616e83f08367087408b8508834f3d247a282e51e6d067e432832b0145067676a8ed905ca3b220cdcee305a63b2a0c5c14d02a906166b0940307c5033e096804f819e046a01bc2bd08560b6c909402f805e075c057804f04d60ccc00b80370712185c692808f026d0406a368a8481ff03bc080402f83ae00bc057806701fe1cca0c1d003207a198c820417f8cca19b482a408983f202547cd402f83ae013c30b80af00ce00ac04780ef064e05fc243804b133a10941f8853109be06e49ce82cf198607a41618089005d05fe0eb80670056005c0278617015e023c054838901be00d403288ed07ca0b646c38136815f0004033405384e61d42027c1d70d7e0f6c0eb931302fe02bc03384bd0e5e048c0eb832727ea076c1978331009e53e41a5814700d6)) (q (ReplayFast.packedGroup 6 0x8c29d400f8016512c0058011007a00341298381216a00042688029087a003c010926c8023002c00281fd0056002c01e800d04a61694002803f0002007401d806928660a3402e810500d60274434853b0352008c1d881a3001e036469280d6801f46d48cd82bd23550036005803d0b4a0014008803f0002109403583bf2896003438280050016004401e85a50002109400f8019007e42d4035944b001a003c1df814f0de2004c012802186360082012c0f524ed008627e8a2d0272145a009c0050016004401e85a50002109400f801303f6006401c8187001e512c31390b50bea176c0a781d7226e46ec05990eb032a46548dc8677046a19244a985cb0b31007e98d887c8027006401f800b000a004401e85a500021094035944b001a003c02e86270bea004c3c49137016643ac11a8256803300fc0058005002200f42d290b500021094035944b001a003c02e82ed00b2004c0ca82bd226619948ce400d80020f34006863c802700fc3c4810d00f5003e00580012896001402e803f077e01ac1f883ff0a62109401e814f001e25b498d82f109a2039404d400f80aa1c14006d2f50722004a005c00503ae00ac00080b1004a0034189805d0016003c9b781250196028c0fb801f00420c8401383510836134418280e3003210143c482ed007247e40cd8003a7f208549bb800280330004012800b000a017401580150626003c9b7812501460084190802706a2007c00c8029010d009e000801b19ae025c0644021803e000401580250626002c002805d001e4dbc06584c1002a007401f81f9033e008408c81470031007e000802b004a0c4c005800500ba003c9b78125014600fc1e683250c8a009a007c00b0056000400a828d000a016c02e8025062609641ee811905364d540cf400b8056000400a828d000a016c0128313026e046c09680a3003e09641ee931b0c32024c037802100324c94007800a803f0004002802b023604b405181f103ee04dc02e80250626003401f80b101f64ed419282b709be01bc017807f006608fc00584d100aa08ac18287891c720bb400f8285042a05cc53f4033800200ac08d812d014600140128313026e03ec192800d00661344620813b010900ce0008025005604dc0028313023604b405180fb064a349400d800d0e6604ec0398138805f00fc0008025005604dc002805d06264ed426f811b025a028c07d8321064a07c40fb800d03ae02c4017823f27fa0674019922d01a648c2019c033060a034c14591ee80674424854924500820854a41402f80021344182844d2459007e0ce80370335001630b80048017194c2138140800b00ac00a828d0002007404780ef002e00fc002801f023601ac02684bd090601944ce934d0a760cfc00585a70b3616941588425005e010c2eb803329f2090c80882e52025007e0158015051a000400e808f01de005c01f812d024e007c035804d097a120c032899d269a14ec19f800b0b4e166c2d282b1084a00bc022803300870f341d880430d5200b2022cf9f05ca3e8a021c3cd07621b8c31e4033805603542eb401f824e04b40158015051a0e240008017001a032c0518d250eea2374697809f02a6006406f808719ea1d52002c02b0002023c002903d024e3f144db899c800b00ac000808f0162007c08d9025200e070435f93f502fe41547f98ffb1d26172c0ec840b042a0ce400280b6803f0004015812d024e010c00f80d506620cbc019802b002a0a34000801d011e03bc09b8d1d00d601342618071039a0b1a00fc0010056049c0478017007e0f341d8801f0c8a23749aa802c8087028c7d2804d1339007e799802b0002023c00a8389002e007c0218045133a34940268d2f001a00643358086808b070409b4043802a00040418019264a34947ec86651f2d007e0158001011e00cc09b8f970d7e129c7c2801f165100ce0198102807f00ac19380d102a900ee3828014805b02ac01681271f6e3f2c1728fda805b415c81482e52085009e07d8001026e01bc0558383021e14fa00ac00105ce062c00a84cb005a011401382bd000204f4a4090af03220c9c03e9257057a4584000813d002a00f4a258617216a176c2fa81df03ae017492a910f26de08d416681bd069e3f0a013c045002a00b40468015005a011401d8027016247d48aa8f43007e10b402184590f6e195401e944b0c2e053c2fa81df03ae48a49d891028087199485a922480770054a408045005a000417491f522aa053485185090952132c914944b03be0794021803b22060b340c240458002480c0008015005a48dc169926b008a512c8de4045800200540a68509064e01f4265804302664dbc7e6402d8992062a013c001022e005428482dd003a120c262827b099600b417282bd24963b7c013813300864dbc7e1402d8002045c00a850905ba077400e8483098a09ec2658ed322aa00b4099804326de3ee2016c01523ea0b6c90c9481214601240ef804f03fa07cc0a588872205009e058801503be0af4024948103e607f44ce91611f86443c85781d9042a4fe439e8723004d00560238045006a005401681c1024e3f747ce8fe91d1e198c05f89be805b049c0168fc2802b00cca27945f002a00240ac822302f9011e0228035008e019c0fe812d0e15011e022806703fa07ec019945f28d200ec01a835f025a01a48d790f72346) (q (ReplayFast.packedGroup 5 0x26c42a6800d060a062400840098036002200ac4dd25ae0582001c001002a05ec4b0800102ba00541cd8002802b000400a89a7001600041c6826b0032007c1598027063a0c5c4b992bb1335007e00c94f906263ccc00089b913360c5c01440198016000400c89c105e20dcc1e4868f01dd006600089bb003226e400f896126aa4c7406e84291305006600089bf137613c4182801912c215440c48f331335006600089bf060a4c7407989830dd2266a00ac015000200641f789c10762267c1868023004a26e200cc001133e0c3400c802706e226e4014c02513824c6c018402780020bc44e0802502b226e2012c001041626fc182868b0a921e7c29289610c564c744c140238016000408840198002098400c40218c8a022200fc36b06fd006e18981488027006c0c0800d8036004c000801b02e60574006401b802a00040bc8171145a0574555400f864621bc2ce91d68017002c04e800105ee00c2005c00b05ee003a00cc0190b6a00040b289bb02f201b200cc6b9023e0064822900d0036030c74a401b8d72047c00c9045201a00044df866d0cca19ac82c9061213a018a00cc11f0d72082c827829f0069000e001800100bd005600089a68027000413240119356266a007caab001b00040c0896e801700040b98171134d00160008066800725bc000c015003a00ac146800500b60174005803f00024c4c0e184bd132a14ec00183c301d9000e01580150016070c2d293130e5e0074146803f0036020400180550e0a0ec40528412800700ac00a828d003a00040059313007e070c2d28081001a006c2cd84bd0626001402d815727ea1cbc9ab805d000607fc0da842101b60aec00783cd076232fc6ac8353010600440808385027e05a4561868b15950046002805b0016055c9fa802b0e5e04b41c98100801f002c002805b000200ac989872f031a055c9ab800f00f63004176812d0305003e000800b000a016c9ab800d02ae0a9400884d0800700ac00a828d003a002c989803f038616940408005001e0c940fb80030023003404c823f04ae001402d800b02ae4fd49ab8001060a0a8c1768c2b04c605ec085917a800700ac00a828d003a00040059313007e070c2d28081001a1014002805b02ae4fd49ab81d7016213443c4830505da45941428ee323f200e40bd8002801f00ac00a828d003a00040059313007e070c2d28081001a006c25e8313000a016c397935700ba022ca7a80fb065608041e6802c801b002c9fa802b0e5e001402d9357002a0a340918001013e41f4992842501220b62005c01104221b7c015800b007a00342d28005007e017402d89952636003c03588690a7e) (ReplayFast.packedGroup 4 0x9809d0002004c08983ef0762001414980110006002432281f9012a00840078e8c80070c140098383002e0074002829307de044c0a18009002a002c0d286450026000c00389fd001a45f2002c00500260e0c0898015197e000c50b400b8722059ca258dce8013004c1d8838300460064002800b002a00240a78dca8003000401840198002056200bc00128d1005600085b08023000443c400382f2000a007c0bf0005003613780028017002c00a400380020034001809d12c1000e000800d00220bc44e0800f13361a3400189b10a9a26fc31486ef10261c5c3b3816901c20ae44b78631133e53e44c189bb10de13c43d78972801f002c000800f000626c44df800d00220bc44e0862901d23ccc4b08835102a1fe400c8973002e18240f183b5086e19d411d859700a62644323838f0efa081456c889710a50066000800d01d24aec1c88030801f0004006801105e22704001800f01d23ccc03c8960801f0004006801105e2270400189b1137e18a44dc868b08ba204c38b84fb1336191418b82130f5e267c007897280230004006801113820fbc4b78169068500460058001137e000c4d88011133e00644b0883510261c5c372800d00f20c4418682b306e2138418282610db1006600080e90019004600089bf0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33111 : (runProg 6 (evenMask 217) (s33111,get4 s33111 0) p33111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h63 h64 h68 h70 h76 h80 h88 h98 h100 h103 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R Z7332 u88 88),(R u1 Z3 1)⟩,⟨Z1042,(R Z5107 u103 103),(R Z7746 u98 98),Z1042⟩,⟨(R u109 Z1917 109),(R Z5659 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2617 113),(R Z6564 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z271,Z4232,(R Z7506 u88 88),Z271⟩,⟨Z1254,Z5224,Z7820,Z1254⟩,⟨Z2150,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2150,Z2150⟩,⟨(R u113 Z2934 113),(R Z6893 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4576 u100 100) u120 120),(R Z7592 u98 98),(R Z511 u76 76)⟩,⟨(R u12 Z1416 12),Z5364,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6156,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3306,(R (R Z7030 u64 64) u70 70),Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z4809 u120 120),(R (R Z7677 u64 64) u88 88),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨Z2469,(R Z6412 u98 98),Z2469,Z2469⟩,⟨Z3615,Z7204,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3980,(R Z7354 u98 98),(R u65 Z32 65)⟩,⟨Z1128,Z5139,(R (R Z7762 u64 64) u98 98),Z1128⟩,⟨(R Z1971 u98 98),Z5723,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2719 113),Z6596,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,Z4326,(R Z7526 u98 98),Z340⟩,⟨Z1330,Z5261,Z7840,Z1330⟩,⟨Z2185,(R Z5864 u120 120),Z2185,Z2185⟩,⟨Z2992,(R Z6952 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R Z562 u76 76),(R Z4632 u103 103),Z7616,(R Z562 u76 76)⟩,⟨Z1441,(R (R Z5402 u63 63) u127 127),Z1441,Z1441⟩,⟨(R u109 Z2314 109),Z6214,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,(R Z7106 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z921,(R Z4849 u100 100),(R Z7695 u98 98),Z921⟩,⟨Z1639,Z5535,Z1639,Z1639⟩,⟨(R u113 Z2509 113),(R Z6452 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3656,Z7239,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4124,Z7373,(R u1 Z102 1)⟩,⟨Z1187,(R Z5167 u103 103),(R Z7781 u64 64),Z1187⟩,⟨Z2035,(R (R (R Z5749 u63 63) u120 120) u127 127),Z2035,Z2035⟩,⟨(R Z2784 u120 120),Z6618,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4390 u103 103),Z7547,(R u16 Z368 16)⟩,⟨Z1356,Z5296,Z1356,Z1356⟩,⟨Z2219,(R (R Z6064 u70 70) u98 98),Z2219,Z2219⟩,⟨(R u60 Z3054 60),(R Z6985 u70 70),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4714 u120 120),(R Z7640 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),(R Z5439 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z6272,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3496,(R Z7133 u98 98),Z3496,Z3496⟩⟩,⟨⟨Z960,(R (R Z4903 u63 63) u127 127),Z7713,Z960⟩,⟨Z1735,Z5579,Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R Z6484 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3713,Z7260,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R Z4175 u120 120),Z7393,(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1209,Z5193,Z7801,Z1209⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z5788 u63 63) u100 100) u127 127),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z2846,(R Z6672 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4510 u63 63) u127 127),(R Z7574 u88 88),(R u12 Z471 12)⟩,⟨Z1394,(R (R Z5326 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7009 u70 70),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4767 u63 63) u127 127),(R (R Z7659 u64 64) u88 88),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5473 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z6371,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3547,Z7158,Z3547,Z3547⟩⟩,⟨⟨Z996,Z5074,Z7730,Z996⟩,⟨Z1819,Z5623,Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z6528,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3774,Z7285,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R Z7338 u88 88),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z5116,(R Z7750 u98 98),(R u93 Z1077 93)⟩,⟨Z1936,(R (R Z5679 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u60 Z2646 60),Z6570,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z309,(R (R Z4251 u63 63) u127 127),(R Z7510 u88 88),Z309⟩,⟨(R u93 Z1287 93),Z5236,Z7824,(R u93 Z1287 93)⟩,⟨Z2157,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z2157,Z2157⟩,⟨(R u60 Z2950 60),(R (R Z6900 u64 64) u70 70),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4591 u103 103),Z7599,(R u12 Z522 12)⟩,⟨(R u60 Z1420 60),(R Z5373 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6178,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7056 u88 88),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4817,(R (R Z7681 u64 64) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2478,Z6420,Z2478,Z2478⟩,⟨Z3633,Z7212,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3992,(R Z7359 u98 98),(R u1 Z41 1)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5143,(R (R Z7768 u64 64) u98 98),(R (R Z1144 u70 70) u88 88)⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R Z5728 u103 103) u120 120),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨Z2748,Z6602,Z2748,Z2748⟩⟩,⟨⟨(R Z349 u103 103),Z4336,Z7533,(R Z349 u103 103)⟩,⟨Z1337,Z5266,Z7844,Z1337⟩,⟨Z2189,Z5935,Z2189,Z2189⟩,⟨(R Z2996 u124 124),(R Z6968 u70 70),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4648 u63 63) u103 103) u127 127),Z7625,(R u12 Z568 12)⟩,⟨(R Z1461 u124 124),(R (R (R Z5414 u63 63) u120 120) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2318 109),(R Z6232 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3384,(R Z7111 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z926,(R Z4859 u100 100),Z7699,Z926⟩,⟨(R Z1655 u80 80),(R (R (R Z5550 u63 63) u100 100) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),(R Z6460 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3675,Z7244,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4132,Z7377,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1193,Z5173,Z7785,Z1193⟩,⟨Z2041,(R (R (R Z5760 u63 63) u100 100) u127 127),Z2041,Z2041⟩,⟨Z2790,Z6632,Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4408 u120 120),Z7554,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1360,(R (R Z5306 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2224,(R Z6072 u70 70),Z2224,Z2224⟩,⟨(R u60 Z3061 60),(R (R Z6992 u70 70) u98 98),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z671,(R (R Z4731 u63 63) u127 127),(R (R Z7644 u88 88) u98 98),Z671⟩,⟨(R u93 Z1491 93),(R Z5450 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),(R Z6290 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3505,Z7139,Z3505,Z3505⟩⟩,⟨⟨Z969,Z5060,(R Z7717 u64 64),Z969⟩,⟨Z1770,(R (R Z5586 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R Z6496 u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3722,Z7268,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),(R (R Z4186 u63 63) u127 127),Z7490,(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1214,Z5199,Z7806,Z1214⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R (R Z5795 u63 63) u103 103) u127 127),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z2853,Z6682,Z2853,Z2853⟩⟩,⟨⟨Z491,Z4520,Z7579,Z491⟩,⟨Z1402,(R Z5332 u103 103),Z1402,Z1402⟩,⟨Z2247,Z6126,Z2247,Z2247⟩,⟨(R Z3180 u64 64),(R Z7016 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z4773,(R Z7663 u88 88),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u29 Z1509 29),Z5479,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2384 45),Z6380,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3569,Z7165,Z3569,Z3569⟩⟩,⟨⟨Z1004,Z5079,(R Z7734 u98 98),Z1004⟩,⟨Z1824,Z5633,Z1824,Z1824⟩,⟨(R u49 Z2589 49),(R Z6538 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3799,(R Z7289 u64 64),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7343 u98 98),(R u65 Z23 65)⟩,⟨Z1102,Z5121,(R Z7754 u98 98),Z1102⟩,⟨Z1943,(R (R Z5697 u63 63) u127 127),Z1943,Z1943⟩,⟨(R (R Z2676 u120 120) u124 124),Z6578,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z321,Z4262,Z7514,Z321⟩,⟨Z1304,Z5245,(R Z7829 u64 64),Z1304⟩,⟨Z2162,Z5845,Z2162,Z2162⟩,⟨(R u60 Z2962 60),(R Z6925 u70 70),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z554,(R Z4606 u120 120),Z7605,Z554⟩,⟨(R u60 Z1426 60),(R Z5380 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),(R Z6188 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3321,Z7066,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4825 u63 63) u127 127),(R (R Z7686 u64 64) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5522 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2485 u80 80),Z6432,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3642,(R Z7227 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,Z7363,(R u1 Z45 1)⟩,⟨Z1148,(R Z5152 u100 100),Z7772,Z1148⟩,⟨Z1998,Z5736,Z1998,Z1998⟩,⟨Z2757,Z6606,Z2757,Z2757⟩⟩,⟨⟨Z353,(R Z4354 u120 120),Z7539,Z353⟩,⟨Z1345,(R Z5277 u103 103),(R Z7848 u64 64),Z1345⟩,⟨Z2203,(R Z6046 u70 70),Z2203,Z2203⟩,⟨(R u60 Z3009 60),(R (R Z6973 u70 70) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4671 u63 63) u127 127),(R Z7632 u64 64),(R u12 Z575 12)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5423 u103 103),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6248 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3460,Z7123,Z3460,Z3460⟩⟩,⟨⟨Z932,(R (R Z4875 u63 63) u127 127),Z7705,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6468 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3684,(R Z7250 u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4151 u100 100),(R Z7382 u64 64),(R u65 Z126 65)⟩,⟨(R Z1198 u88 88),Z5178,Z7789,(R Z1198 u88 88)⟩,⟨Z2047,(R (R Z5770 u100 100) u120 120),Z2047,Z2047⟩,⟨(R (R Z2835 u120 120) u127 127),Z6654,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4434,(R Z7563 u64 64),(R u65 Z440 65)⟩,⟨Z1375,Z5313,Z1375,Z1375⟩,⟨Z2233,(R Z6082 u70 70),Z2233,Z2233⟩,⟨(R u60 Z3068 60),(R (R Z6996 u70 70) u98 98),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4753,(R (R Z7648 u88 88) u98 98),(R (R Z718 u70 70) u80 80)⟩,⟨(R u93 Z1495 93),Z5457,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),(R Z6354 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3533,Z7145,Z3533,Z3533⟩⟩,⟨⟨Z985,(R Z5065 u103 103),Z7721,Z985⟩,⟨Z1789,Z5603,Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z6504,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3739,Z7273,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4194,Z7497,(R u65 Z233 65)⟩,⟨Z1219,(R (R Z5207 u63 63) u127 127),Z7810,Z1219⟩,⟨(R u109 Z2115 109),(R Z5807 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2864 u64 64),Z6696,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z503,(R Z4540 u120 120),Z7583,Z503⟩,⟨Z1407,(R Z5342 u100 100),Z1407,Z1407⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6134,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3195,(R Z7020 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4785,(R Z7667 u88 88),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2397 45),Z6388,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3589,(R Z7178 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1023 68),(R (R Z5087 u63 63) u127 127),(R Z7738 u98 98),(R u68 Z1023 68)⟩,⟨Z1832,(R (R Z5646 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u113 Z2603 113),(R Z6546 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3825,Z7312,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,Z7349,(R u65 Z27 65)⟩,⟨Z1111,Z5132,(R (R Z7758 u64 64) u98 98),Z1111⟩,⟨Z1948,(R (R Z5713 u100 100) u120 120),Z1948,Z1948⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6586,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z329,Z4314,(R Z7521 u64 64),Z329⟩,⟨Z1322,(R Z5254 u120 120),Z7834,Z1322⟩,⟨Z2175,(R (R Z5856 u63 63) u127 127),Z2175,Z2175⟩,⟨Z2982,(R Z6948 u70 70),Z2982,Z2982⟩⟩,⟨⟨Z558,Z4615,Z7609,Z558⟩,⟨(R u12 Z1430 12),(R (R Z5393 u103 103) u120 120),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2307 45),Z6200,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3335,(R Z7094 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z906,Z4836,(R Z7691 u98 98),Z906⟩,⟨(R Z1604 u127 127),(R (R Z5531 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2505 49),Z6444,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3651,(R Z7233 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z4028,(R Z7369 u64 64),Z88⟩,⟨Z1167,Z5158,Z7776,Z1167⟩,⟨Z2031,(R Z5743 u120 120),Z2031,Z2031⟩,⟨Z2780,Z6610,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4366 u63 63) u127 127),Z7543,(R u16 Z361 16)⟩,⟨Z1350,(R (R Z5284 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2211,(R (R Z6054 u70 70) u88 88),Z2211,Z2211⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6978 u70 70) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u12 (R Z589 u4 4) 12),Z4702,(R Z7636 u88 88),(R u12 (R Z589 u4 4) 12)⟩,⟨(R u29 Z1483 29),Z5429,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R Z6256 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3488,(R Z7129 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z941,(R (R Z4888 u63 63) u127 127),Z7709,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5568 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R Z6476 u88 88),Z2522,Z2522⟩,⟨Z3691,(R (R Z7256 u64 64) u98 98),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4160 u103 103),Z7386,(R u65 Z130 65)⟩,⟨Z1204,(R (R Z5186 u63 63) u127 127),Z7797,Z1204⟩,⟨Z2054,(R (R Z5779 u100 100) u120 120),Z2054,Z2054⟩,⟨(R (R Z2839 u103 103) u127 127),Z6662,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4454 u120 120),(R Z7569 u88 88),(R u65 Z452 65)⟩,⟨Z1385,Z5320,Z1385,Z1385⟩,⟨Z2238,(R Z6094 u70 70),Z2238,Z2238⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7003 u70 70),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z724,(R Z4758 u100 100),(R Z7653 u88 88),Z724⟩,⟨(R u93 Z1499 93),(R Z5464 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),Z6366,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3542,Z7152,Z3542,Z3542⟩⟩,⟨⟨Z990,(R Z5069 u120 120),Z7725,Z990⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5615 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2574 u98 98),Z6516,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3760,Z7279,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z267,Z4212,(R (R Z7502 u88 88) u98 98),Z267⟩,⟨Z1223,Z5217,(R Z7814 u64 64),Z1223⟩,⟨(R u109 Z2128 109),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R Z6708 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4555 u100 100),(R Z7588 u98 98),(R Z507 u76 76)⟩,⟨Z1411,(R (R Z5351 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u12 Z2257 12),Z6146,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3205,(R (R Z7026 u64 64) u70 70),Z3205,Z3205⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4802,(R Z7673 u88 88),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1533 93),(R Z5495 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,(R Z6404 u88 88),Z2435,Z2435⟩,⟨Z3595,Z7182,Z3595,Z3595⟩⟩,⟨⟨Z1030,Z5097,(R Z7742 u98 98),Z1030⟩,⟨Z1871,(R Z5653 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R Z6554 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3829,Z7321,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R Z7335 u88 88),(R u1 Z4 1)⟩,⟨(R u29 Z1044 29),Z5110,(R (R Z7747 u64 64) u98 98),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),(R (R Z5662 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2626,(R (R Z6566 u64 64) u98 98),Z2626,Z2626⟩⟩,⟨⟨Z273,Z4246,(R Z7507 u88 88),Z273⟩,⟨(R u29 Z1255 29),(R Z5227 u103 103),Z7821,(R u29 Z1255 29)⟩,⟨Z2151,(R Z5830 u103 103),Z2151,Z2151⟩,⟨(R u113 Z2939 113),(R Z6894 u70 70),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,(R (R (R Z4586 u63 63) u100 100) u127 127),(R (R Z7596 u64 64) u98 98),Z512⟩,⟨(R u60 Z1417 60),Z5366,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6164,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7033 u64 64) u70 70),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R (R Z4812 u63 63) u127 127),(R Z7678 u88 88),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u29 Z1554 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2472,Z6414,Z2472,Z2472⟩,⟨Z3617,Z7207,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3984,(R Z7355 u98 98),(R u65 Z34 65)⟩,⟨Z1139,(R Z5140 u103 103),(R Z7763 u98 98),Z1139⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z5724 u63 63) u127 127),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R u113 Z2726 113),(R Z6598 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z343,Z4328,(R (R Z7530 u64 64) u98 98),Z343⟩,⟨Z1333,Z5262,(R Z7841 u64 64),Z1333⟩,⟨(R Z2186 u98 98),(R (R (R Z5865 u63 63) u120 120) u127 127),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2993 u124 124),(R Z6953 u70 70),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4636 u103 103) u120 120),Z7618,(R Z563 u76 76)⟩,⟨Z1444,(R Z5408 u120 120),Z1444,Z1444⟩,⟨(R u109 Z2315 109),Z6218,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,(R (R Z7108 u88 88) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z922,(R Z4851 u103 103),(R (R Z7696 u64 64) u98 98),Z922⟩,⟨Z1645,Z5537,Z1645,Z1645⟩,⟨(R u113 Z2510 113),(R (R Z6454 u88 88) u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3671,Z7240,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4128,Z7374,(R u1 Z103 1)⟩,⟨Z1190,(R (R Z5168 u103 103) u120 120),Z7782,Z1190⟩,⟨Z2036,(R (R Z5752 u63 63) u127 127),Z2036,Z2036⟩,⟨Z2785,Z6622,Z2785,Z2785⟩⟩,⟨⟨Z369,(R Z4392 u103 103),(R Z7551 u64 64),Z369⟩,⟨Z1357,(R (R Z5297 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2220,(R Z6066 u70 70),Z2220,Z2220⟩,⟨(R u60 Z3055 60),(R Z6987 u70 70),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4718 u63 63) u120 120) u127 127),(R Z7641 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z5441,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z6274,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3498,(R (R Z7136 u64 64) u98 98),Z3498,Z3498⟩⟩,⟨⟨Z962,Z5057,Z7714,Z962⟩,⟨Z1736,(R (R Z5580 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R Z6488 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3716,(R Z7264 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R Z4176 u120 120),(R Z7394 u64 64),(R (R u68 Z190 68) u100 100)⟩,⟨Z1210,Z5194,Z7803,Z1210⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R Z5791 u103 103),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z2847,Z6674,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4512 u63 63) u127 127),(R Z7576 u88 88),(R u12 Z472 12)⟩,⟨Z1395,Z5328,Z1395,Z1395⟩,⟨Z2244,Z6120,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7010 u70 70),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z773 u80 80),Z4769,(R Z7660 u88 88),(R Z773 u80 80)⟩,⟨(R u29 Z1506 29),Z5474,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6372,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3563,Z7159,Z3563,Z3563⟩⟩,⟨⟨Z998,Z5075,(R Z7731 u64 64),Z998⟩,⟨Z1820,(R (R Z5624 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u49 Z2579 49),(R Z6532 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3793,(R Z7286 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7339 u88 88),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R Z5117 u100 100),(R Z7751 u98 98),(R u93 Z1082 93)⟩,⟨Z1937,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1937,Z1937⟩,⟨(R u60 Z2648 60),Z6572,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z310,Z4254,(R (R Z7511 u64 64) u88 88),Z310⟩,⟨(R u93 Z1292 93),Z5240,Z7825,(R u93 Z1292 93)⟩,⟨Z2158,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2158,Z2158⟩,⟨(R u60 Z2958 60),(R Z6912 u70 70),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z531,Z4595,Z7600,Z531⟩,⟨(R u60 Z1422 60),(R (R Z5374 u100 100) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6182,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7059,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4818 u103 103),(R Z7682 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5516,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2482,Z6426,Z2482,Z2482⟩,⟨Z3635,Z7216,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3994,(R Z7360 u98 98),(R u1 Z42 1)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5144 u120 120),Z7769,(R (R Z1145 u70 70) u88 88)⟩,⟨Z1983,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1983,Z1983⟩,⟨Z2749,Z6603,Z2749,Z2749⟩⟩,⟨⟨(R Z350 u103 103),(R Z4338 u103 103),Z7534,(R Z350 u103 103)⟩,⟨Z1341,(R (R Z5267 u63 63) u127 127),(R Z7845 u64 64),Z1341⟩,⟨Z2197,(R Z6030 u70 70),Z2197,Z2197⟩,⟨Z2997,(R (R Z6970 u64 64) u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u12 Z569 12),(R Z4660 u120 120),(R Z7626 u64 64),(R u12 Z569 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5417 u63 63) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),Z6238,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3385,(R Z7112 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z929,(R Z4861 u100 100),Z7700,Z929⟩,⟨(R (R Z1656 u80 80) u88 88),Z5552,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R Z6462 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3677,(R Z7247 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4136,Z7378,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1195 u88 88),(R Z5174 u120 120),(R Z7786 u64 64),(R Z1195 u88 88)⟩,⟨Z2042,(R (R (R Z5764 u100 100) u103 103) u120 120),Z2042,Z2042⟩,⟨Z2797,Z6640,Z2797,Z2797⟩⟩,⟨⟨Z406,(R (R Z4418 u63 63) u127 127),Z7557,Z406⟩,⟨Z1368,(R Z5308 u120 120),Z1368,Z1368⟩,⟨Z2225,(R Z6074 u70 70),Z2225,Z2225⟩,⟨(R u60 Z3062 60),(R (R Z6993 u70 70) u98 98),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4732 u63 63) u127 127),(R (R Z7645 u88 88) u98 98),(R u16 Z682 16)⟩,⟨(R u93 Z1492 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R Z6292 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3506,Z7140,Z3506,Z3506⟩⟩,⟨⟨Z979,Z5062,Z7718,Z979⟩,⟨Z1771,Z5587,Z1771,Z1771⟩,⟨(R u49 Z2532 49),Z6498,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3733,Z7269,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4187 u63 63) u127 127),Z7493,Z194⟩,⟨Z1215,Z5201,(R Z7807 u64 64),Z1215⟩,⟨Z2083,(R Z5798 u120 120),Z2083,Z2083⟩,⟨Z2856,Z6684,Z2856,Z2856⟩⟩,⟨⟨Z492,(R Z4524 u103 103),Z7580,Z492⟩,⟨Z1403,Z5335,Z1403,Z1403⟩,⟨(R u12 Z2249 12),Z6128,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3181 u64 64),(R Z7017 u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4776 u103 103),(R Z7664 u88 88),(R u16 Z779 16)⟩,⟨(R u29 Z1510 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z6382,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3572,(R Z7166 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z1007,Z5081,(R Z7735 u98 98),Z1007⟩,⟨Z1826,(R (R Z5637 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u49 Z2590 49),(R Z6540 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3800,(R Z7291 u64 64),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,Z7345,(R u65 Z24 65)⟩,⟨Z1106,Z5122,(R Z7755 u98 98),Z1106⟩,⟨Z1945,(R (R Z5701 u63 63) u127 127),Z1945,Z1945⟩,⟨(R (R Z2677 u100 100) u120 120),Z6580,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z323,(R Z4276 u100 100),Z7516,Z323⟩,⟨Z1307,(R (R Z5246 u63 63) u127 127),Z7830,Z1307⟩,⟨Z2165,(R (R Z5846 u63 63) u127 127),Z2165,Z2165⟩,⟨Z2965,(R Z6926 u70 70),Z2965,Z2965⟩⟩,⟨⟨Z555,(R Z4607 u120 120),Z7606,Z555⟩,⟨(R u12 Z1427 12),(R (R (R Z5381 u63 63) u100 100) u127 127),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2301 45),(R Z6194 u98 98),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3325,Z7082,Z3325,Z3325⟩⟩,⟨⟨Z883,(R Z4828 u100 100),(R Z7688 u98 98),Z883⟩,⟨(R u93 Z1590 93),(R Z5524 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2486 u80 80),Z6434,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3644,(R Z7230 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4016,Z7364,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1154,(R (R Z5153 u100 100) u120 120),Z7773,Z1154⟩,⟨Z1999,(R (R Z5737 u63 63) u127 127),Z1999,Z1999⟩,⟨Z2769,Z6607,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z355 16),(R Z4356 u120 120),Z7540,(R u16 Z355 16)⟩,⟨Z1347,Z5279,(R Z7850 u64 64),Z1347⟩,⟨Z2206,(R Z6048 u70 70),Z2206,Z2206⟩,⟨Z3045,(R (R Z6974 u70 70) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z4672 u63 63) u127 127),(R (R Z7633 u88 88) u98 98),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1471 29),Z5425,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z6250,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,Z7125,Z3463,Z3463⟩⟩,⟨⟨Z933,(R Z4881 u103 103),Z7706,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6470 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3686,(R Z7251 u98 98),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4155,Z7383,(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),(R Z5179 u120 120),(R Z7790 u64 64),(R Z1199 u88 88)⟩,⟨Z2049,(R Z5772 u100 100),Z2049,Z2049⟩,⟨(R (R Z2836 u103 103) u120 120),Z6656,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4438 u103 103),(R Z7565 u64 64),(R u65 Z441 65)⟩,⟨Z1380,(R Z5317 u100 100),Z1380,Z1380⟩,⟨Z2235,(R Z6086 u70 70),Z2235,Z2235⟩,⟨(R u60 Z3072 60),(R (R (R Z7000 u64 64) u70 70) u98 98),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4754,(R (R Z7649 u88 88) u98 98),(R (R Z719 u70 70) u80 80)⟩,⟨(R u93 Z1496 93),Z5459,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),(R Z6356 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3536,Z7146,Z3536,Z3536⟩⟩,⟨⟨Z986,Z5066,(R Z7722 u64 64),Z986⟩,⟨Z1791,Z5606,Z1791,Z1791⟩,⟨(R u113 Z2553 113),Z6508,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3756,Z7274,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4196,Z7498,(R u65 Z239 65)⟩,⟨Z1220,Z5208,(R Z7811 u64 64),Z1220⟩,⟨(R u109 Z2116 109),Z5809,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2865 u64 64),(R Z6700 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z504,Z4546,Z7585,Z504⟩,⟨Z1408,Z5345,Z1408,Z1408⟩,⟨(R u60 Z2254 60),Z6136,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3196,(R Z7022 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R (R Z4798 u63 63) u127 127),(R Z7668 u88 88),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u93 Z1530 93),(R Z5490 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z6396,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3591,Z7179,Z3591,Z3591⟩⟩,⟨⟨Z1024,Z5088,(R Z7739 u98 98),Z1024⟩,⟨Z1835,(R Z5648 u120 120),Z1835,Z1835⟩,⟨(R u113 Z2604 113),(R Z6548 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3826,Z7314,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,Z7351,(R u65 Z28 65)⟩,⟨Z1114,(R Z5134 u120 120),(R Z7759 u98 98),Z1114⟩,⟨Z1950,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1950,Z1950⟩,⟨(R u49 Z2682 49),Z6588,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,Z4316,(R Z7522 u98 98),Z331⟩,⟨Z1323,(R (R Z5257 u63 63) u127 127),Z7835,Z1323⟩,⟨Z2178,(R Z5858 u120 120),Z2178,Z2178⟩,⟨Z2989,(R (R Z6949 u70 70) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4618 u63 63) u127 127),Z7612,(R Z559 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2308 45),Z6202,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3337,(R Z7097 u98 98),Z3337,Z3337⟩⟩,⟨⟨Z907,(R (R Z4837 u63 63) u127 127),(R Z7692 u98 98),Z907⟩,⟨Z1606,(R Z5532 u100 100),Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z6448 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3652,(R Z7235 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4036 u120 120),Z7370,(R u1 Z99 1)⟩,⟨Z1170,(R Z5161 u120 120),Z7777,Z1170⟩,⟨Z2032,Z5745,Z2032,Z2032⟩,⟨(R Z2781 u120 120),Z6612,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4367 u63 63) u127 127),Z7544,(R u16 Z362 16)⟩,⟨Z1353,(R Z5286 u103 103),Z1353,Z1353⟩,⟨Z2212,(R (R Z6056 u70 70) u88 88),Z2212,Z2212⟩,⟨(R Z3049 u124 124),(R (R Z6979 u70 70) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z618,(R (R Z4706 u63 63) u127 127),(R Z7637 u88 88),Z618⟩,⟨(R u93 Z1484 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z6258,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3489,(R Z7130 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z957,(R (R Z4893 u63 63) u127 127),Z7710,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5571 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6478 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3708,Z7257,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4163,(R Z7387 u64 64),(R u68 Z173 68)⟩,⟨Z1205,(R Z5188 u120 120),Z7798,Z1205⟩,⟨Z2055,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2055,Z2055⟩,⟨Z2841,Z6664,Z2841,Z2841⟩⟩,⟨⟨Z455,Z4462,(R Z7570 u88 88),Z455⟩,⟨Z1388,Z5322,Z1388,Z1388⟩,⟨Z2239,(R (R Z6100 u64 64) u70 70),Z2239,Z2239⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7004 u70 70),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4760 u103 103),(R Z7654 u88 88),(R u16 Z729 16)⟩,⟨Z1500,(R Z5466 u100 100),Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6368,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3543,Z7153,Z3543,Z3543⟩⟩,⟨⟨Z991,Z5071,(R Z7726 u64 64),Z991⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5616 u63 63) u100 100) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2575,Z6518,Z2575,Z2575⟩,⟨Z3761,Z7280,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z268,Z4217,(R Z7503 u88 88),Z268⟩,⟨Z1224,(R Z5218 u120 120),(R Z7816 u64 64),Z1224⟩,⟨Z2133,(R (R Z5816 u63 63) u127 127),Z2133,Z2133⟩,⟨(R u113 Z2927 113),(R Z6712 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4556 u100 100),(R Z7589 u98 98),(R Z508 u76 76)⟩,⟨Z1412,Z5352,Z1412,Z1412⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6148,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3207,(R Z7027 u70 70),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z4803 u100 100),(R Z7674 u88 88),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1534 93),Z5497,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2456 u64 64),Z6406,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3596,Z7183,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1031 68),(R Z5098 u120 120),(R Z7743 u98 98),(R u68 Z1031 68)⟩,⟨(R u45 Z1873 45),(R Z5655 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),(R Z6556 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3830,Z7326,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R Z7336 u88 88),(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),(R Z5111 u120 120),(R Z7748 u98 98),(R u93 Z1070 93)⟩,⟨Z1924,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1924,Z1924⟩,⟨Z2628,(R (R Z6567 u64 64) u98 98),Z2628,Z2628⟩⟩,⟨⟨Z300,Z4247,(R Z7508 u88 88),Z300⟩,⟨(R u93 Z1281 93),(R Z5231 u120 120),(R Z7822 u64 64),(R u93 Z1281 93)⟩,⟨Z2154,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2154,Z2154⟩,⟨Z2942,(R Z6897 u70 70),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4587 u63 63) u100 100) u127 127),Z7597,(R u12 Z518 12)⟩,⟨Z1418,Z5368,Z1418,Z1418⟩,⟨Z2269,(R Z6168 u64 64),Z2269,Z2269⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7035 u64 64) u70 70),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4815,(R Z7679 u88 88),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u29 Z1555 29),(R Z5504 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2473,Z6416,Z2473,Z2473⟩,⟨Z3620,Z7209,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3986,(R Z7356 u98 98),Z35⟩,⟨(R (R Z1142 u70 70) u88 88),Z5141,(R (R Z7765 u64 64) u98 98),(R (R Z1142 u70 70) u88 88)⟩,⟨(R (R Z1973 u70 70) u98 98),(R Z5725 u103 103),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨Z2731,(R Z6600 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z347,(R Z4332 u100 100),Z7531,Z347⟩,⟨Z1335,Z5263,(R Z7842 u64 64),Z1335⟩,⟨(R Z2187 u98 98),(R (R Z5868 u63 63) u127 127),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2994 u124 124),(R Z6956 u70 70),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z564,(R Z4644 u103 103),Z7619,Z564⟩,⟨Z1450,(R (R Z5411 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u109 Z2316 109),Z6222,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3378,(R Z7109 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z923,(R Z4855 u120 120),Z7697,Z923⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5538 u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z6456 u88 88) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3672,Z7242,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,Z7375,(R u1 Z104 1)⟩,⟨Z1191,(R (R (R Z5171 u63 63) u103 103) u127 127),Z7783,Z1191⟩,⟨Z2037,(R (R Z5753 u100 100) u103 103),Z2037,Z2037⟩,⟨(R Z2786 u120 120),Z6624,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 Z373 16),Z4396,Z7552,(R u16 Z373 16)⟩,⟨Z1358,(R (R Z5302 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2222,(R Z6068 u70 70),Z2222,Z2222⟩,⟨(R u60 Z3056 60),(R Z6990 u70 70),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4719 u63 63) u120 120) u127 127),(R (R Z7642 u64 64) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6278,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3500,Z7137,Z3500,Z3500⟩⟩,⟨⟨Z967,Z5058,Z7715,Z967⟩,⟨Z1737,(R Z5582 u120 120),Z1737,Z1737⟩,⟨(R u49 Z2529 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3718,Z7266,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z4182,(R Z7397 u64 64),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1211,Z5196,Z7804,Z1211⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5792 u103 103) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2850,Z6676,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z475 12),(R Z4516 u100 100),(R (R Z7577 u64 64) u88 88),(R u12 Z475 12)⟩,⟨Z1396,(R Z5330 u100 100),Z1396,Z1396⟩,⟨(R u60 Z2245 60),(R Z6122 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3158,(R Z7011 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R Z774 u80 80),Z4770,(R Z7661 u88 88),(R Z774 u80 80)⟩,⟨(R u29 Z1507 29),Z5475,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z6374,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3564,(R Z7162 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z1000,Z5077,(R Z7732 u64 64),Z1000⟩,⟨Z1821,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R Z6534 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3794,Z7287,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7341 u88 88),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),Z5118,(R Z7752 u98 98),(R u93 Z1083 93)⟩,⟨Z1940,Z5688,Z1940,Z1940⟩,⟨Z2651,Z6574,Z2651,Z2651⟩⟩,⟨⟨Z316,Z4256,(R Z7512 u98 98),Z316⟩,⟨(R u93 Z1293 93),Z5242,(R Z7826 u64 64),(R u93 Z1293 93)⟩,⟨Z2159,(R Z5839 u120 120),Z2159,Z2159⟩,⟨(R u60 Z2959 60),(R Z6914 u70 70),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z550,Z4596,Z7602,Z550⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5376 u100 100),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6184,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7061,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4822 u120 120),(R Z7683 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2483 u80 80),Z6428,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3639,Z7221,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3996,(R (R Z7361 u64 64) u98 98),(R u1 Z43 1)⟩,⟨(R Z1146 u70 70),(R (R Z5147 u63 63) u127 127),Z7770,(R Z1146 u70 70)⟩,⟨Z1984,Z5733,Z1984,Z1984⟩,⟨Z2750,Z6604,Z2750,Z2750⟩⟩,⟨⟨(R Z351 u103 103),(R Z4340 u103 103),Z7536,(R Z351 u103 103)⟩,⟨Z1343,(R (R Z5273 u100 100) u120 120),Z7846,Z1343⟩,⟨Z2198,(R Z6034 u70 70),Z2198,Z2198⟩,⟨(R Z2998 u124 124),(R (R Z6971 u70 70) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4666,(R Z7629 u64 64),(R u16 (R u12 Z571 12) 16)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5420,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2320 109),Z6242,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,(R (R Z7117 u64 64) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z930,(R Z4862 u100 100),Z7701,Z930⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5555 u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R Z6464 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3680,(R Z7248 u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4138,Z7379,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1196 u88 88),Z5176,Z7787,(R Z1196 u88 88)⟩,⟨Z2043,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2043,Z2043⟩,⟨Z2810,Z6648,Z2810,Z2810⟩⟩,⟨⟨(R u1 Z408 1),Z4426,Z7559,(R u1 Z408 1)⟩,⟨Z1369,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1369,Z1369⟩,⟨Z2230,(R Z6078 u70 70),Z2230,Z2230⟩,⟨(R u60 Z3066 60),(R (R Z6994 u70 70) u98 98),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z684 16),Z4751,(R (R Z7646 u88 88) u98 98),(R u16 Z684 16)⟩,⟨(R u93 Z1493 93),Z5455,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6350,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3528,Z7143,Z3528,Z3528⟩⟩,⟨⟨Z980,(R Z5063 u100 100),Z7719,Z980⟩,⟨Z1782,Z5593,Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z6500,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3735,(R Z7271 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4188 u63 63) u127 127),Z7494,(R u1 Z195 1)⟩,⟨Z1216,Z5203,Z7808,Z1216⟩,⟨(R u45 Z2084 45),(R (R Z5801 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2859,(R Z6688 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z495,Z4532,Z7581,Z495⟩,⟨Z1405,(R (R Z5339 u63 63) u127 127),Z1405,Z1405⟩,⟨(R u60 Z2250 60),(R Z6130 u98 98),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3182 u64 64),(R Z7018 u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4780 u120 120),(R Z7665 u88 88),(R u16 Z780 16)⟩,⟨(R u93 Z1527 93),(R (R Z5484 u103 103) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),Z6384,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3574,(R Z7169 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z1018 68),Z5083,(R Z7736 u98 98),(R u68 Z1018 68)⟩,⟨Z1829,(R (R Z5642 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u49 Z2591 49),(R Z6542 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3813,(R Z7308 u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,Z7346,(R u65 Z25 65)⟩,⟨Z1107,Z5125,(R Z7756 u98 98),Z1107⟩,⟨Z1946,(R Z5703 u120 120),Z1946,Z1946⟩,⟨(R (R Z2678 u100 100) u124 124),Z6582,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z325,(R Z4284 u103 103),Z7517,Z325⟩,⟨Z1316,Z5247,(R Z7832 u64 64),Z1316⟩,⟨Z2166,(R Z5848 u120 120),Z2166,Z2166⟩,⟨Z2978,(R Z6930 u70 70),Z2978,Z2978⟩⟩,⟨⟨Z556,(R Z4608 u120 120),Z7607,Z556⟩,⟨(R u60 Z1428 60),Z5388,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2302 45),(R Z6196 u98 98),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,Z7087,Z3328,Z3328⟩⟩,⟨⟨Z894,Z4829,(R Z7689 u98 98),Z894⟩,⟨(R u93 Z1591 93),Z5526,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2487 u80 80),Z6436,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3645,(R Z7231 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4020 u103 103),Z7365,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1155,(R (R (R Z5156 u63 63) u100 100) u127 127),Z7774,Z1155⟩,⟨Z2001,(R Z5739 u120 120),Z2001,Z2001⟩,⟨Z2770,Z6608,Z2770,Z2770⟩⟩,⟨⟨Z356,Z4362,Z7541,Z356⟩,⟨Z1348,(R Z5281 u120 120),(R Z7851 u64 64),Z1348⟩,⟨Z2209,(R Z6050 u70 70),Z2209,Z2209⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6975 u70 70) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R Z4691 u63 63) u127 127),(R Z7634 u88 88),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u29 Z1473 29),Z5426,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6251,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,(R Z7127 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z934,(R (R (R Z4882 u63 63) u103 103) u127 127),Z7707,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6472 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3688,(R Z7252 u98 98),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,Z7384,(R u65 Z128 65)⟩,⟨Z1202,(R (R Z5182 u63 63) u127 127),(R Z7793 u64 64),Z1202⟩,⟨Z2052,(R (R Z5775 u100 100) u120 120),Z2052,Z2052⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6658,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4442,(R Z7567 u88 88),(R u65 Z446 65)⟩,⟨Z1383,Z5318,Z1383,Z1383⟩,⟨Z2236,(R Z6088 u70 70),Z2236,Z2236⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7001 u70 70),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4755,(R (R (R Z7651 u64 64) u88 88) u98 98),(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5460 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),(R Z6362 u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3538,Z7147,Z3538,Z3538⟩⟩,⟨⟨Z988,Z5067,Z7723,Z988⟩,⟨Z1811,(R (R Z5607 u63 63) u127 127),Z1811,Z1811⟩,⟨(R u113 Z2555 113),Z6510,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3758,Z7275,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4200,(R Z7500 u64 64),(R Z244 u70 70)⟩,⟨Z1221,Z5211,Z7812,Z1221⟩,⟨(R u109 Z2121 109),(R (R Z5810 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2866 u64 64),Z6704,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z505,(R (R Z4550 u63 63) u127 127),Z7586,Z505⟩,⟨Z1409,Z5347,Z1409,Z1409⟩,⟨(R u12 Z2255 12),Z6138,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3198,(R Z7023 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4799,(R Z7669 u88 88),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u93 Z1531 93),Z5492,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R Z6400 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3593,Z7180,Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1025 68),Z5089,(R (R Z7740 u64 64) u98 98),(R u68 Z1025 68)⟩,⟨Z1839,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1839,Z1839⟩,⟨(R u113 Z2605 113),(R Z6550 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3827,(R Z7319 u64 64),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3978,(R Z7352 u64 64),(R u65 Z30 65)⟩,⟨Z1117,(R (R Z5137 u63 63) u127 127),(R Z7760 u98 98),Z1117⟩,⟨Z1953,(R Z5717 u103 103),Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z6592,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z4318,(R Z7523 u98 98),Z332⟩,⟨Z1327,Z5259,(R Z7836 u64 64),Z1327⟩,⟨(R Z2183 u98 98),(R (R (R Z5859 u63 63) u120 120) u127 127),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2990,(R Z6950 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4619 u63 63) u127 127),Z7613,(R Z560 u76 76)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5398,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2312 45),Z6210,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3339,Z7099,Z3339,Z3339⟩⟩,⟨⟨Z908,(R Z4839 u100 100),(R Z7693 u98 98),Z908⟩,⟨(R u16 Z1623 16),Z5533,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2507 113),(R Z6450 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3653,(R (R Z7237 u64 64) u88 88),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4042,Z7371,(R u1 Z100 1)⟩,⟨Z1172,Z5163,Z7778,Z1172⟩,⟨Z2033,(R (R Z5746 u63 63) u127 127),Z2033,Z2033⟩,⟨(R Z2782 u120 120),Z6614,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z363,(R Z4384 u100 100),(R Z7545 u64 64),Z363⟩,⟨Z1354,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1354,Z1354⟩,⟨Z2217,(R Z6058 u70 70),Z2217,Z2217⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z6981 u64 64) u70 70) u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4707 u63 63) u127 127),(R Z7638 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),Z5434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z6260,Z2329,Z2329⟩,⟨Z3491,(R Z7131 u98 98),Z3491,Z3491⟩⟩,⟨⟨Z958,(R (R Z4897 u63 63) u127 127),(R Z7711 u64 64),Z958⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5576 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6479 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3710,Z7258,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4164,Z7390,(R u68 Z179 68)⟩,⟨Z1206,(R (R (R Z5189 u63 63) u120 120) u127 127),Z7799,Z1206⟩,⟨Z2056,(R (R Z5784 u100 100) u120 120),Z2056,Z2056⟩,⟨Z2843,Z6668,Z2843,Z2843⟩⟩,⟨⟨Z459,(R (R Z4466 u63 63) u127 127),(R Z7571 u88 88),Z459⟩,⟨Z1389,(R Z5323 u120 120),Z1389,Z1389⟩,⟨Z2240,Z6106,Z2240,Z2240⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7006 u70 70),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z750,Z4763,(R Z7655 u88 88),Z750⟩,⟨(R u29 Z1502 29),(R (R Z5469 u100 100) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z6369,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3545,Z7154,Z3545,Z3545⟩⟩,⟨⟨Z993,(R (R Z5072 u63 63) u127 127),Z7727,Z993⟩,⟨(R Z1815 u100 100),Z5618,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2576 49),Z6520,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3762,(R Z7282 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z269,Z4220,(R Z7504 u88 88),Z269⟩,⟨Z1226,Z5220,Z7818,Z1226⟩,⟨Z2136,(R (R Z5819 u103 103) u120 120),Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R (R Z6889 u70 70) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4559 u100 100) u103 103),(R Z7590 u98 98),(R Z509 u76 76)⟩,⟨Z1413,Z5357,Z1413,Z1413⟩,⟨(R u60 Z2259 60),Z6150,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3208,(R Z7028 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4804,(R Z7675 u88 88),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1535 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2466,Z6408,Z2466,Z2466⟩,⟨Z3613,(R Z7187 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1035 68),(R (R Z5101 u63 63) u127 127),(R Z7744 u98 98),(R u68 Z1035 68)⟩,⟨(R u109 Z1905 109),Z5657,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),(R Z6558 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3831,Z7328,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7337 u88 88),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R (R Z5114 u63 63) u127 127),(R Z7749 u98 98),(R u93 Z1076 93)⟩,⟨Z1931,Z5674,Z1931,Z1931⟩,⟨(R u60 Z2645 60),(R (R Z6568 u64 64) u98 98),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z308,(R (R Z4250 u63 63) u127 127),(R Z7509 u88 88),Z308⟩,⟨(R u93 Z1286 93),(R (R Z5234 u63 63) u127 127),Z7823,(R u93 Z1286 93)⟩,⟨Z2156,(R (R Z5833 u103 103) u120 120),Z2156,Z2156⟩,⟨Z2946,(R Z6898 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4588 u63 63) u100 100) u127 127),Z7598,(R u12 Z519 12)⟩,⟨(R u12 Z1419 12),(R Z5369 u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6170,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7055,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4816 u100 100),(R Z7680 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2475,Z6418,Z2475,Z2475⟩,⟨Z3632,Z7210,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3990,(R Z7357 u98 98),(R u1 Z40 1)⟩,⟨(R Z1143 u88 88),Z5142,(R (R Z7767 u64 64) u98 98),(R Z1143 u88 88)⟩,⟨(R (R Z1975 u70 70) u98 98),(R Z5727 u103 103),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2734,Z6601,Z2734,Z2734⟩⟩,⟨⟨(R Z348 u103 103),Z4334,Z7532,(R Z348 u103 103)⟩,⟨Z1336,(R Z5264 u120 120),Z7843,Z1336⟩,⟨(R Z2188 u98 98),(R (R (R Z5871 u63 63) u120 120) u127 127),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2995 u124 124),(R (R Z6958 u64 64) u70 70),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R (R Z4647 u63 63) u103 103) u127 127),Z7623,(R u16 (R u12 Z566 12) 16)⟩,⟨(R Z1460 u76 76),(R Z5413 u120 120),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2317 109),Z6228,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3382,(R Z7110 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z924,(R (R Z4858 u63 63) u127 127),Z7698,Z924⟩,⟨(R Z1654 u88 88),(R (R Z5541 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),(R Z6458 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3674,Z7243,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4131,(R Z7376 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1192,Z5172,Z7784,Z1192⟩,⟨Z2038,(R Z5754 u100 100),Z2038,Z2038⟩,⟨Z2787,Z6630,Z2787,Z2787⟩⟩,⟨⟨(R u68 Z386 68),Z4404,Z7553,(R u68 Z386 68)⟩,⟨Z1359,(R Z5303 u120 120),Z1359,Z1359⟩,⟨Z2223,(R Z6070 u70 70),Z2223,Z2223⟩,⟨(R u60 Z3060 60),(R (R Z6991 u64 64) u70 70),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4730 u63 63) u127 127),(R (R Z7643 u88 88) u98 98),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z5445,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6282,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3501,Z7138,Z3501,Z3501⟩⟩,⟨⟨Z968,Z5059,Z7716,Z968⟩,⟨Z1765,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R Z6494 u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3719,Z7267,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z4183,(R Z7489 u88 88),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1212,Z5197,Z7805,Z1212⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5794 u103 103),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2852,Z6680,Z2852,Z2852⟩⟩,⟨⟨Z478,Z4518,(R Z7578 u98 98),Z478⟩,⟨Z1400,Z5331,Z1400,Z1400⟩,⟨(R u12 Z2246 12),(R Z6124 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3179 u64 64),(R Z7012 u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z776,Z4772,(R Z7662 u88 88),Z776⟩,⟨(R u29 Z1508 29),Z5476,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6378,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3566,Z7163,Z3566,Z3566⟩⟩,⟨⟨Z1002,(R Z5078 u100 100),(R Z7733 u98 98),Z1002⟩,⟨Z1823,Z5632,Z1823,Z1823⟩,⟨(R u49 Z2588 49),(R Z6536 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3795,Z7288,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R (R Z7342 u64 64) u88 88),(R u65 Z22 65)⟩,⟨Z1095,Z5120,(R (R Z7753 u64 64) u98 98),Z1095⟩,⟨Z1942,(R Z5689 u120 120),Z1942,Z1942⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6576,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z320,Z4260,Z7513,Z320⟩,⟨(R u93 Z1299 93),(R Z5243 u120 120),Z7828,(R u93 Z1299 93)⟩,⟨Z2160,(R Z5843 u120 120),Z2160,Z2160⟩,⟨(R u60 Z2961 60),(R (R Z6916 u64 64) u70 70),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z551,Z4602,(R Z7604 u64 64),Z551⟩,⟨(R u12 Z1425 12),(R Z5377 u100 100),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2298 45),(R Z6186 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3317,Z7064,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4824,(R (R Z7684 u64 64) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z5521,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2484 u80 80),Z6430,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3641,Z7223,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3998,Z7362,(R u1 Z44 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5150 u100 100),Z7771,(R (R Z1147 u70 70) u88 88)⟩,⟨Z1996,(R Z5734 u120 120),Z1996,Z1996⟩,⟨Z2754,Z6605,Z2754,Z2754⟩⟩,⟨⟨(R Z352 u103 103),Z4350,(R Z7538 u64 64),(R Z352 u103 103)⟩,⟨Z1344,(R (R (R Z5276 u63 63) u100 100) u127 127),(R Z7847 u64 64),Z1344⟩,⟨Z2199,(R Z6038 u70 70),Z2199,Z2199⟩,⟨Z2999,(R (R (R Z6972 u70 70) u88 88) u98 98),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R Z4670 u63 63) u127 127),(R Z7631 u64 64),(R u16 (R u12 Z572 12) 16)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5422,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),(R Z6246 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3456,(R Z7118 u98 98),Z3456,Z3456⟩⟩,⟨⟨Z931,(R (R (R Z4867 u63 63) u100 100) u127 127),(R Z7704 u64 64),Z931⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5558 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z6466 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3682,(R Z7249 u98 98),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4148,Z7381,(R u65 Z125 65)⟩,⟨(R Z1197 u88 88),(R (R Z5177 u63 63) u127 127),Z7788,(R Z1197 u88 88)⟩,⟨Z2044,(R Z5769 u100 100),Z2044,Z2044⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6652 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4430 u100 100),(R Z7560 u64 64),(R u65 Z434 65)⟩,⟨Z1370,(R (R Z5312 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2231,(R Z6080 u70 70),Z2231,Z2231⟩,⟨(R u60 Z3067 60),(R (R Z6995 u70 70) u98 98),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z696,Z4752,(R (R Z7647 u88 88) u98 98),Z696⟩,⟨(R u93 Z1494 93),(R Z5456 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6352,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3531,(R Z7144 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z983,Z5064,Z7720,Z983⟩,⟨Z1788,Z5601,Z1788,Z1788⟩,⟨(R u113 Z2550 113),Z6502,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3737,Z7272,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4192,Z7495,(R u65 Z232 65)⟩,⟨Z1217,(R Z5204 u120 120),Z7809,Z1217⟩,⟨(R u109 Z2110 109),(R (R Z5806 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2861 u64 64),Z6692,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z502,Z4534,Z7582,Z502⟩,⟨Z1406,Z5341,Z1406,Z1406⟩,⟨(R u12 Z2251 12),(R Z6132 u98 98),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3183,(R Z7019 u70 70),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4783 u63 63) u127 127),(R (R Z7666 u64 64) u88 88),(R u16 Z781 16)⟩,⟨(R u93 Z1528 93),(R Z5486 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z6386,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3578,(R Z7172 u64 64),Z3578,Z3578⟩⟩,⟨⟨Z1019,(R Z5084 u120 120),(R Z7737 u98 98),Z1019⟩,⟨Z1830,Z5645,Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R Z6544 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3818,Z7309,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,Z7347,(R u65 Z26 65)⟩,⟨Z1108,(R (R Z5126 u63 63) u127 127),(R Z7757 u98 98),Z1108⟩,⟨Z1947,(R (R (R Z5704 u63 63) u120 120) u127 127),Z1947,Z1947⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6584,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z328,(R (R Z4310 u63 63) u127 127),Z7519,Z328⟩,⟨Z1321,Z5249,Z7833,Z1321⟩,⟨Z2174,(R (R (R Z5849 u63 63) u120 120) u127 127),Z2174,Z2174⟩,⟨Z2979,(R (R Z6931 u64 64) u70 70),Z2979,Z2979⟩⟩,⟨⟨Z557,Z4614,Z7608,Z557⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5389 u63 63) u127 127),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2306 45),Z6198,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,Z7088,Z3333,Z3333⟩⟩,⟨⟨Z905,Z4831,(R Z7690 u98 98),Z905⟩,⟨(R u93 Z1593 93),Z5527,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z6440,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3649,(R Z7232 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,Z7368,(R u65 Z69 65)⟩,⟨Z1158,(R Z5157 u103 103),(R Z7775 u64 64),Z1158⟩,⟨Z2030,(R (R Z5742 u63 63) u127 127),Z2030,Z2030⟩,⟨Z2778,Z6609,Z2778,Z2778⟩⟩,⟨⟨Z357,Z4364,Z7542,Z357⟩,⟨Z1349,Z5283,Z1349,Z1349⟩,⟨Z2210,(R Z6052 u70 70),Z2210,Z2210⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6976 u70 70) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R (R Z4692 u63 63) u127 127),(R Z7635 u88 88),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u29 Z1477 29),(R Z5427 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),(R Z6254 u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3465,(R Z7128 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z936,Z4887,Z7708,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5567,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6474 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3689,(R Z7254 u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4159 u103 103),Z7385,(R u65 Z129 65)⟩,⟨Z1203,(R Z5183 u120 120),(R Z7796 u64 64),Z1203⟩,⟨Z2053,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2053,Z2053⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6660,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4450,(R (R Z7568 u88 88) u98 98),(R u65 Z447 65)⟩,⟨Z1384,(R Z5319 u103 103),Z1384,Z1384⟩,⟨Z2237,(R Z6090 u70 70),Z2237,Z2237⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7002 u70 70),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4757,(R Z7652 u88 88),(R (R Z721 u70 70) u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),(R Z6364 u98 98),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3540,Z7148,Z3540,Z3540⟩⟩,⟨⟨Z989,Z5068,Z7724,Z989⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5610 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2557 113),Z6512,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3759,Z7278,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z262,Z4202,(R Z7501 u88 88),Z262⟩,⟨Z1222,Z5213,Z7813,Z1222⟩,⟨(R u109 Z2122 109),(R Z5812 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z6706 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4551 u63 63) u127 127),(R Z7587 u64 64),(R Z506 u76 76)⟩,⟨Z1410,Z5350,Z1410,Z1410⟩,⟨(R u60 Z2256 60),Z6140,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3199,(R Z7025 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z785 16),Z4800,(R (R Z7672 u64 64) u88 88),(R u16 Z785 16)⟩,⟨(R u93 Z1532 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R Z6402 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3594,Z7181,Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1029 68),Z5093,(R Z7741 u98 98),(R u68 Z1029 68)⟩,⟨(R Z1840 u4 4),(R (R Z5652 u63 63) u127 127),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2612 113),(R Z6552 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3828,(R Z7320 u88 88),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3979,(R Z7353 u98 98),(R u65 Z31 65)⟩,⟨Z1119,(R Z5138 u100 100),(R Z7761 u98 98),Z1119⟩,⟨Z1964,(R Z5721 u120 120),Z1964,Z1964⟩,⟨(R u113 Z2713 113),Z6594,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,Z4322,(R Z7525 u98 98),Z334⟩,⟨Z1329,(R Z5260 u103 103),(R Z7839 u64 64),Z1329⟩,⟨(R Z2184 u98 98),(R (R Z5862 u63 63) u127 127),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2991,(R Z6951 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4620 u63 63) u127 127),Z7614,(R Z561 u76 76)⟩,⟨Z1440,Z5401,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z6212,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,Z7100,Z3372,Z3372⟩⟩,⟨⟨Z920,(R (R Z4848 u63 63) u127 127),(R Z7694 u98 98),Z920⟩,⟨(R Z1628 u64 64),(R Z5534 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2508 113),(R Z6451 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3654,(R Z7238 u98 98),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4047 u63 63) u127 127),Z7372,(R u1 Z101 1)⟩,⟨Z1186,(R (R Z5164 u63 63) u127 127),Z7780,Z1186⟩,⟨Z2034,(R Z5748 u120 120),Z2034,Z2034⟩,⟨(R Z2783 u120 120),Z6616,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z367 16),Z4388,Z7546,(R u16 Z367 16)⟩,⟨Z1355,(R Z5294 u120 120),Z1355,Z1355⟩,⟨Z2218,(R (R Z6062 u70 70) u98 98),Z2218,Z2218⟩,⟨(R Z3051 u127 127),(R (R Z6982 u70 70) u98 98),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4708 u63 63) u127 127),(R Z7639 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5436,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z6270,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3495,(R Z7132 u98 98),Z3495,Z3495⟩⟩,⟨⟨Z959,(R (R (R Z4900 u63 63) u120 120) u127 127),Z7712,Z959⟩,⟨Z1723,(R Z5577 u120 120),Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R Z6480 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3712,Z7259,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z4168,(R Z7391 u64 64),(R (R u68 Z188 68) u76 76)⟩,⟨Z1208,(R (R Z5192 u63 63) u127 127),Z7800,Z1208⟩,⟨Z2071,(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),Z2071,Z2071⟩,⟨Z2844,(R Z6670 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4467 u63 63) u127 127),(R Z7572 u88 88),(R u12 Z462 12)⟩,⟨Z1390,Z5325,Z1390,Z1390⟩,⟨Z2241,Z6114,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7008 u64 64) u70 70),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4764 u120 120),(R Z7656 u88 88),(R Z771 u80 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),Z6370,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3546,Z7156,Z3546,Z3546⟩⟩,⟨⟨Z994,Z5073,(R Z7729 u64 64),Z994⟩,⟨(R Z1817 u103 103),(R Z5621 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z6521,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3763,Z7284,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z270,(R Z4224 u103 103),(R Z7505 u88 88),Z270⟩,⟨Z1227,(R (R Z5221 u63 63) u127 127),Z7819,Z1227⟩,⟨Z2145,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2145,Z2145⟩,⟨(R u113 Z2933 113),(R Z6890 u70 70),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z510,(R Z4570 u100 100),(R Z7591 u98 98),Z510⟩,⟨Z1414,Z5358,Z1414,Z1414⟩,⟨(R u12 Z2260 12),Z6154,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3209,(R Z7029 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z791 16),(R Z4805 u103 103),(R Z7676 u88 88),(R u16 Z791 16)⟩,⟨(R u93 Z1536 93),(R Z5499 u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2467,(R Z6410 u98 98),Z2467,Z2467⟩,⟨Z3614,(R Z7203 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R Z1037 u88 88),Z5104,(R Z7745 u98 98),(R Z1037 u88 88)⟩,⟨(R u109 Z1906 109),Z5658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),(R Z6560 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3854,(R Z7331 u64 64),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33111 ok33111)
