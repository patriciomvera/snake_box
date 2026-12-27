import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s25296 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900819991971561526) (lf 57349) (lf 57349)) (node (lf 86321998758028) (lf 900825484228100160) (lf 86321998758028) (lf 86321998758028)) (node (lf 1646665) (lf 118759604551736) (lf 1646665) (lf 1646665)) (lf 1080995317913796782)) (node (node (lf 40133315338247) (lf 8855220860888101011472) (lf 40133315338247) (lf 40133315338247)) (node (lf 15772000427) (lf 1107970730014720014) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610133) (lf 1044953867785797712) (lf 64327403610133) (lf 64327403610133)) (lf 3219847)) (node (node (lf 96217938911371) (lf 711654508668895260) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 1098969578946330662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778267) (lf 3547567)) (node (node (lf 84023517546404981246148614) (lf 7896017206044386557996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855787295240175770) (lf 9395896332) (lf 855787295240175770) (lf 855787295240175770)) (lf 15906676901) (lf 774708756306296856))) (node (node (node (lf 1597579) (lf 13422362691) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 1080987063388209236) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 17181491270) (lf 57729259970569) (lf 57729259970569)) (lf 140753663525096)) (node (node (lf 110511187370117) (lf 8855337954478412857360) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062952877763674252) (lf 747682760361295894) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 103367511432038939215151126) (lf 3293455)) (node (node (lf 44531361882121) (lf 95667980976156) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617327796375) (lf 140750642962500) (lf 100617327796375) (lf 100617327796375)) (lf 14967038111) (lf 3424597)) (node (node (lf 6715326495144419672198) (lf 11543412780) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548445) (lf 127552879132686) (lf 1548445) (lf 1548445)) (lf 15638257863) (lf 819744752848519196))) (node (node (node (lf 10000343173) (lf 16107724912) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 972862740790706184) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972888033719779464) (lf 17181802604) (lf 972888033719779464) (lf 972888033719779464)) (lf 135805995245751)) (node (node (lf 9887580933094851559428) (lf 7379472332187444281368) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154485265) (lf 13154345028) (lf 3154485265) (lf 3154485265)) (lf 9076798001593970114710) (lf 3440927)) (node (node (lf 14161207443) (lf 10469670940) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542169) (lf 1099009161364930670) (lf 35737953542169) (lf 35737953542169)) (lf 827459) (lf 3539297)) (node (node (lf 10330573011789929414664) (lf 963865983540953134) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047702584) (lf 135249863294996) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16175145161) (lf 13087522846))) (node (node (node (lf 2617368583) (lf 6641539514444890226704) (lf 2617368583) (lf 2617368583)) (node (lf 15637880999) (lf 1044920335097200652) (lf 15637880999) (lf 15637880999)) (node (lf 15973531790) (lf 7969885260326791331908) (lf 15973531790) (lf 15973531790)) (lf 1693418338862694456)) (node (node (lf 11611119757) (lf 864774696976515096) (lf 11611119757) (lf 11611119757)) (node (lf 12282388627) (lf 747687708499165220) (lf 12282388627) (lf 12282388627)) (lf 53332287234073) (lf 3391797)) (node (node (lf 99516071190661) (lf 8264961087021922041886) (lf 99516071190661) (lf 99516071190661)) (node (lf 499739) (lf 17180983304) (lf 499739) (lf 499739)) (lf 8929278100447367282850) (lf 3219847)) (node (node (lf 972878684850667656) (lf 8855337974269622157364) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11953940559313576148996) (lf 101166076067876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507057823917) (lf 900815593925050414)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214362166) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 1080969471202066496) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 134152767569976) (lf 40136939708425) (lf 40136939708425)) (lf 7584211049)) (node (node (lf 9740205143286557491204) (lf 810727103401459728) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633859947400709554314) (lf 738675560972320788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726248130400632852) (lf 140751984590928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3449251)) (node (node (lf 10671480967) (lf 6641602571436743295004) (lf 10671480967) (lf 10671480967)) (node (lf 31339772796967) (lf 101165472284728) (lf 31339772796967) (lf 31339772796967)) (lf 1728667) (lf 3293509)) (node (node (lf 87421443301511) (lf 8264961094718503436332) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074925) (lf 134149814779916) (lf 4094074925) (lf 4094074925)) (lf 1892455) (lf 900809545872900120))) (node (node (node (lf 1089541) (lf 688163) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 131955757547606) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 15972810832) (lf 57730333745161) (lf 57730333745161)) (lf 16577880275)) (node (node (lf 13490069641) (lf 9664364560) (lf 13490069641) (lf 13490069641)) (node (lf 3154436111) (lf 85222218137622) (lf 3154436111) (lf 3154436111)) (lf 122610110881943) (lf 3277079)) (node (node (lf 79724123619464) (lf 98966515908636) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 1071965573368102982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12986944728738600517712) (lf 3408215)) (node (node (lf 7896026205551489900678) (lf 131952938975276) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592287) (lf 17181032462) (lf 4362592287) (lf 4362592287)) (lf 16040911015) (lf 1008895937198424092))) (node (node (node (lf 11074117765) (lf 7379382255796850196496) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 140747891343368) (lf 12282355879) (lf 12282355879)) (node (lf 15906414733) (lf 17181884534) (lf 15906414733) (lf 15906414733)) (lf 135805928128694)) (node (node (lf 95118293049483) (lf 7379481339386699038744) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583686673) (lf 14496784472) (lf 7583686673) (lf 7583686673)) (lf 5973401685) (lf 3195173)) (node (node (lf 46731190509587) (lf 131951865233436) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288719541) (lf 76974940848136) (lf 106115288719541) (lf 106115288719541)) (lf 1925349) (lf 3342697)) (node (node (lf 101715094462613) (lf 8855401021365870575662) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151800) (lf 91269531746326) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040943787) (lf 864785697394393132))) (node (node (node (lf 4765048839) (lf 6420241635954756255760) (lf 4765048839) (lf 4765048839)) (node (lf 15637717129) (lf 140747891376140) (lf 15637717129) (lf 15637717129)) (node (lf 53331750363153) (lf 1044942872669454404) (lf 53331750363153) (lf 53331750363153)) (lf 17248919741)) (node (node (lf 81604190059559036492267526) (lf 8855337958876459368472) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 972867689868099620) (lf 1482805) (lf 1482805)) (lf 123709622509721) (lf 3424567)) (node (node (lf 810733705035423890) (lf 109961766567966) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1007679) (lf 8560172030501967134728) (lf 1007679) (lf 1007679)) (lf 7047258149) (lf 774708755769425936)) (node (node (lf 221203) (lf 117659824472116) (lf 221203) (lf 221203)) (node (lf 1026930679425286276) (lf 134151425392676) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1941733) (lf 1080959579020197934)))) (node (node (node (node (lf 1335429) (lf 1008911880586788928) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399822) (lf 123158187999296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333745223) (lf 13153992772) (lf 57730333745223) (lf 57730333745223)) (lf 7584194641)) (node (node (lf 9731907719) (lf 7379517363785671557136) (lf 9731907719) (lf 9731907719)) (node (lf 7315234853) (lf 891797948303196180) (lf 7315234853) (lf 7315234853)) (lf 1761367) (lf 3227913)) (node (node (lf 1187857) (lf 774704903452196892) (lf 1187857) (lf 1187857)) (node (lf 65424767508503) (lf 140749837656120) (lf 65424767508503) (lf 65424767508503)) (lf 6241820701) (lf 3227975)) (node (node (lf 118207768879239) (lf 8855301941074556616748) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559213) (lf 8707836057283482812428) (lf 12953559213) (lf 12953559213)) (lf 7047274535) (lf 10200834072))) (node (node (node (lf 4630585349) (lf 14362632278) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 698139315229851656) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 110514274869385) (lf 129756868477016) (lf 110514274869385) (lf 110514274869385)) (lf 2007157)) (node (node (lf 1006739467) (lf 6420169582758764707864) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 1098963531296833558) (lf 131403384938639) (lf 131403384938639)) (lf 118211661586583) (lf 3424537)) (node (node (lf 9731948680) (lf 8265006121918684200988) (lf 9731948680) (lf 9731948680)) (node (lf 9076653868811560468630) (lf 118757658394704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401457315920) (lf 3391835)) (node (node (lf 48929945346069) (lf 7379517380278345973806) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575607) (lf 101165002326036) (lf 12953575607) (lf 12953575607)) (lf 1908841) (lf 783715955963707422))) (node (node (node (lf 13221798021) (lf 6420169578360718196752) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 10403020812) (lf 15503646887) (lf 15503646887)) (node (lf 1933452) (lf 8707836070477622345764) (lf 1933452) (lf 1933452)) (lf 7986815065)) (node (node (lf 95117487743109) (lf 6715425574329711493144) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583834129) (lf 15838961772) (lf 7583834129) (lf 7583834129)) (lf 48934106505241) (lf 3162407)) (node (node (lf 29139004465157) (lf 94568603549726) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288719513) (lf 101164197019656) (lf 106115288719513) (lf 106115288719513)) (lf 1990887) (lf 3342703)) (node (node (lf 119309428007063) (lf 131953073193006) (lf 119309428007063) (lf 119309428007063)) (node (lf 565315) (lf 118757322850326) (lf 565315) (lf 565315)) (lf 1639371844329750572) (lf 1080958479508570156))) (node (node (node (lf 13355786375) (lf 8264916043329066860560) (lf 13355786375) (lf 13355786375)) (node (lf 127554490237064) (lf 747682759824424974) (lf 127554490237064) (lf 127554490237064)) (node (lf 1728595) (lf 8707836088069808390212) (lf 1728595) (lf 1728595)) (lf 16376496316)) (node (node (lf 96216999387275) (lf 1080947480969510936) (lf 96216999387275) (lf 96216999387275)) (node (lf 93089501971846011145191444) (lf 1107975678689460260) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 123159866687640) (lf 3440955)) (node (node (lf 1237015) (lf 123155906297886) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 1044909887320621064) (lf 1548459) (lf 1548459)) (lf 7852564517) (lf 819744752043212816)) (node (node (lf 1269899) (lf 105565330604086) (lf 1269899) (lf 1269899)) (node (lf 12027736542807803314182) (lf 108862791794726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 13503521126143666995246) (lf 864790095440904244)))) (node (node (node (node (lf 1335431) (lf 12886237248) (lf 1335431) (lf 1335431)) (node (lf 999903581552459918) (lf 123158724870216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874309) (lf 13288210502) (lf 57729796874309) (lf 57729796874309)) (lf 141303419363561)) (node (node (lf 13490004103) (lf 8855301925681393827856) (lf 13490004103) (lf 13490004103)) (node (lf 130303739076749) (lf 1071941933398343700) (lf 130303739076749) (lf 130303739076749)) (lf 65426915254295) (lf 3244301)) (node (node (lf 1140973577) (lf 7084333436405832597532) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407855638) (lf 1044942876092203076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6376054815) (lf 3178833)) (node (node (lf 118209782145171) (lf 109962706092076) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058205) (lf 101164599672846) (lf 12685058205) (lf 12685058205)) (lf 7986798631) (lf 734173611149213724))) (node (node (node (lf 2483200005) (lf 15033172035) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 828747552714588168) (lf 12148056197) (lf 12148056197)) (node (lf 128107668906181) (lf 17181638744) (lf 128107668906181) (lf 128107668906181)) (lf 134706416615604)) (node (node (lf 1155085) (lf 711652309645639704) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 11141341222) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 8191327264458147414166) (lf 3490077)) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 135250333057104) (lf 3825655861) (lf 3825655861)) (lf 17181712606) (lf 3408225)) (node (node (lf 31337759285257) (lf 8265006131814288850990) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292319) (lf 118757188632596) (lf 12819292319) (lf 12819292319)) (lf 16175145191) (lf 89620801552414))) (node (node (node (lf 1543577607) (lf 8855139796094808195088) (lf 1543577607) (lf 1543577607)) (node (lf 12416508069) (lf 882790748511567884) (lf 12416508069) (lf 12416508069)) (node (lf 16040648847) (lf 8560172056890246201400) (lf 16040648847) (lf 16040648847)) (lf 7852466233)) (node (node (lf 11611021453) (lf 98966247473176) (lf 11611021453) (lf 11611021453)) (node (lf 3691421747) (lf 16510050422) (lf 3691421747) (lf 3691421747)) (lf 53332287332377) (lf 3326247)) (node (node (lf 99516071190675) (lf 7379508364282998194206) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 118756383326216) (lf 12416622745) (lf 12416622745)) (lf 1925315) (lf 3424633)) (node (node (lf 828746454143238280) (lf 8265006135112823734324) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1614019) (lf 17181098006) (lf 1614019) (lf 1614019)) (lf 1941739) (lf 13087637548))) (node (node (node (lf 11208417415) (lf 7379481334988652527632) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 972862741193359374) (lf 1400875) (lf 1400875)) (node (lf 16309182611) (lf 9076843027138708570180) (lf 16309182611) (lf 16309182611)) (lf 141303419248833)) (node (node (lf 9731956871) (lf 123155503644696) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 91269867634726) (lf 101716973625493) (lf 101716973625493)) (lf 761939) (lf 3408193)) (node (node (lf 47832447000599) (lf 8855220876281263800364) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564827) (lf 90169349013516) (lf 1564827) (lf 1564827)) (lf 15638241477) (lf 1080971122617221136)) (node (node (lf 10478164998020038606868) (lf 8265105215404137693238) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13490512007) (lf 135251071254566) (lf 13490512007) (lf 13490512007)) (lf 132507192058031) (lf 12080930868))))) (node (node (node (node (node (lf 90119) (lf 1008906383028650038) (lf 90119) (lf 90119)) (node (lf 103364630364308) (lf 8265042170506912530496) (lf 103364630364308) (lf 103364630364308)) (node (lf 44535120453701) (lf 127555697705016) (lf 44535120453701) (lf 44535120453701)) (lf 1974385)) (node (node (lf 40133852274697) (lf 95667175669776) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452171) (lf 140747891392526) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 1062968266563715152) (lf 64327135043605) (lf 64327135043605)) (lf 3227907)) (node (node (lf 10671480971) (lf 8264852999531353325596) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 1107976778201088038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 104576584825608356753915930) (lf 3178821)) (node (node (lf 87421443301523) (lf 8264952087519248678956) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575925) (lf 118756651761676) (lf 4362575925) (lf 4362575925)) (lf 16443547845) (lf 783715955561054232))) (node (node (node (lf 1335443) (lf 13423370312) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 15033172052) (lf 1368227) (lf 1368227)) (node (lf 57730333810761) (lf 14496235600) (lf 57730333810761) (lf 57730333810761)) (lf 16577896691)) (node (node (lf 13490004101) (lf 109960827043856) (lf 13490004101) (lf 13490004101)) (node (lf 8707709974640019669132) (lf 828744803063103510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 119311441748167) (lf 3490067)) (node (node (lf 5435957261) (lf 7379508363183486566428) (lf 5435957261) (lf 5435957261)) (node (lf 135801968418967) (lf 108862053679174) (lf 135801968418967) (lf 135801968418967)) (lf 1826975) (lf 3473749)) (node (node (lf 7895918115861830975622) (lf 117659287601196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 130851414065166) (lf 1564735) (lf 1564735)) (lf 15638257831) (lf 864780749122306076))) (node (node (node (lf 11074084997) (lf 5756068777307456864272) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1044920334828765192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044945627757707400) (lf 135255903092846) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 135805189939383)) (node (node (lf 9887652990688889487364) (lf 8264916047727113371672) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583686701) (lf 13288824902) (lf 7583686701) (lf 7583686701)) (lf 1777753) (lf 3490079)) (node (node (lf 7748434236364146507923) (lf 8855401011470265925660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 1108016360619688046) (lf 4362543157) (lf 4362543157)) (lf 876647) (lf 3178857)) (node (node (lf 10330573028832560988180) (lf 1008901980485746734) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 141300197744825) (lf 17181081620) (lf 141300197744825) (lf 141300197744825)) (lf 1080992019110461640) (lf 783720904101576748))) (node (node (node (lf 4764852231) (lf 7379409277394614468624) (lf 4764852231) (lf 4764852231)) (node (lf 15637733513) (lf 1071941932861472780) (lf 15637733513) (lf 15637733513)) (node (lf 15973728398) (lf 8560181070686570725444) (lf 15973728398) (lf 15973728398)) (lf 1693417238545760312)) (node (node (lf 6346382602072256233604) (lf 8265006119719660945432) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308953267) (lf 828752501791981604) (lf 16308953267) (lf 16308953267)) (lf 6510288921) (lf 3424565)) (node (node (lf 99516339626117) (lf 100066161770526) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007677) (lf 7305793433487435923464) (lf 1007677) (lf 1007677)) (lf 7315726437) (lf 3416479)) (node (node (lf 972878684850651272) (lf 1008905279020630068) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 97926681115941660810297348) (lf 11006509092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1974509) (lf 95668451049518)))) (node (node (node (node (lf 1106053) (lf 13087719478) (lf 1106053) (lf 1106053)) (node (lf 10551816850382935736334) (lf 12885590080) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 48933703852103) (lf 135252279214136) (lf 48933703852103) (lf 48933703852103)) (lf 7584211025)) (node (node (lf 9740205143287027277830) (lf 8264952072126085890064) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 747682760227078164) (lf 1417261) (lf 1417261)) (node (lf 102762974708232082422267924) (lf 1099005860212703312) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3547567)) (node (node (lf 11745222791) (lf 6715389547731715719196) (lf 11745222791) (lf 11745222791)) (node (lf 34638441930791) (lf 972878684984377400) (lf 34638441930791) (lf 34638441930791)) (lf 14899888282) (lf 3342661)) (node (node (lf 100615985504407) (lf 100067101294636) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074909) (lf 135249326424076) (lf 4094074909) (lf 4094074909)) (lf 7449944167) (lf 83568521404440))) (node (node (node (lf 872488965) (lf 1335380) (lf 872488965) (lf 872488965)) (node (lf 10773132750418740527108) (lf 131956428636256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99135164195684672269221896) (lf 16509747280) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577880243)) (node (node (lf 13490135177) (lf 117657408552976) (lf 13490135177) (lf 13490135177)) (node (lf 7449468967) (lf 972862741730230294) (lf 7449468967) (lf 7449468967)) (lf 135804250415303) (lf 3293463)) (node (node (lf 79724123619464) (lf 819740899725983772) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925142) (lf 1098987171132375110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12986944728738600517712) (lf 3424599)) (node (node (lf 1253401) (lf 7084360467899201519662) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 82473304375316) (lf 4228309039) (lf 4228309039)) (lf 16577781959) (lf 10940022812))) (node (node (node (lf 13221601413) (lf 684626313834856464) (lf 13221601413) (lf 13221601413)) (node (lf 11745419399) (lf 698136016963354636) (lf 11745419399) (lf 11745419399)) (node (lf 1933508) (lf 7305793448880598712356) (lf 1933508) (lf 1933508)) (lf 1112522164304265398)) (node (node (lf 10537246859) (lf 783709903683698712) (lf 10537246859) (lf 10537246859)) (node (lf 4362444817) (lf 14496522328) (lf 4362444817) (lf 4362444817)) (lf 48934106603545) (lf 3227941)) (node (node (lf 29139004497941) (lf 6420241643651337650206) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 9076428662987640897544) (lf 12416639157) (lf 12416639157)) (lf 1990885) (lf 3244397)) (node (node (lf 119307280507029) (lf 117659421818926) (lf 119307280507029) (lf 119307280507029)) (node (lf 140750441922748) (lf 101165136543766) (lf 140750441922748) (lf 140750441922748)) (lf 130857723322538) (lf 900814494413422636))) (node (node (node (lf 9597689991) (lf 6641602564839673528336) (lf 9597689991) (lf 9597689991)) (node (lf 15637880969) (lf 698140415144149006) (lf 15637880969) (lf 15637880969)) (node (lf 62128917192721) (lf 1098986069003206724) (lf 62128917192721) (lf 62128917192721)) (lf 17181868268)) (node (node (lf 9961448974183116652550) (lf 109961363914776) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 1044925283906158628) (lf 31339638464533) (lf 31339638464533)) (lf 119311441666201) (lf 3522871)) (node (node (lf 810731505810817156) (lf 963857187447930910) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558540946620442) (lf 891787498379329544) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7315693637) (lf 774698305241579536)) (node (node (lf 1286299) (lf 123157382692916) (lf 1286299) (lf 1286299)) (node (lf 1630279) (lf 135250937036836) (lf 1630279) (lf 1630279)) (lf 15906676909) (lf 11678277678)))) (node (node (node (node (lf 1597573) (lf 1008913531800387648) (lf 1597573) (lf 1597573)) (node (lf 855771350710796430) (lf 131954281152576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 48933166964745) (lf 118760409858116) (lf 48933166964745) (lf 48933166964745)) (lf 7584161873)) (node (node (lf 110510650499207) (lf 100065222246416) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315234829) (lf 85222083919892) (lf 7315234829) (lf 7315234829)) (lf 48934106587207) (lf 3293449)) (node (node (lf 9346855575561) (lf 7895981168451274506268) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 891820488761327684) (lf 65424633258023) (lf 65424633258023)) (lf 1826911) (lf 3293511)) (node (node (lf 118209782161559) (lf 105564659515436) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559197) (lf 82472901722126) (lf 12953559197) (lf 12953559197)) (lf 7449927751) (lf 10939990040))) (node (node (node (lf 1409392645) (lf 14362001475) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 10402988040) (lf 12148121765) (lf 12148121765)) (node (lf 128107668906183) (lf 130856380121176) (lf 128107668906183) (lf 128107668906183)) (lf 7852433461)) (node (node (lf 9597722763) (lf 7379400274593406222360) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 140747891458070) (lf 131404458745999) (lf 131404458745999)) (lf 135804653068487) (lf 3375389)) (node (node (lf 9731932296) (lf 8855301932278463594524) (lf 9731932296) (lf 9731932296)) (node (lf 1515577) (lf 127553751547984) (lf 1515577) (lf 1515577)) (lf 1585320401323098192) (lf 3490139)) (node (node (lf 31337759301641) (lf 8264961095818015064110) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575599) (lf 107762072190996) (lf 12953575599) (lf 12953575599)) (lf 7584161895) (lf 810737553727979550))) (node (node (node (lf 7231862348606289805445) (lf 6641530507245635469328) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 738675560435449868) (lf 100617059360903) (lf 100617059360903)) (node (lf 15839297676) (lf 7969876236634862157862) (lf 15839297676) (lf 15839297676)) (lf 7986683961)) (node (node (lf 9731940485) (lf 7084360455804573614104) (lf 9731940485) (lf 9731940485)) (node (lf 1369155862459154448) (lf 15973179502) (lf 1369155862459154448) (lf 1369155862459154448)) (lf 5973401625) (lf 3211559)) (node (node (lf 46731190509573) (lf 7084333437505344225310) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416639129) (lf 107761266884616) (lf 12416639129) (lf 12416639129)) (lf 1892547) (lf 3482023)) (node (node (lf 119307280490633) (lf 7084369478396991160372) (lf 119307280490633) (lf 119307280490633)) (node (lf 581699) (lf 129752439291926) (lf 581699) (lf 581699)) (lf 1639371844329701420) (lf 11543085091))) (node (node (node (lf 10134610055) (lf 8855211853688846254096) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279761125512) (lf 882790748645785614) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5839167571) (lf 8781623064364780814404) (lf 5839167571) (lf 5839167571)) (lf 17248952545)) (node (node (lf 9731956875) (lf 10201235480) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 140748495478820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 119311374549144) (lf 3506491)) (node (node (lf 17044108140563) (lf 131951999451166) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548443) (lf 8560262102494514708488) (lf 1548443) (lf 1548443)) (lf 6778560549) (lf 864780748316999696)) (node (node (lf 1286173) (lf 109963377180726) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 11140726822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194347) (lf 1008905283517022260)))) (node (node (node (node (lf 1597575) (lf 12885450816) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 131954818023496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 118760544075846) (lf 44535120437257) (lf 44535120437257)) (lf 141303419347177)) (node (node (lf 84122371432581) (lf 105562780467216) (lf 84122371432581) (lf 84122371432581)) (node (lf 846771849111306380) (lf 10403102742) (lf 846771849111306380) (lf 846771849111306380)) (lf 65426780905495) (lf 3162383)) (node (node (lf 44531361898505) (lf 783712102706954268) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 1071964473856475204) (lf 101717107957927) (lf 101717107957927)) (lf 1843423) (lf 3244369)) (node (node (lf 100615985488007) (lf 963864884029325356) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548469) (lf 108861181181966) (lf 1548469) (lf 1548469)) (lf 6912794663) (lf 774708756574732316))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 882790748243132424) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502109321) (lf 134155988795496) (lf 119310502109321) (lf 119310502109321)) (lf 2023543)) (node (node (lf 24740957888523) (lf 8264852997332330070040) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 12349300792) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 9076798002144061571222) (lf 3522845)) (node (node (lf 12013707411) (lf 963856087936303132) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 1044953871208480856) (lf 35737953558553) (lf 35737953558553)) (lf 17181712600) (lf 3440993)) (node (node (lf 48929945329673) (lf 8855301942174068244526) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819226783) (lf 127553281785876) (lf 12819226783) (lf 12819226783)) (lf 15638257865) (lf 963859941058854942))) (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (node (lf 11208532105) (lf 891797947766325260) (lf 11208532105) (lf 11208532105)) (node (lf 16040845455) (lf 972878680488017976) (lf 16040845455) (lf 16040845455)) (lf 7047159865)) (node (node (lf 95118293049477) (lf 7084369463003828371480) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 16509788278) (lf 12282405043) (lf 12282405043)) (lf 5973385289) (lf 3178801)) (node (node (lf 99516339626131) (lf 8264952079822667284510) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 127552476479496) (lf 12953526425) (lf 12953526425)) (lf 1925283) (lf 3449251)) (node (node (lf 972861642219094152) (lf 8855301945472603127860) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630403) (lf 6789140491931134230550) (lf 1630403) (lf 1630403)) (lf 15906726061) (lf 810743601377476654))) (node (node (node (lf 13355901063) (lf 783705505637187600) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 1044920335231418382) (lf 3154485291) (lf 3154485291)) (node (lf 1089988771729391762) (lf 972886377069412422) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141303352131776)) (node (node (lf 96217938927759) (lf 131951596797976) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 972868789379727398) (lf 134702591025317) (lf 134702591025317)) (lf 1007709) (lf 3440961)) (node (node (lf 30238650327059) (lf 95669054717996) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466539) (lf 91268860657676) (lf 1466539) (lf 1466539)) (lf 15638241445) (lf 10939924496)) (node (node (lf 10478164998020038606860) (lf 117659958689846) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503909063) (lf 17181229094) (lf 15503909063) (lf 15503909063)) (lf 16175194287) (lf 12080144436))))) (node (node (node (node (node (lf 548871) (lf 1080963977066709046) (lf 548871) (lf 548871)) (node (lf 103364630364300) (lf 109964048269376) (lf 103364630364300) (lf 103364630364300)) (node (lf 48933166964805) (lf 129754720993336) (lf 48933166964805) (lf 48933166964805)) (lf 7584211053)) (node (node (lf 9739988966106397196292) (lf 7084360451406527102992) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 698140415546802196) (lf 15772016811) (lf 15772016811)) (node (lf 102762974726248130400632900) (lf 1071975465952673872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3260675)) (node (node (lf 11745222795) (lf 86871887822876) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 140748629696550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827027) (lf 3195205)) (node (node (lf 100615582834835) (lf 8855247897879028072492) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575917) (lf 127552744914956) (lf 4362575917) (lf 4362575917)) (lf 16443547813) (lf 810737553325326360))) (node (node (node (lf 1597587) (lf 117653516222531) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 16107044948) (lf 1400995) (lf 1400995)) (node (lf 48933703852041) (lf 15570108496) (lf 48933703852041) (lf 48933703852041)) (lf 16443662547)) (node (node (lf 10268844169) (lf 1008885487811330064) (lf 10268844169) (lf 10268844169)) (node (lf 1062952877763625100) (lf 882790749182656534) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 119311441748119) (lf 3162391)) (node (node (lf 5435957257) (lf 8264952078723155656732) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 972886381565771846) (lf 135801968320663) (lf 135801968320663)) (lf 1843297) (lf 3539285)) (node (node (lf 7896026205551489900690) (lf 8855446056262632734764) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362592311) (lf 134149948997646) (lf 4362592311) (lf 4362592311)) (lf 16577847527) (lf 89620667334684))) (node (node (node (lf 13221568645) (lf 6420151563962208682000) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 1071941932593037320) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044953874296258696) (lf 17181818990) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 135805928259798)) (node (node (lf 86321394720907) (lf 94568200896536) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461201) (lf 13288562758) (lf 4362461201) (lf 4362461201)) (lf 53332287348821) (lf 3522847)) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 140753461534830) (lf 3825639449) (lf 3825639449)) (lf 843843) (lf 3211625)) (node (node (lf 84628054252196339615170568) (lf 1080959575597416494) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115624304824) (lf 891794095449096212) (lf 106115624304824) (lf 106115624304824)) (lf 7449976939) (lf 878297596391964716))) (node (node (node (lf 2617434119) (lf 711647911599128592) (lf 2617434119) (lf 2617434119)) (node (lf 12416491657) (lf 1098963530625744908) (lf 12416491657) (lf 12416491657)) (node (lf 130856783495310) (lf 1153030369411907652) (lf 130856783495310) (lf 130856783495310)) (lf 1007731)) (node (node (lf 1171471) (lf 105563317338136) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 882795697320525860) (lf 16308920467) (lf 16308920467)) (lf 5973286937) (lf 3522869)) (node (node (lf 6641530511650192507012) (lf 8265006123018195828766) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516147) (lf 882780299124572168) (lf 516147) (lf 516147)) (lf 7852597349) (lf 3383707)) (node (node (lf 237595) (lf 12080283700) (lf 237595) (lf 237595)) (node (lf 15369576645) (lf 118758262374436) (lf 15369576645) (lf 15369576645)) (lf 16175177901) (lf 963865988708352046)))) (node (node (node (node (lf 1138821) (lf 105564055699520) (lf 1138821) (lf 1138821)) (node (lf 10551960965571011592206) (lf 117660629778496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874311) (lf 17181376568) (lf 57729796874311) (lf 57729796874311)) (lf 62129722695761)) (node (node (lf 9740205143287027277828) (lf 8855247882485865283600) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 4094009381) (lf 828747553519894548) (lf 4094009381) (lf 4094009381)) (lf 102762974726246480931749908) (lf 3178761)) (node (node (lf 11745353871) (lf 7084324429206577840156) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 1071957876786708536) (lf 31339772698647) (lf 31339772698647)) (lf 6510321749) (lf 3162439)) (node (node (lf 118208171548823) (lf 864785692092792876) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094009373) (lf 738667310071709708) (lf 4094009373) (lf 4094009373)) (lf 7986815079) (lf 1008895936929988632))) (node (node (node (lf 1409359877) (lf 688195) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599370608674) (lf 698134917183275016) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 119310502125765) (lf 2097232) (lf 119310502125765) (lf 119310502125765)) (lf 16309182643)) (node (node (lf 7379382255801213173892) (lf 123154966773776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468943) (lf 1044920335768289302) (lf 7449468943) (lf 7449468943)) (lf 119311441649815) (lf 3326231)) (node (node (lf 79724123619464) (lf 100066027552796) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 1107994370387132486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457348696) (lf 3539287)) (node (node (lf 13745439023113) (lf 8264952088618760306734) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309023) (lf 90169885884436) (lf 4228309023) (lf 4228309023)) (lf 16577781927) (lf 10469531676))) (node (node (node (lf 11074183301) (lf 8855121781696298680336) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 698139315498287116) (lf 15503581351) (lf 15503581351)) (node (lf 1605772) (lf 7969876235535350530084) (lf 1605772) (lf 1605772)) (lf 135805122822326)) (node (node (lf 11610988683) (lf 7895990173451506008088) (lf 11610988683) (lf 11610988683)) (node (lf 7583834157) (lf 15570526312) (lf 7583834157) (lf 7583834157)) (lf 6510288983) (lf 3309861)) (node (node (lf 46731190542357) (lf 8264916051025648255006) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107974297) (lf 78074452492296) (lf 101717107974297) (lf 101717107974297)) (lf 1876163) (lf 3162479)) (node (node (lf 101715094462601) (lf 8855446057362144362542) (lf 101715094462601) (lf 101715094462601)) (node (lf 140750441922744) (lf 108861718052886) (lf 140750441922744) (lf 140750441922744)) (lf 1941613) (lf 94568939421740))) (node (node (node (lf 10134560903) (lf 6715389541134645952528) (lf 10134560903) (lf 10134560903)) (node (lf 101166211170440) (lf 10403037198) (lf 101166211170440) (lf 101166211170440)) (node (lf 1513271052884049936) (lf 140750642348100) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 17181868220)) (node (node (lf 9961448981879765196806) (lf 963853888913047576) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 64325255864357) (lf 1071946881670430756) (lf 64325255864357) (lf 64325255864357)) (lf 123709622395033) (lf 3359035)) (node (node (lf 810733704834072708) (lf 10603888670) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564861) (lf 7969885227341442498568) (lf 1564861) (lf 1564861)) (lf 7315693605) (lf 783715955024183312)) (node (node (lf 1302683) (lf 131953475846196) (lf 1302683) (lf 1302683)) (node (lf 12027736550504451858498) (lf 17181212708) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1941677) (lf 11677491246)))) (node (node (node (node (lf 1138823) (lf 1080969474624847936) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 1080973869248577608) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729259986953) (lf 127556503011396) (lf 57729259986953) (lf 57729259986953)) (lf 132507192107241)) (node (node (lf 10268778631) (lf 7379562399781945344016) (lf 10268778631) (lf 10268778631)) (node (lf 95119232770189) (lf 972862741596012564) (lf 95119232770189) (lf 95119232770189)) (lf 65426915254343) (lf 3326217)) (node (node (lf 1140973581) (lf 8855211860285916020764) (lf 1140973581) (lf 1140973581)) (node (lf 65424633159703) (lf 107762542051396) (lf 65424633159703) (lf 65424633159703)) (lf 6510338135) (lf 3342663)) (node (node (lf 100615985488019) (lf 900814489111822380) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581245) (lf 90169483231246) (lf 1581245) (lf 1581245)) (lf 7449927719) (lf 10201096216))) (node (node (node (lf 2483134469) (lf 14362894422) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 738675560167014408) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125705) (lf 134154915053656) (lf 119310502125705) (lf 119310502125705)) (lf 16443662517)) (node (node (lf 11476787339) (lf 8264843990133075312664) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 11007123492) (lf 855780147877691534) (lf 855780147877691534)) (lf 135804116066455) (lf 3391773)) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 130852286480464) (lf 35737953558581) (lf 35737953558581)) (lf 141302345490649) (lf 3318163)) (node (node (lf 48929945346057) (lf 100067235512366) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575583) (lf 108861583835156) (lf 12953575583) (lf 12953575583)) (lf 7584161865) (lf 819744752982736926))) (node (node (node (lf 1105927) (lf 6715317483540607893520) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 747682759690207244) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845511) (lf 972868784883367974) (lf 16040845511) (lf 16040845511)) (lf 7852597337)) (node (node (lf 95118293082253) (lf 7379508360984463310872) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369155863667130384) (lf 16375832692) (lf 1369155863667130384) (lf 1369155863667130384)) (lf 53332287332425) (lf 3227943)) (node (node (lf 46732801187861) (lf 783713202218582046) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 108860778528776) (lf 12953526453) (lf 12953526453)) (lf 1892515) (lf 3252619)) (node (node (lf 119309428007061) (lf 7379517383576880857140) (lf 119309428007061) (lf 119309428007061)) (node (lf 614467) (lf 134150485868566) (lf 614467) (lf 614467)) (lf 16175177963) (lf 11544059948))) (node (node (node (lf 11208351879) (lf 94567664025616) (lf 11208351879) (lf 11208351879)) (node (lf 127555698213000) (lf 891797947900542990) (lf 127555698213000) (lf 127555698213000)) (node (lf 16309215443) (lf 1153040265016705092) (lf 16309215443) (lf 16309215443)) (lf 17248952513)) (node (node (lf 87420906365063) (lf 117657945423896) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593222676) (lf 882796796832153638) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 123159866572952) (lf 3350935)) (node (node (lf 30238650343447) (lf 7084333445201925619756) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564851) (lf 78074720927756) (lf 1564851) (lf 1564851)) (lf 15906709733) (lf 1080943082922598416)) (node (node (lf 10478020865789331144716) (lf 1008906378532257846) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14430052551) (lf 118758396592166) (lf 14430052551) (lf 14430052551)) (lf 132507192090799) (lf 1080962877555081268)))) (node (node (node (node (lf 1204363) (lf 13087801408) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 1080981565829988436) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 127556637229126) (lf 57730333745221) (lf 57730333745221)) (lf 132507124990184)) (node (node (lf 9731907717) (lf 900799095949033488) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763674276) (lf 10067337238) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 103367511432038939215151174) (lf 3211535)) (node (node (lf 5435957263) (lf 8264925057125391384604) (lf 5435957263) (lf 5435957263)) (node (lf 101717107859607) (lf 1098986071620747332) (lf 101717107859607) (lf 101717107859607)) (lf 15101321375) (lf 3375445)) (node (node (lf 118208171532423) (lf 1008900880974118956) (lf 118208171532423) (lf 118208171532423)) (node (lf 12684992669) (lf 9530114062) (lf 12684992669) (lf 12684992669)) (lf 16040927463) (lf 783715955829489692))) (node (node (node (lf 4630814725) (lf 16107462768) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 891797947497889800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 135255500439656) (lf 128106595131529) (lf 128106595131529)) (lf 7986667575)) (node (node (lf 24740957921293) (lf 86871619387416) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 12349038648) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9076770979996205891734) (lf 3359007)) (node (node (lf 14161191059) (lf 1008892084881096732) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 1071975468972752984) (lf 4362543159) (lf 4362543159)) (lf 843877) (lf 3490145)) (node (node (lf 48932092846101) (lf 105564793733166) (lf 48932092846101) (lf 48932092846101)) (node (lf 864796144030826654) (lf 129752305074196) (lf 864796144030826654) (lf 864796144030826654)) (lf 16175145189) (lf 10940039198))) (node (node (node (lf 4764803079) (lf 6346391609265000529936) (lf 4764803079) (lf 4764803079)) (node (lf 15637733541) (lf 85221547048972) (lf 15637733541) (lf 15637733541)) (node (lf 15973728454) (lf 1153056756886061112) (lf 15973728454) (lf 15973728454)) (lf 1693418338862825560)) (node (node (lf 10537246853) (lf 8264961083723387158552) (lf 10537246853) (lf 10537246853)) (node (lf 12148170899) (lf 2097307) (lf 12148170899) (lf 12148170899)) (lf 5973385241) (lf 3211569)) (node (node (lf 86321931657349) (lf 8855247890182446678046) (lf 86321931657349) (lf 86321931657349)) (node (lf 864792845495992472) (lf 129751499767816) (lf 864792845495992472) (lf 864792845495992472)) (lf 1990851) (lf 3539321)) (node (node (lf 972878684850667668) (lf 105565196386356) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1728707) (lf 6789149499130388987926) (lf 1728707) (lf 1728707)) (lf 16175177957) (lf 819750800632234030))) (node (node (node (lf 13356032135) (lf 7895990169053459496976) (lf 13356032135) (lf 13356032135)) (node (lf 11745468587) (lf 1071941932995690510) (lf 11745468587) (lf 11745468587)) (node (lf 64327403610181) (lf 140750776565830) (lf 64327403610181) (lf 64327403610181)) (lf 3162371)) (node (node (lf 10671497359) (lf 6420178592157042720796) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025301) (lf 1044926383417786406) (lf 134702591025301) (lf 134702591025301)) (lf 778323) (lf 3506497)) (node (node (lf 30238650327047) (lf 7379508371979579588652) (lf 30238650327047) (lf 30238650327047)) (node (lf 1466523) (lf 101164465455116) (lf 1466523) (lf 1466523)) (lf 16443613413) (lf 9664225296)) (node (node (lf 85837127663780156267462668) (lf 123157516910646) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430036103) (lf 108863999754296) (lf 14430036103) (lf 14430036103)) (lf 16040943791) (lf 13087703092))))) (node (node (node (node (node (lf 155659) (lf 12215148598) (lf 155659) (lf 155659)) (node (lf 846763051944411276) (lf 1008911876090396736) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259987013) (lf 130854232637496) (lf 57729259987013) (lf 57729259987013)) (lf 62129856913489)) (node (node (lf 9740205138888510980100) (lf 7379508356586416799760) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15771984011) (lf 10403086356) (lf 15771984011) (lf 15771984011)) (node (lf 102762089264516544363790356) (lf 1108004263508508752) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3350935)) (node (node (lf 96217938911367) (lf 6420241642551826022428) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 882806692436803640) (lf 1499191) (lf 1499191)) (lf 1826971) (lf 3227973)) (node (node (lf 118207768879251) (lf 98967589650476) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575901) (lf 129751768203276) (lf 4362575901) (lf 4362575901)) (lf 15369543845) (lf 819744752580083736))) (node (node (node (lf 7158066364012550996100) (lf 123156241842260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 123159664394326) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 15838576720) (lf 57729796874249) (lf 57729796874249)) (lf 16443662515)) (node (node (lf 110511187435657) (lf 1080943082922999824) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 891797948437413910) (lf 1433647) (lf 1433647)) (lf 122610110881991) (lf 3211543)) (node (node (lf 79724190736521) (lf 8855247889082935050268) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 1044943975603830854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332555800657) (lf 3359063)) (node (node (lf 7896026202252887867526) (lf 123156845821996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362592303) (lf 135249460641806) (lf 4362592303) (lf 4362592303)) (lf 16040911047) (lf 107212853379100))) (node (node (node (lf 10000375941) (lf 6641512492847125954576) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1098963530357309448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874296242312) (lf 135256305746036) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 135805928259766)) (node (node (lf 9731940491) (lf 7084333434206809341976) (lf 9731940491) (lf 9731940491)) (node (lf 7583834159) (lf 1269840) (lf 7583834159) (lf 7583834159)) (lf 48934106603593) (lf 3178789)) (node (node (lf 29139004465171) (lf 123155772080156) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543129) (lf 140753998405750) (lf 4362543129) (lf 4362543129)) (lf 1892581) (lf 3309929)) (node (node (lf 84122774184073) (lf 11677630510) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151800) (lf 972858889278717972) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040960235) (lf 810742501865848876))) (node (node (node (lf 4764917767) (lf 86871082516496) (lf 4764917767) (lf 4764917767)) (node (lf 15637880997) (lf 1107970729880502284) (lf 15637880997) (lf 15637880997)) (node (lf 62128917192777) (lf 972885277557784644) (lf 62128917192777) (lf 62128917192777)) (lf 17248985325)) (node (node (lf 25840603766799) (lf 900803493995544600) (lf 25840603766799) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 891802896575283236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 123709622509769) (lf 3359031)) (node (node (lf 702645114753925252) (lf 105563719991326) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 516123) (lf 7969876220142187741192) (lf 516123) (lf 516123)) (lf 7047258181) (lf 734170311808974864)) (node (node (lf 253979) (lf 8855401024664405458996) (lf 253979) (lf 253979)) (node (lf 13490495621) (lf 129753378816036) (lf 13490495621) (lf 13490495621)) (lf 16175177901) (lf 1008901984982138926)))) (node (node (node (node (lf 1204357) (lf 963875879145439267) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 8855446067257749012544) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120453641) (lf 108864805060676) (lf 44535120453641) (lf 44535120453641)) (lf 7584194665)) (node (node (lf 84122371432583) (lf 98965710602256) (lf 84122371432583) (lf 84122371432583)) (node (lf 3020201997) (lf 882790749048438804) (lf 3020201997) (lf 3020201997)) (lf 102762974726248130400518164) (lf 3211529)) (node (node (lf 6420178585566483398790) (lf 7379472334386467536924) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 1098979474550980664) (lf 65424767508519) (lf 65424767508519)) (lf 6510321693) (lf 3211591)) (node (node (lf 100615582834823) (lf 8265006130714777223212) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953559221) (lf 7969732107153134878732) (lf 12953559221) (lf 12953559221)) (lf 7047274567) (lf 1080953530968047640))) (node (node (node (lf 2483101701) (lf 1597524) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 698136016694919176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595147973) (lf 127557845188696) (lf 128106595147973) (lf 128106595147973)) (lf 1108019665060905138)) (node (node (lf 1138699) (lf 131951059927056) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 1071941933532561430) (lf 131403384971407) (lf 131403384971407)) (lf 135804116164807) (lf 3375385)) (node (node (lf 9731948684) (lf 864776895999770652) (lf 9731948684) (lf 9731948684)) (node (lf 9076653869361651826838) (lf 140750777180230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457348688) (lf 3359067)) (node (node (lf 31337759301653) (lf 98967723868206) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243487) (lf 91269397528596) (lf 4228243487) (lf 4228243487)) (lf 15503777959) (lf 13087506460))) (node (node (node (lf 13221666949) (lf 83572547584016) (lf 13221666949) (lf 13221666949)) (node (lf 12282290311) (lf 698140415009931276) (lf 12282290311) (lf 12282290311)) (node (lf 15839297676) (lf 7969885242734605287460) (lf 15839297676) (lf 15839297676)) (lf 7986913337)) (node (node (lf 86321394720901) (lf 95667712540696) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583670289) (lf 15570264168) (lf 7583670289) (lf 7583670289)) (lf 53332287348761) (lf 3326245)) (node (node (lf 46732801155093) (lf 8855211861385427648542) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526455) (lf 81372987424776) (lf 12953526455) (lf 12953526455)) (lf 1876131) (lf 3285391)) (node (node (lf 119307280507017) (lf 123156980039726) (lf 119307280507017) (lf 119307280507017)) (node (lf 140750441906360) (lf 10066984982) (lf 140750441906360) (lf 140750441906360)) (lf 13429734148749317144620) (lf 1008900885470511148))) (node (node (node (lf 11208302727) (lf 7084324422609508073488) (lf 11208302727) (lf 11208302727)) (node (lf 127555698213028) (lf 738675560569667598) (lf 127555698213028) (lf 127555698213028)) (node (lf 12396716473473078722576) (lf 8560262135479863541828) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 17181802684)) (node (node (lf 87420906365067) (lf 1008889885857841176) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987297813) (lf 1098968479434702884) (lf 64324987297813) (lf 64324987297813)) (lf 123159866687688) (lf 3391803)) (node (node (lf 810733705035423876) (lf 117658348077086) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1548467) (lf 972852292208951304) (lf 1548467) (lf 1548467)) (lf 7852564549) (lf 878297594512916496)) (node (node (lf 1269907) (lf 8265006136212335362102) (lf 1269907) (lf 1269907)) (node (lf 12027664485213765386246) (lf 101166210285606) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1957999) (lf 13087653934)))) (node (node (node (node (lf 1204359) (lf 12885426211) (lf 1204359) (lf 1204359)) (node (lf 999903581552459926) (lf 13422461000) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933703852101) (lf 135253084520516) (lf 48933703852101) (lf 48933703852101)) (lf 141303419363565)) (node (node (lf 110511187370119) (lf 8265006115321614434320) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739125901) (lf 1044920335634071572) (lf 130303739125901) (lf 130303739125901)) (lf 48934106488855) (lf 3195149)) (node (node (lf 44531361898509) (lf 94568469331996) (lf 44531361898509) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 972885282054144068) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510338079) (lf 3457353)) (node (node (lf 118208171532435) (lf 8855337969871575646252) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 91268994875406) (lf 12685058221) (lf 12685058221)) (lf 7986798663) (lf 13087473688))) (node (node (node (lf 4630618117) (lf 15033720928) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 747682759421771784) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147913) (lf 135254426697816) (lf 128106595147913) (lf 128106595147913)) (lf 16443547829)) (node (node (lf 765696608578928779) (lf 85772107743256) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1071961176664260774) (lf 11006861348) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 9076798002144061571270) (lf 3440925)) (node (node (lf 82814444134824463330082835) (lf 900805693018800156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772813337) (lf 134150821412944) (lf 31339772813337) (lf 31339772813337)) (lf 15101313240) (lf 3375457)) (node (node (lf 48932092846103) (lf 864786791604420654) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819292335) (lf 9932767252) (lf 12819292335) (lf 12819292335)) (lf 13282160193960349040712) (lf 900809546275553310))) (node (node (node (lf 1006706695) (lf 702640712344371216) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 828747552983023628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966907023) (lf 7969876246530466807864) (lf 14966907023) (lf 14966907023)) (lf 7852597305)) (node (node (lf 10537279629) (lf 8264952076524132401176) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 16509747227) (lf 1466419) (lf 1466419)) (lf 6510288981) (lf 3309863)) (node (node (lf 86321931657363) (lf 95668115193886) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 9127460872) (lf 106115288703129) (lf 106115288703129)) (lf 1990891) (lf 3342711)) (node (node (lf 119309428007049) (lf 100067638165556) (lf 119309428007049) (lf 119309428007049)) (node (lf 680003) (lf 135249997512726) (lf 680003) (lf 680003)) (lf 132507057873069) (lf 11543273516))) (node (node (node (lf 13355835527) (lf 7084333429808762830864) (lf 13355835527) (lf 13355835527)) (node (lf 127555698196616) (lf 85221681266702) (lf 127555698196616) (lf 127555698196616)) (node (lf 14430134419) (lf 9003056050843736145988) (lf 14430134419) (lf 14430134419)) (lf 17248821441)) (node (node (lf 96216999387271) (lf 8855446045267516456984) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740197) (lf 891803996086911014) (lf 101716973740197) (lf 101716973740197)) (lf 778333) (lf 3375425)) (node (node (lf 47830836387863) (lf 8264925065921484406828) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564843) (lf 81373255860236) (lf 1564843) (lf 1564843)) (lf 16443580645) (lf 1080953530431176720)) (node (node (lf 10478164980977407000588) (lf 12214501430) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503794375) (lf 134151559610406) (lf 15503794375) (lf 15503794375)) (lf 16175194343) (lf 12080021539)))) (node (node (node (node (lf 1335435) (lf 13423108168) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 14362001492) (lf 319523) (lf 319523)) (node (lf 48933166948361) (lf 135253218738246) (lf 48933166948361) (lf 48933166948361)) (lf 140753663541484)) (node (node (lf 10268778629) (lf 7896107262643771342864) (lf 10268778629) (lf 10268778629)) (node (lf 1062944631225090188) (lf 738675561106538518) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 103366625961301253300994070) (lf 3244303)) (node (node (lf 1140957193) (lf 8855220867485170778140) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 1107993270875504708) (lf 135802102669479) (lf 135802102669479)) (lf 1827031) (lf 3391829)) (node (node (lf 118209782210711) (lf 1080958476085788716) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548461) (lf 118756785979406) (lf 1548461) (lf 1548461)) (lf 16577798375) (lf 810737553593761820))) (node (node (node (lf 9463472261) (lf 16107044931) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 85221278613512) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 135255768875116) (lf 128107668906121) (lf 128107668906121)) (lf 13798700558169410289718)) (node (node (lf 24740957888517) (lf 6641602569237720039448) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362461229) (lf 13154607172) (lf 4362461229) (lf 4362461229)) (lf 9076798002144061472918) (lf 3408159)) (node (node (lf 12013723795) (lf 1080949679992766492) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 1071984265065775208) (lf 3825655833) (lf 3825655833)) (lf 876645) (lf 3514795)) (node (node (lf 48932092846089) (lf 109962840309806) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581121) (lf 134150351650836) (lf 1581121) (lf 1581121)) (lf 15638241481) (lf 10603749406))) (node (node (node (lf 1543626759) (lf 6420178585559972954128) (lf 1543626759) (lf 1543626759)) (node (lf 12416508041) (lf 972862741059141644) (lf 12416508041) (lf 12416508041)) (node (lf 14899789966) (lf 891820483728162884) (lf 14899789966) (lf 14899789966)) (lf 1693418338862825528)) (node (node (lf 11610988677) (lf 100065759117336) (lf 11610988677) (lf 11610988677)) (node (lf 16308936883) (lf 2097275) (lf 16308936883) (lf 16308936883)) (lf 6510288969) (lf 3244337)) (node (node (lf 99516339658901) (lf 98966650126366) (lf 99516339658901) (lf 99516339658901)) (node (lf 516157) (lf 135249057988616) (lf 516157) (lf 516157)) (lf 1990819) (lf 3187075)) (node (node (lf 7969822186296669536392) (lf 900818887158333492) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613893) (lf 9076626829067826954262) (lf 1613893) (lf 1613893)) (lf 16175177957) (lf 864786796906020910))) (node (node (node (lf 1122313) (lf 8264925050528321617936) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 1098963530759962638) (lf 11611234443) (lf 11611234443)) (node (lf 48933972254741) (lf 1153040265150922822) (lf 48933972254741) (lf 48933972254741)) (lf 3195139)) (node (node (lf 11745239183) (lf 6641539521041959993372) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 1071947981182058534) (lf 134702322458773) (lf 134702322458773)) (lf 1007711) (lf 3522881)) (node (node (lf 47832447049751) (lf 810742496564248620) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 108861046964236) (lf 1400987) (lf 1400987)) (lf 15906676933) (lf 13087408144)) (node (node (lf 103914386137229) (lf 131953610063926) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466154191170060422) (lf 12348686392) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911023) (lf 864791194952532022))))))
set_option maxRecDepth 524288 in
private def p25296 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34f23abcd3b0b6d1ab63ab86ac9bbb148c22e4ddb890a376639c871f8ec61c7a6c7c3d10ace363a6e5c3d31b9534062d6831f1a01375e254864487c70f441f14245843e09126eac39b0701374e08980869ba3163c1f84dcf805a06ec0444dcd820a009a6e5c49707e534be10f8d2e9b9316446ce4dc78ace162c30485b69b8b047c043430f8c46160c18747498d2a1d242db4dc38e921a526c3c60f0b6d12ce6a48084895f12cc257475180f6361a22bc4570a1512d61ed807b096a0ffa003c00701d51a6e3af869a8b8b166c034821f05561712368c21f0da117162e282430be21b6437a87509b3f15e46cf43e987b2012c1f446ed8eca1bb41b54dab8b4236aa6cec21f1b39370607081669b7f188c3224d39892e34e21f7c6950dea1c541e983ee9a730f4c69c4dbd87360c0269cc59b1a7236ee1868da09b3301a46d08d990db136561ec83e89a7336541f9471181d61a7c38846d184860b5469c86d09b730ec4193836f07891a963af86a49b37366c044408d843e02326dbc5c50b9d36d617e81689b6718ac3234217842e359a6c3c5a107b610cc6c34db18aa61554013459787a60c542cb8da11b2b36543894dab8af236aa257c4af0a15342e1ed859f0866342a6d7c59307e136b629e8d368eaf1bd43ab430f85fa18e2046c599061d022e0458001011936ae21785c29b3f0f646cf4da98b3634da6d3c6b50d7d369614283809a7f116409847059a7e1c126d1c03108f9367e0278d9e9b43087c2cd82449b3f10e41f44d4b843e06cc1868d4b0115367615482429b371a546ccc6f50e2a354a6cbc2fd02d5365639a86d69b27169466b84a98aae1802252c4a9094a142a697c2ab048511f61e8856f08fa0f8a25fc3db086234ba25ec4bd0a0a12fa6c8c6230b0615826c7c47f07c5363627a83f509e1362e2c18d3099570f64655474f862a1d3a5c6c02f00562e322cbc59709360fca349c7350d250cbe2d5807107fd0cb61968375065d346e10e8d1a8e9f087c3a74d898daa1a7e3aa869e9b0f12b41ff4d85801e002c0d04d83843e090c6a480888e9f164403282448d531d3c35441a98a3614e20d2c1a9002e06926c0cd81177230040d78bd09b0336045d881b7175536060de81b1179535fe00e80cb196135f633985389af7161c11e4d798b8e18026bbc0b301c535d608180269ae717bc22e425787720eec12b4d71876e0c9a6b7c55f004d35b609c81a29ad7151c2a486008e931bd43a44d69827205aa6b3c0b3021d193628f850a8c9319242a8864c998707b4661850a9acb088c2d6825699eb0ecc67a42178a46085a374c75b0dd1358e31e88de84330eec10c4d618c8e191419284b8840b07ac1024d5f876618026aec51d0a6d356e112827f004d34de02e8d369ab332641ad8164861f0c3c1224d5787660f126aac0190ac1354e2cd83f187a60fc26a8c2db0701353e02781669a9b088c2d485609a9709146a4cca70d19351e21e85c29a8b146c22f4d4380d634625a5c123024a2d2a6a0c0870d931b2469fc7610d1d1b7e3aa86de9a7b16dc1218d3b994e1d0a69cc75f0db534de1e983f11a6b021c386c70d0ebe1a32699c27d05691c863ad87209a630f6421d8d2f808a0fa2696c4390b8534ae39c852c8eb30e1c1e046898d121d621f0c3d107c10fb61e983ec9a531d7c38640038006030a117c21d045d349e03680ac9a4b16742e14d2387a2159c20c83e09a431a643654d1f8a3614da68ec6250a15346e1758569007208c268cc27d016a043a68bc13902cd32b61dc8cac9a2b079c1d68175041d344e39e873f0df934460f682169a1f12841e7c72b0d8105be336866f0c4615f42b0416982d2003c0b743cd879e0db41e646818d1e19fe00486810cfd1ac63ad86b09a1b15a41174d0b89560ffa684c2e30701341e16d83289a0b0f641108051004d1d363af874c94fb29f428547098e6a1c22681c7610d913406311864a8d9f0ba41ae46878d0e1b3a05bc1f1016d33de11a80268d171b14297868b0e811af667b86bc99ff088c12b4cfd827e068267dc139034133e608682ba99ef1d9439b4cf584fa0aea679c4591831086629181ed021a0862673c1eb19cd33c611185af04ad1a663aa869899df0e541e5474b8eaa1d2a372c68b0dc933b63b0870499d71cdc393c7650e4d33a635a87388e571a243954cdd83d63372673c3930409339638487350d99338e1c88cca99c31b8c3ad86b699bf1c143b0874499bb0e841024cdb84fa0ada66cc59f0b8517ae13e85eb046e0a72601cc030caa195c6004c03980619646174c3b981230d432d8c3a99af16943234cd587220f12669c35b078933461ab8c96999f03741024ccd844a089c1c04ccb84fa0a82664c39f0bda19c2663c6f90d6b1d8c35a4cc584660e5c14d4cc38282085a660c6f90dc31d8c3704cbf87ba142a65ec4c908e6122265dc473094132e616d8cb784fa0e5c1c04cb5828a070a659c39902be080a658c20504020e640b54caf85b20c62656c1ed0316085a655c58307d132a63638ca78ebe1b4237fc68b0dfd32961a98095031e0782651c139004d32860f68218993f1bdc64ec7650d791b0e39f86c2993702e41504c9986aa325e1c783c4992b0e5c14e4c9383d60384648c39d0409080e0f58202991f0794287838703f132360f385170752083a299c0ab03c514c629984f70a61) (q (ReplayFast.packedGroup 6 0x3bf605281329df7161411e42bd86a6093c13642b9857a0ddc15c4ef98bc6112a77bc24906593bd668e83dc9bd709246f582b69de715ec11e4ef181ae3372777c3a104053bb606b82009dd711dc0a14ee98766334a773c3fd08bd3b961ca866e9dc70ecc6684ee18cee19ba254c55109513b7e31483dc99f70c7403c8cfa9cf718ac73d4edd8cee06a21e4c39307913b6e33a83cc9db316142c086709daf035c6734ed589ae1222769c3a10cdd3b462fd80ff08c53b3e0a284869d9b19cc0d445e184a635c22ebc5e10bae1582765c23f1d91383e1d88e0e9d9303fc15a4ec7869e0f12762c23305ba0c02756c39f1d593b0e11983009d83168c2e14ebf81e602da75ec23304d93aee16d83048e4b15fc6ca46e58dca1c9275cc47b0406011c0648157004d3ade37486c08d771aec3924ead8ce63ab275ac2331d66199c14e4eb384660c0a74cc3911d313ac606a8cdc9d5f13a468f4ead8bca19ba755c5e71d5303641504ea78a3a32b2752c3951d313a5e1dd8e969d4713342984ea19a3a18e274fc14b03f13a761bd829c9d370ddc14e4e9987660f2a74bc0fb1a593a561ad83cc992f0ec41a48c9685eb338417a4e9384920ad2748c3b106a20f22747c05b0826166c044870d07e53a362b98e369d17071c6b64dd7886e375a744c05702320212743c1b91c6a1b240454ca380e6328a742c12501153a0e2cd82429bab18e416d8dd49d0338dc08f8d409cff14f41214e7d8d26022a73dc13b05cd39e611e80e102d139de03a8e129ceb00bc08f8d411cc939ce08f808a9ce316442b486130b6d37e602481328907120c6fc447f805a107c23f4e6f85d608aa736c57105de021436482309cd714846504e698c4e0b9a733c42d1b2939962b48e369cc7163c20a802f0ad21d22144c5c90511155e09e83dc8a93155c2a486389cc315a42c586091c5a38da6e9c02b00ae374a72fc4ad085a32c272ec02b0b16048430387498e92021a72dc58700a23652253c4a70946142a72cc57308fd395e0278caa9cab00c469b4e538ae238da728c42f1b2934be2ca8d2e9c9f0a3c0614e4b85da392a726c5770b85392e2b882309c9315cc1f04e478b2600ac0908d369c8b0b6c1954e4382723442720c0871a92090a71fc613081a16da71ec6f308d938ee0e78d269c731a943634e37806a0a3c1174e35807638ce1758230848b019418682449c630b6c1db832a9c5f061c0a14e2d9a061d142db4e2b8af212fa714c03d0ae611fc175870b0d0e08c223fc47f07c5389e6fe86c69bdf180c2e1489f8b3a37ba0b9c1730cf9218e44f884902ee218a712c391078a0ddc1504e238a3e118a710c5231a21387e1cc82029c3b00f42b48e1b8b6e1d1467683e09c0316447004e11863a38446784e198a4a19ea70bc59b00d20aac6264e158bce1872709c2b10b5233fa708c249021a069266fccdf1bf5372e0338dca9c1f0d441e24e0d8a5a1bbc39c471180c6368415687109c170b6c1804e09850a1582703c50508c53816283845e9c071ad46474e018ace184c2db8743194e36426ffc7431bfb34a466a4dfb806e348a6fcc56f07c537de65382448d071a0c0754df58bf611826f9c393040537c61dc82129b330c346cc4def8c32170a34fc53d07c11a0e34f86829bdb15fc2284d83808a01c46c14dd780e230ea6e4c0451b7715e46ca4daf95ce142a6cbc5230429337e66f8d889b2301846e44d8f8b22090a6c4c5670b6d361e2d383fe9b070ffc2a38d9481db018415482431b1203b2627c063189d31366268cd49ac3141422f4d3b818a009a69cc679079934b628e8ca0989f33542cd82a9189b1c5436c82429897312c62784031899312e20b840b189534360d181a70772148c6504cb18b5e0ffa61dc5a107fd300e2d68d608ecb016c6c1476383d632c23b0c5911a751d7e2b18d868eb716946eb475580d234e23a9cc0318751cfe0ea8d968e7b015c6e4473580b63672399c3d91b21165e03485968e6301a46dd472f843a343238dc5791a5907e60f281f88417079c105421183ce0842116c21d045908ae10e822a8463087411841fb83ca07ea0fec1e503f907d60f281f483ef07940fb420f83ce083a106c1e70419091e10f82468483087c12043f387a60fca121c21f04851c0620e8d8e8dd71c0437546c58e021b1235dc7010d751bc639f86f0826f1cfc09b46f58e7e1cf234ac6f50d291c4e39a87128d571cd435546a18e6a1a8238bc7530e2d1b8e3ad86e28ddf1d8c37746858ec61a12281c7650a051b9e3b286e68de71d5438d46978ec21a5a33ec75f0cf9140e39785028de31ccc28146ef8e62140a1b5c6f306d51a8e378836a8d0b1bbc1b541378d4604da004c68500111a0e34180088cfb19f40044da180c636ba6bdc0691b410cbe1ed832e84af088c12b4d53844235ea66ac0691aa532461d98cd488f707ac648414383de050a144c225051108060f58200840f07ac103423d844208f21ffc3db07fd0b9e11382e687bb0f7423d421583da085210dc1ed0435084e0f68212896b16ac25a4cf180fa33c26f5c37b06ee0ca22f8c183004d0a9629f85f0853f0a7c1b882a49bd3160c25f4de78bf618726f2c14503b9363e01d8d8e9bc710d41ed84ab065d32e61db8cb88d731ae41b5873f0de51b6637a86d89bc3035c2284ddf8a3e117a69ec5a50c8934ee10f82ab0c12) (ReplayFast.packedGroup 6 0xdcc0f88d05085e0a6c6d18e1300b6265a709c1f103de34142ba8e13132f2be457f8ae10c160a3c4cb861b1609384e01580870d221bcc3468ca71a5e170c301846d1669368e30a8daa87e705cc0f781f114c2290c5998afd07e62c64682827087e7368c59f805b023e00ac20d80870d1e1a346768ca707c214f439a83f29b47016c08f802b03de07c430582ab1a5e1b5436b86df0d260b4c043828f08362bac6828b189a4307bc0f5804d05f207540b2471194aa2bfc57b871114e12266015803114b122064408ca910de0b0c44c4ca9857e0b1c439488190d222041668876971b164c69b4b219a42030a517cca91a5d1dae017802b14a50fce22c8a7a843b013477d417396420fcc0f781f1168e34140b98a2d146a28fc14780351cca10343658a3d0d3211647b48a2e82e70dcc1bf81f103de0fcc5a38d0505362c8420081ed0852109c20a8f5f166229745c68be3164608741478e6508b2361c36386cd025a29dc25686930ed621740588057155205cc7444b2187e607bc0f88b211a0a2d1e5a384211e992d1e51f841914752c861f981f103da2c845168a45146a28fc304828f1cca048c36586df1e9e0b4c51782a7168b04cc0874b2183de07c42148421084e10547af8b15166229745c68b3517c62c8c1ec8609051e399436586cd0dbe1a4c16982ab15f2088c72f80271552013c7b58a92961f2cf46e38b1687e728cc1f984511ebe2c8452f8a5d0c262c3c5a28a53005e2d1c71e8690964307c40f78db51641300e7bc8aa4964328cc7af83f31642384c55a8c031b4539861588ae09c2716c428385091b5e39d4730805b00ae01645948af714ea2a9c7098f39863a09da731c1ef03e236d6682844c9b4739d47308057167a116453c4d01817619f2601ce651cea3984366805700b21a4c73981ab1ef22abc22c8a6a968f368c04381ab00b22d1a5a2cb0f07b607bc0f882210b0234140138a59005201345268b451b463dac0d58b479ef2293a5a2c68f0d2633b43a384831b8e36245328a630b1a16442e38a6714aa188c6a64b0f83de07c452d8b0f0b1e01746828a5900622cde7aa8d88964300ac7a04b0f94a6296c55dc05d1cc52ace043805d15852ac6283845c953f01a43b04711816204543884651895634021f9c45107e6194432a847c94d300ac0f781ed1ce6021c0d581bf036a016c5718a9f1eae2b82328c45103de07c432d86550ca216cc6828ab114d229945878aef1cea398402d805716822c0453f831f1c252ac65338af11cea398402e805716862cb422c8a8094d307c40f78d0507b2199c5348af31cea398402d8f828b672c743338b2087e7114432a83f308fb291c3338a4887e7114432886550cb6130c0188abb08fa1c0c6768ca71a521d146e385b31b12184c5588ab3166e01741f984d301112cde59b8b2a9563016c12182c9010d16ce228865b157611f467687451b8e1c1c37986510caa0f7c2d8858f0b662ac259bc5070a122cb457b862318052ac62288b451efe2ac45598459024a04b479c846e9563130c30b8447168e12d45584abb8062194432a85670d1e1a4c676874707c6371c2648abb0b1e16447bf83db166e3e146fd8a6495771a4c3a38dc7168a1a346948d8907e6180c3098abb1efd2d165a2866716812aee2d385c707b61a4c3a38dc70d1a329c3478ced166e016c12182a70c010fce02e83f29567297459a8dd308b229da558cab31ef629a223ec03107be1c0423e8abb1f16047c739808703562ac402d81eb160236d45454ab19f16047c043805d1ce606d40d581ef03e2088c12c8ab11522014c7c34ab183d607b45584f8b83d6293453282fd02d206ac0e4808900b2293a558ccfb02d20bf45584f8983de07ac02681669f0f0f6c0134da3811639cc0928a5c966f368c59b8f859f06199c5a34f838afa188c3338b45160a3e062e38d4c9eff2cbc3338b2a9efb07bc0f581669ef706d47394f7983de07b425681a29adf07bc0f8855d1add3dde2008d949eeb01747b9c1bf011136c60f781f11b613dc6283859d0b4211727b7c5751edb18542e14f6b80b206b40424f69816204540614f67884e11645934f6587c21c140434f639a061b727b0cf6100a2011451a4f619476010c5724f5f824a047c52e4f5d863a36127adcb1b08362cd2001c00301093d660f781ed035606e40d68ae3153e3d5e18e81a09eab370c0434f538a2e3c427a8c05b1a5d3d3e156811505a53d362138b1494fb29f415682a915fd29f6283850914e20aac53e4f4b95ea0aa45394f4987b6117a7a3cd49010d3d161d483c09e8733b42414f418b1e34da79fce2d0e5d1f160f781f10f8a1f0c0134f3d82ee083279dc24906a609d279cc4d7114d37d61fa810d1be93cde112822305693cd62878e9e9e6733740238eee9e63065c0ce80269df70bfc77d4f2f85060aea2eec3d9089517562ee85d50ac13cb631a86370ac13cae1dc8521033e3442794c5510a8e18e2793c1ed0a46042465f80271a3a153c31c4f258772062c1094f238a42063410a4f218a4206346884f1f8772066c1094f1d8a1e3c3278dcf1508953c662878f0d19d214b278bc50f1e1a33a42974f158b06395c6ca8f1381ba081a788c2111e1f1af42964f0d871a02f40fd4f0b8a2e259a784c24905713c1e127832c9e0b129c22f4f03874219b2780c4730996122277fc24904d9))) (q (ReplayFast.packedGroup 6 0x1a842288037158e398c1b9837f053617bc34f86dc8f3b1a842f7837306fe398c14d8ac7006e11443ce869f0e111e7636e870995720aac56946dd8a0e142422c8a5b1b5e2c9c1478e650c261b343848dfb16262cbc3e586170fa11a861bf8e63158e00dc2288379056a1b743508a7d0f3a22fc01a828f1182399436586cd0d321c244c28dfb1e9526167b480451b6235e430b8a82918329ec1548afc917f2b841548a6e8f3b141c30a844d1b56117a350cac70dba048c1bc837f056a17bc1b98e63053611440f58507117e1f0c3ce828f01762b9c5708a6f00c2113423180eb0d421b5c6d18ae11b222baa45fc03710df1f2c22647cd813a21a23e5c1ef03e20f6402280268dbb17bc01b81ef03e2296c1ed86dd004e011422646dd958e0de41bf82b514aa292c08e82a9025e1db22f7c47d06e60dfc731829b158e00dc22885ef089a048c0f781f1008a009c36e87cb156a0a3c05487688f971f2c3a6c28f15691b7620087248d3f114401b85751ee218546a3844c8bdf0fac2838a5514a611342f78a61087a194c22e45ef881a12d66ff8e7088fb0f6422643f18442010c01342a586fe0de40f881ed021e116415b417387d62ac201bc037147e0a94591805d07e23d7c52e81730bde141c22e847d1b522be412e84b517c511f615281730bde1144200865287e307bc0f8876b1a0a226201bc45102e60a942f781ef03e20fc45168a3d08fa28d46828a3b006e100c5248667148e15bc1f087031a52335412e8a3688fb08a41f8845102e60a942f7857503de07ac23e8a311562185422686dd009e059c0b6848186b209b223ec2a50a0e11741b9837f04520a6c516828f08a205cc15285ef0aea07bc0f886150b3a11341ec85c308720f9c52080270f9a120423e46538aea1a7a1f8c45102e60a942f7857507e21004207865316521a7e30a8d248ca7141c6b943f19ebe05cc15285ef07e2296c02e81ef03e2194c5298d0511322964043868f19da36b41f0465380ba11442ba802f010e1a3c346869119da34a43798e4914b21b6c53186150dba335452a43f1889a194c1f883d906e60dfc114829b1ebe07bc0f8869f004e04cc3b4469f86e60dfc114829b00563d7c15281eb009e0f9c48789950d3e2a440a6815501161b24115469f8056017425a43f182e60a942f784510a0e14241f88daf00ba00ac7af85751c8e021c576868d0c2a34a43a643f180563d7c2288173054a17bc0f781f11a0a0fc4589825d15ee016c043868f19da0f842b78f7e87e300ac7af805d1a6a01740f881ef1a0a00ac7af8173054a17bc043868f19da097466a83f10d3e2bd236dc60b08d9194e329868d1a520a3c2288173054a17bc2ba86db1c8e398c57686150e9b113436e8cd515c11b761ec859d03de07c4111802707ce170a36dc28f03de07c46da8ae68ca70a3c0b982a50bde194c02e805b15ee0974573465380563d7c04345ef94c2290c5998b271ebe07bc0f885ef1b6a2baa2f7c05d081e00ac25acdad1d010a960b98acd08a217bc15243f387e62c5c20d8b3087e7107c2128b14854b113422881f103de0f6c1528223004e0dfc1b9850706fa3414217804f0536118c1f98f5f0db61d3413083010ca612d40ef886f117e0a3c5f18ae914d22bb4348860b1c79194e1b9837d060232c4283850909761b74678819310de22fc1478ae915c6194c57848bf83d6243c4be88c1029621ce54a81bf151921be1b9837d0602294c5268a5703720bac46a474d885e09842d7832b19fe1b7607f88a28db71144152837306fe07c40f78d0505360fcc7af842f196212441ed8223004e013c01486db14ba29342128a5f1a161d445338a4f00b204d40d68f6b0d1a1a940c082610622295a36dc507085e118c65881f103de0f6c1118027009e3414014837306fa1b6c5f18a93051e1d3459881bb0dba09841808b0905d621ac45f80ff032633c23a6c7510dbb2aa47b5868f1a0639bc1308b088db710bc65881f103de0f6c1118027009e34141b9837d084a1b6c678826106020cac5748a9516160a3c0dc82eb117e064c0ef432b86f20df4685875106551b6e21781f103de0f6c1118027009e34142ba85af01fe1b74576828f1bde1b6a36ec42f03e207bc1ed8223004e013c68285750b5e182c36d828f15e6186c2e146db90e6186c1b9837906fa09841248301078e21b4435886f066a2c421f9c1f103de0f6c1118027009e34141ef8a2d147e29147b0860b051e28c41b9837d04c228e418082eb130a186c52442a583de07c41f98a2d147e28dc0918aaf148a0aac2ca860b089a341451a8035051e0b4c36e86db1a061d34152822e955f3bec22645ef9b4611321f9c44d07e617bc52a805b1ebe07bc0f88d051df61dac5318997810e352469743f38bde295452e8f5f07e607bc0f8841b084a296452f8d051df6367c3a8876b14c6293452781ad096517be7af83f30b4211440f781f10056265c200844d1a0a17bc57c8ae1084a2bec6cf875115162a8402c81ad1cda2c042f18e4c8bdf3d7c4cb83f3089a3bec015805b0bde2cd42128b3d168a342c3a8808516862abc3468599062a37da77dc3f31b4611425a2cb3d1b3e1d4454c81ad155d17be1bf81f10a0e0de40f685ef056e2d142314e8d95f2106c57a44b380b612cc6974997932e1132709ce8d19ca39224cbcf5f07e61684228837f03de) (q (ReplayFast.packedGroup 6 0x1c3c16a858d00aa1b3e03b86cf15f1163616a80f70e1e1634380caf900b61164367ca7702323d1c39e458d85aa159c1ef80f70e1e0c7c53e858d00ae1944343c119010d19463468693194e1d1c6c78a3e8b1b29c459a832580b61d8218fc07f054a2cd4088858b0c122be402d8a3085ab03dc38780e905aa1634568831f064a1d122c6c45907c7046453b42d58e1e03a407b8ad105aa1a3c192cced10b10b561ed8a3b008e01242b383e3010e0b5422c831f9b8e2cd216ac05714ed03de38780e90eea03dc005804b008e01244cb81250c260c9422c8a350ace0f8c6e38d8915da2a642c68e8716862c3418f8d65054e1944383870b0dbe1a5434382d5011608c41df81ab0d9d19466e384830e022d043288b0e87c7002c0f687450e8e33b4681869307c6021c04580590356292c5428f5d1ef221ca525ca4b1eb128d60f68ae5151e15a458d858b0b6e1d143a38d030d26346c0458f6b160e06ac7ae8aa4864b184c02581250092011c1ed8ad1064a2b945478a730ad2015c043868f0d26340c3a382310b6e0bbc2c6858b163a2c7c51a8b1a864b184c0928d2303da1c2c67686950e8a021c0458d8900ae01640d5858d14d62a041928d849497053c1184a358b8e188c2be8d4c932f049407480f7008e002c3ba870f132e021c045805b00b206ac5458aa11ef206ec57d499781d203dc0248047009600443ba870f0d261d1c4cb8a350d261d1c3478ced07b62b4457a8a3f1516184c2e385a709063624580858d0afa2c0c3118560946b1a4c3a38e70932f2b9457085670c2616442db40f78eea1c3c1ed80e915a207bc0f88a3b089204944cb8a35010e1a3c3468ced194e348c5728af504421cf4013807701ed28d60f781f100aa016c013822115c1265e0748775024a1c3c1ed8a3b132e2b44224868f0d2633b43a38d231ce22bd24cbc0871143016c55c47758e1e0f6c074807f15a200a4018802f005a28ec2248ae5151e160414c823d05f209d2387c0e915a22ac4387872f8062112455f470f95a207ac0f8870f0eea228408880e310b20a2c14c870b0e5e2f8a450c7751e822c8a42cca83061d1dd609287750d1e2aca3bacced0eea348c55f477588922b42387cad10016012c02480d30e1e33b45418b13061e2b943a7c1250c262aea387c74f0e1e3744561474f83e207b402e805b00ae2bdc53a82b1021d1cbe343872e861f112458a40f7889229ca074c03701d2292c03a80f714b20c3c52a8af715fe391c57c430f806e292c03a80f701d229643a7807300aa1f2c2c88775113200ac0168a5b149e299c5318a4d153e352c2b28a57061e29923bac03700aa1f2c043868d194e363c15585910f9634dc594474f806e01543e58a6115fa2cfc015899681ef00dc525807501d21f2c51a80f7164e298457e802b1b5103de0748a4b146a00dc02a800b0f9603dc36b8693010e022c015802d03563df452640f781d2292c5348a3501ee2b442e3803700e601d400c801b0f960dcc3a7858f1a6e00ac53385a514f605ba3a7c0e9149629a451a80f715a200dc039807515ee2a9c3a78b2d0b4a29ec59740f7806e01cc03a8055054e03dc3ba8b2715ee2a346c74775806e01543e583d30eea298457e802b0b3639023bac03700aa1f2c03f81eb14ba2a346c78a55154239d4309802b15c21dd442c88a1010e09d4222868d0d22348436f8a8b05a604d46804a8d806e01543e586d70d262a340434a5d94ba2be40158f471b1d28d651a8b33082a2c8a533ca61149e295453384150b2d29a65348a8d80562942534c7cb006e03a4525807515a2185c5978a8d14d236a457e4a8d8b1e10543e58d369507159c1f04a7f8b361cd253dc5c70c2e180252cca59082a29a62078b3294b32c9c2138b2294a729bc6d08aec94973814074c03700fe01f40748270947f2bf457f8dc715e903a603f803700fa09d403b807b00aa002c3e58a3f01d229ec2138a7681d3100403f8ad101d21c945a340e994c22ab457e88c1166600ac058842501d22cec3468d211ed62a5a51fc07700f601f402a8a4b14c22ab453d8afd118228fa525c05500fa01ec03b8a3d0a0e292c2314a3d94ee2aa452e8af914a600ac05882a91479292e00c8ad10b8e160400d85a70ac201dc03d807d00aa184c52c8a7114d6292c2c8802b010e1a343498ca70e8e1d3c2db8a810aca188c53f4a5980fa294c3468ca71b222ae2529cdd314a1292657c82a914ed001e0038180948f049c01b4a45801600fc01b479d83de07c43ce4a4380d63812520c7051b9d28fe0158dd3016228f6074868c84830aa40d9830d1d1235241204a3b83de07c4111807d004d28e66a0822e946f07ac0f880e30096112a33ec0311b510fc60d9808a82f707bc0f883f081d3087c34d8ca704860904074854502f619f251ac40f1ecd28c65a38b37162928b60908a50932b2cd46978af8930b327c1e044d189a205dc555486f8a0e118a3e6ce651ec60b4a3afcdc30ebd1d5620987548f9700dc5288115023e29b40358a328f8b00f4709474d8f8a1d34203841d16491f165898b1908222c5a3a6c74d164d1e762a6854f004d1d362028b3a8dbb39942b48e2c8d43103420c8b128bdf3d240134037806e17bc111886e8d3f0f6c22e45ef806e0dfc1b9837903e207b4731829b0d421e742f782b7021e044434f874d14a11a7e3e687c48bdf) (ReplayFast.packedGroup 6 0x2b1c0f680a508321edc400878902ea2a6a350c0ad03ae09ba1f1c05514660f8c5688a45148600dc22487090d4200dc568850708ba117c07f85fb0e0e1b6a384c1ed0a0e07c422f8a47021d1a863508b23080e2c521f1c3e315991c1e0f581f10532038a380cb1315ea313c53946db83d607c4071828b03de141c28481ed0db6009c3808567064a36bc5f1858f1c7e184c3a1877902e6359c6fe8e6108b91c0628381ed16262c54572858f0c2615a42db87790e860c7c6fe8d6715ea0ac422e46db83da088c7028d67054e15bc2b483250b1b2c4c1f98af48adf141c2848daf15c20fce03483f2864b00f419243e380aa0f8c21f8a3287c72b443298ab0863f2c5408e8a7282e72f8c08e8a6e82db015451940f7807a15cc11740e98a0e01ac232408183d607c42f380e280ab2b4407480550802194c55880e915a2141c040803700ee1b6c231408180aa2b4422483db010228ec1bf81ef06f207c407b807708b23a347ad8027056e0aac3f540f780aa100456880e90b4215d47b6886e80ab015407b8ac280ab05b40408ad107b628ec224805507c60a9408888a1157e0f6c51d81f103de009c110831f0062021c3468ca71a5e11640b943e387b6020451d83e300b6015c53843e386f20f6c0408a3b06fe0ad41f181f103de015401382211ade05b456884490b1a15bc5398af515ca0aa401787e1010e0fd43468ca71a7a36742cc8b1e8adf0884568844907b6020451d8031010e1a3c3468ced194e0c7c72483e1117e39fa02ac16d01d22b4422483db010228ec02a807b00ee0f8c36d8a7d0b1a099c3808031010e1a3c3468ced194e0f842b7853d0cce090c5824701954a2bd458d8b070b2a352a2b7c03107c214f42b7824316011b6e2d085750c2a0fe42e1458d87c605cc2c68b15132a00c47a3417395da05cc58d458d8c160c7c6978e3d0da90c7e5708af502e700bc2c6416d81ee020401b87cb02da015400d8b23147601ec03b8a3c82db113401b801b0f96020456880e900fe0dfc1bc817302da28ec03b82b5025a21e46d18a7c82db00dc02a87cb01ee03a45688a5b0ca600ac04386910de605b20b9c44d006e01543e580f701d22b442178a5b0056021c34886f302da167418f8b2e82db1b6c59440f7810203a40f781eb01ee00ac016817311321dac5268d9f04ce297c52b816d05fe1964532417395a21cbc07bc0f702e50f8e09283e281ef020407b8ad101d218542ce86cf15a2171c1f585070c0203fc22f46cf83d607c42f680e28b67006c6aa40f787d62b4407480370b66171c30a859d01ed16ce02e87cb010e1a346948ca701d216cc3678d370a7a164c5318e8104ba294a367c3eb0e2229f474145b380ba1f2c043868d194e00dc03a8ad31a5e2ae207bc50701ee1802192c3e119ca08ba18fc50714f603de085845e8103020455880e901ee168c0408ad10a0e0c7c158845e81ef03dc040800b006e0124025802915ea2b8457b805d081216cc57c40f780b602040148ad101d203dc558859d063e0a9c19283f3165a2c8c2cc81251c810fce2cd8c4c864b2b4404080e901ee2ac42ce80110aea004c2e38561001600dc023804b0052188c1928125158d0c9602d80871b521a3c5898a911e862caa07bc00b006e012c07b840908362c8a07bcb13081e2c52040c00b006e012c0748ad106fe0de42d08081047e03dc685875108663dbc15b8325158e106c55f432586fa0de411f83310e122b6454d8315136103de02d85a10092011c02580290022002c0098ad10aea0fcc07b832515122a4c2d9c1250b1b021c3478ced1c910c9602583f300b600a4192868f0d1a33b46538d2f07c20124568853d0ae6090c57682a7063d0c960438dcf024a2cc218fc5c7061f185430040f787e6016c5688a8f15ca2c5458b830f024a373c2598e6d0d1a2c6c58e8ca70b8e15843118b1f0b321cd422c8a7281032ae404080e9001600dc024804700962b4407b8325024a098418f432595a203a40058037008e01240408ab901ee012c014832504c21b3c0dd808b0d1e33b4681858d160e3964571458d801600dc025804900522b442c68ae509062bbc3338af28b1b2b442c68e4b0b651b3e58b8ae9161619462b98e868b1b15cc71a432b8656211c0a68852865705540a78842864b002c01b8047150d0c7e58a8a9317c62c247148b3081ef168400583730a0e0df4685875108663dbc130846306020cac67880ff114604945498be316722aa458482eb06222752040c0e9001600dc0248047009603dc0408e8d01d2002c01b8049008e012c014841b07e62a4c5f1875104c215cc5548b091ed61b2471a408188362be454980810106106c2008c3b09220fcc5f18d0b0ea215cc59c8aa9026a09845848e3506221b1c352818081ef002c01b804700962a3c57a830f01ee049458a430f83760c3c58b40f7801600dc0258047151e03a4200802907e630ec2488d0b0ea22c7c55280591ed604d434686a5030209841888b0681d301fc56880e901ee11245a38acc861f06ac0d68c0285ab0884024802681ef2b340748ad101ee0b54018830e85ab03dc38780e905aa0c7c38083db06490c7e074870f01ee0b541ed831f064b28ec0258b14863f1c3c07b82d50b1a07bc0f8831f1a0a2f8c59a8af90ad20c9218fcaf5063e016c5398119010e29f4328458d80aa01f436742d581ee)))) (q (q (ReplayFast.packedGroup 6 0x29a61fa8af080df08cc4ca8397078a26e403782770b4633fc03a8079042625940738a03969a04945ce406f872e0f144f78233132a26e44088813022201bc50188e314d2259453680e702ea2e4c55f81a094d3388454a8233072e2afc575852114d2328254ac233072e010401f8ad294d33cc46ad8a68940726540378ae904c633c41cb83c513de26e4088809f0156280c559896514da039c5cd8ba717422e6418884111726073c5cf4995872e0f144088813046609b41378ae113de0b6c1948327132a0c042cf8abf00da188c2bb8041004e15840f88a9495c30e5c1e289b9046609bc136811115c2238c19f8bef05920aa41558a0f1732301c30a85c100d62ae4579c03f01592b861cb83c5137208cc137826d1026044404f80951566259453680e7172e2e6416482ab061a283c5d18b930c2a2afc5704ab39022204c5594af18a3e1172577c00d021d2bb635d8f009567148c6888ab319412bae03681a68bdf00fc14d423b847617ba574c06f1ac92b9e2da8a188ba709f41dd85d295cb036c14d4ae3899632ea570cd5b05392b4e662837b06012b0e1db827d072e08cc1a58249053a336c30a826e957f0b7409c83008ba717ec67c45d18212328229fc5d30a7e1742329c5e50ca52ae6119829e9567060c0844ab18ce23cb4557c2850b95294e6598a52955b0fd42204aab8096038a553ccbf1e59294e5298a9b85a228aa529ca9b154e294c554c2cb134d294e65c80550b9a294a553caa1154b273c15f89a6953727f41d28947070e0cf41e086f90d6a2a6c550c5e514a52a7e2f1866e9537269c3ba8a2283a307446884a998a4617ec54c420b8d7e082a54cc10d08c529e61138a78952f06343b74a9585020e022f8c1890be104260848d7495270ebc1084a9182163732547c1ef05ba32da083c4eb03c10406083810082c7058c7894a5f81ce0ebc52f4a8d91ba30320adc15b02c6009a46ec347067a2372545c3a9068e26143884a618b822982544cc9f04212a1e7988d10950b171c14e49cd858a0b444e64a81808e370253ec37b06e20dfc53a4a7b86f60dc418141018202009a53cc2dd004d29de0ad8026946f28dc2284a75999a38241c04a7387520e944b04a71858a0b2c4bb4a6f809235da535c3a714d529b668c8d67198929ae1d289b294d302cc6624a6782fe082a17bc39705ed29964c28d1494c718a42b042f7853a0bdc1c04a61849202ac13a4a5f8a32084252ec39d01c20a8252dc3b90701296611986530601295e14085ca94ab05fc28c820e94a70b1416589cf134e08cc13e8c94949f17cc2fb8560949b08cc13b4a4b84fa0a722fac5f50bf21582524c0471cf1291e2138e5c8483016c1204a4580b63dca521c4131ee928fe2868ed4947b163c71f4a3b8832337a51ac4191c0128c60068d7e8e0314543804a01858a32a215ec0950579275628c8f3c936300b47b5499787163a7a4cac3971d6507a601c8e6e826f07a409b48c18a36118a45fc03d1c9122862d28a7a890701a4741403b8076120a44cc1c919f521f60368e8a90f3013c733487380f6397a437c3b51a59218e0f58cce8edf148c3b743258b020c9242cc3951dc1211e03e8cb0908701446a9480183d60e8433885e90bb2142c23a85608f970ed4790479d849a336a3c4c50f0716138c2968ce91e691de61248d708eeb1444786476f8776043410d476b9bda11323abc39d1d711d3628a850f0a591cf60cf8df08e5f343c10747118a3205dc107470f8bda1142385c67519dd1c26291870781fa3282380c4c519751b6e1db8e928d9f062c1dc83268ca70dec1b78233053917be1cb8e9d06050f8e1f184628b1b013c392456f8bda19ba283c68b0421134626b8a0087c7359c03b845c864b012414c823c863f15f47c042d580b6363a152c5791ca105ce0f781f105a905b6255864881031d5c121405580aa020451940e986b609b2040c08101d201ac52340e995a205b4074817300e238120b9ca4503de141c0f88037089214dc0b983db1476009c2318ac7157e0de41bf82b50832105c59d8a7915f6185415487e708ce1fa20b9cabf1592101456140e9810229140f7850703e2024405485ef14da0de41118f370fc20aa455c4081948a2b440f781f107c600dc22480810446009c1ed82630649020652281f103d60f8c01b80e305162b44224870701d210040f680811ace0a94153856f02f61632040c3e3006e2914568870701d2100422481f103d6038c145837f03de0de415a8173010222fc3b6876f004d0206074840115a229141f180370e0e11240f881eb01c60a2c0b9808103de1b3c0bd83db086e2c6458a80270c261dda0b9c31f02f605ca1f1c09901d305b41f180370f960de4037837f00d60ad426880e900e2141c284806d097207b446086530db6025443146db95420aa45354653949210342118b2489a301c4283850900da12e40f6887910fa217c04a84d1108903a61f1803715a2194c03880e88d9f07c40f580e3051605ec38043e395a22914367432595a207c40f580e305161c1c040816d0e9a1b6c5758b1902f715cc192416d95a20f8c1ed816d148a01c421a8a3b0f3a36c401b817b0e1202042e186a08e1305b41f18071086a0f6c5228a3b03e207bc013817b006e2b442248db107fe12b46f1837d06f20cc43848507024e118c3298acc8e1329142d886a1157e) (q (ReplayFast.packedGroup 6 0x36b628a849c9b4703f4791470987721c226d0c3a912e1367612a85ff0571363e3198b3c8e0f148c1da87069b1309247644d85831e094c196431b87020c6c15a4d7f81121b2411742e7869e0d541734021968200842b04aef80d62bbc0564af994c62be2572c23515c9339606d815d040d30361ae8c0c86470c8c6724a63803a005c08745b3997e298c28540218b6600840874d7984de09b405585c299cb04fc672423986b208e404f826c99cb18ac1734319875a0c62157c15d19c906160c282ae950f14845434d7580f233f26b9c3b51c4124f60a5893c953702e466e41039536040a6b2c38305e5339606e8200833f067c3b74b0982122c240134cdf829e3c02342c35b1db5176e13d83890d0909362f38a5c820728440818ed31e060e840378ce50bb60f1c6b2857d03d60ecc13e8ccd19be0e043138561049a2c9466d4d6594560b244e74ce599ca269a6aac33705e5354e7778f3302d534f6254863899df148c0f58ccd10c6330c2e8456f873e15ba2f5c2350bd5337e66f8ce1873e0e0265dc1410a15313e2c18638968b02e45a24b3d87162cf45a84b41803e00640874a538c7a1324330483782960e2c0f2883705e213ec62748378716052c5a089968bd7037c14d410394a601bc081894713d60e2c65d8a11073e33bc2f589fd05b217b46708cc1168d17ae65d806f13d6294c0818cef073e28444a3838b106e20ec13e86db1a7a039410c897107520f0437b8c9d0422144c2f54cbb820632ec5294d4b8c5a11dc1734ce18716292c1148d4b05e132ee4a38391102227f403789eb19c20b6413e8cbb1a9705545114cbb871617b466482a10c6202e465d4d47866a2d1a2f5c10b0bd5350617183289a7b09241db8cda9a4b11e43174cdf8aba009417345eb8bd617b46648b251996292c0b98d1c90230e4466f448d866e0bc2081ca530206251c03789eb0bda33243188d25139e25c4073881100de27ac4a386b30d6e3274390821109ee13f45118155091a34d61ef844a9a4f0ec47634103939e040c1628a109a4b2d445114d2187ea111268dc5e5053924f60a7893c9a330d0458a89969a1f0884111826e8207294c0378102967b055459e41038a460ed42f68cc91942330c0818f27046a037c14f4cd3876a334a685c3b51a0b0e441e54a5394a6269a680c5e30cd533ee1d289fc94a7294c1658a108ecb05dc0e1459b8826166c3b24cf98b821882677c3431421294e529867519cb0b3c5154ce1867227f266fc3b31d8d294e7528a52999f33840fa4cbb967a07d2529ca53134d0f1e1d8834f078d32de0aa8cb18c660bca654c5e3154131761b68ca08c47188c7948646989f1b8c3514c07980e1b6a626c2b706a6301e1bd8778980717ec7844b0196021ada5ddc34307810abe170877885130abc1444bb384a60ad2190c32105692d461c5851102aa07e25a3c3a5078129561d68a54968b09e41504b438d6a07e25a0c6b70dc60bc218cc17f0a320c6475b820e967f0ecc1e34b3d99c20bca59dc049008e0c02471c63d144d01be471806f15532aa450848e386aa238a59cc3b30e152cde1cd80131e5a0c140268302966b192462e4b338042004c0714b31880222fa597cd851a4d237659788dd13dd2cbe508833b11f1238e4718b2d871e355a595c5fb08c51d7614180cb016d1bae375875c96530a0c05b4b27844a088c15b4b1f95222c7a592c5fd0bfe1582105c68504152c8e0cd8195004d2c7e15c8f2f04a6009a58ec5e308a114fe29f8f02851302d414441638732058a58dc6b51e192c6623b850a8ba3148c65f85d0962f147c2324b0b8d822c0635881c294ef3cac2784a71873207ac6598863146229dc70f41a780f6069a329c4630be6194a52dc2db14b5263e538898f13712bfe0a28eee957f14642658abe931f0b14160898e95fb178c3384af980e60682550c4510896012c6bb4a8d9ace002c6bb4a818a22053426e848e94d7148c65648e391c6294e16089ce894318f423984c902fe12824cac5ad0c8d1a06340808891c701bc4d34813876a3342408c3af12e1194e23185f70ac21754145c583089501be145806f1e062be41cb86710bca19ea037c28b0a7e0e5c119806f1496199c14581eb19722be45088a53151901be03789cd160101be550828b00de14fe17e8eee80df1794037428b999217b41cb823314960a2c29f834b14d60ccc55c80b9128e0e1c1e086f90d6a07ec2888a228a7f0e5c2b7811115f22bfc33d86370c6a08cc1cb865315720c0414e80df150208941408025002e3cb457e85b91a9a3852145c23315f22bfc14582e911c6281c58584dd00de0bf45de8bad177215b427a822d08021b2c0bd874b176614fc21c8bb70c1a2eea037caf91022204c1cb823314960a741bb828100de26541288f2c962b331c1e04b138c7a2c46239872f8a321cba585c8e3161624c2587c67b0cdd2c162888b04961b3bbc17e8670961705345034b098312365a583c511070e2c160a681f896072d440928bfe96032be450845e1831e178257fcaf914a6284257cc39706aa2be41e24afd84de09b42dd80ac95f716cc67f4af986aa0e5c1ba83771d6a0f3257bc397053a0bec3384af5829a3c02575c5a90c012ba61fb846095c3179c30f4ad38bae172c2b04abf88e61cba559c2db064d2a5668880731941085e0f68217042529b668c8d670541) (ReplayFast.packedGroup 6 0x374e1ca8dd29c270a44117408180c20aa40404b8f85222e3a6bfc59d0b5209c2040c59101010c861bd8320991305345808b0498ff0cf45a34c7d8a3a0ed46884c7582ea345419b8b0a98cb0a446bf48f191e231f4632841718fd23c64788c7508063222478c3eb081623c2227c0d7089d381e03580ac9b8b00ac6e24e01805e021a636c05b010d23c6636840518f923a647888f709aa23a26f8c4e30a612a1e1da8a869bbf05d41d68dcc9ba719dc3364daf9b4e083a692c3950cee0f2a619c3911c1d2eee1ca8675153d2e7e2dc861c8b9717642e54b8387062eea5c0c515099a14b2156c2ad08c1128628c84a094c30d4c5304a43805e290a518c1eb1461299e1d68a66830b0d4c0c24b2987163cd2557c10516510b961728d248bfb17f45574b7386fe01542e6837305412d660178be2956b147c7824753872e3ad230bcd8d0ea50b761c382dc8027185c1a5801294b70a4455a4013802604cc5ac861b0b8216f452d4b59802604c430b839b0bc6187473b827105f62bf23a9c44309e908ee2bb823a8c2f1d4c30b85f30bee112c1ec81171c012c36256887694b7296c2254a57874e0e944da475394ae004c586861b0cce1d4a586c1330c3a39242bb844b01a60fa257dcb6708322dca52bc5e314ae149430e85c109e92ba61c681fa95631ad472c4a5794ae17cc2fb86190c2e0d646e98a92955703643874a9388960f647004a5b81a6365252bc0130266178c22580d30c3a15e41f4c5c11b290b7658a81fa850f056416e416d8a2e14544b74013850e0fa429280131b1a377c2784013996605b430b85f30bee0e6c225801307b20f9c2288e01003e2fd40714a4781ce36ba3acc51710cd18be1d4871085bf01e46b6416d82da0a1c1f485251b1a11820b6c35902d90a2e1d4875882db0a2c14383e91ba6293413a8a4708c2381c30e8a0307b616bc33385d505be18bc0b68f091c3d291e145827507d20e3c1e28e1308c123ae0738a9285170a1c1f4852511d610cc71184ee850f0a2c1438a470c322932523c28707d238541cb861b14ae23aa145c3e91556296c523828a95570fa42308a5b95620a2c55882870c2e17cc2fb8aab14b6111a558caab1c2a0a1a555c287072e186c52bcbf50c32168430d83db14ae3802523c44511d7186423048958a3e12e2143c287112a0a2e30b8012850f22542f985f70c2e0a1c14548959be20a1e1f4861908c216841438afb03c201ec2e082ac90ef01ec1ff4015802a002c07146d18a2e1acc35a8c9d0e72084408e852e850f0fa4368828714063972143c6d1050e18641f48c2314062d64617842711451b4614385f30bee186430b828b888a115414542878da20a1a3b3c4e309be23aa368c3e91c461382143cafb07d2180c23086d1050d0ab671183fe850f0ab457d83e9185e2d645cf8c011846109c08d8767050e22541a38848850f2e7c5ac8057184630bc23083db15d20fe422385e318660e6c7248c311e5a158c2e58a47050e2e0c7048aaa855b0fa42308afb0c06186c2d082ad0da30efc1c783c51c261b42156c46107b60e6c5cf8a03180230cc1568767156221141a3887694072e045014afb9c7a186430b8e4905f618dc31a827106962bea145c39b07ea28dc57e850b051618d45864e3d8bc6398430e844b08a2012c71e4e618b821872569c56105022b4a72fc38d03f139261cd867095f718746f385f70be62bea6f7c2c1132537b61628aa7859625ea145c39b154d004e1cd85f30bee2bf4225828b00263652586c02307b92a9e553867088b704f40b343e987d22c3430c8a4d08b52fd61108e48961b116c1f485f30bee185c2258a5b872e0f6457e82fb1c923cb222dc675161a0fa422d85f30bee11642fd86190c2e296c5318b411cbe0e6c6f68def17ea11d47304a5b87360a2452d8e7704e9398622183d907ca158272fca8d1b6a387a586c3e90c2e0e6c5868ca89cbb137c27188489c8f10846334a5b83da296a704c15b04050fa672383971c12179457e844b08a218dc1f44e59870e07ea724c2250539391e7048bf49c83173402a42dd88ee0b72486ce41121a0b144834e4185960b0448c4e3f83262aca5fac39b19522bf42f18f1a8da3308c5ac8c3317ea049402d82ab0b2a1b4271ec61b1b76112a71ac39b161938be4a084d9116d38b626c89c69c3f21d444182bf1135384e1d883b319e138262e08df092d7133426b896a9c0b133426b8a1e802700440098e0187363cb43384df78a1e143442b4df18bc6187253cc39914f20c14181822102b537be0f58ded1dea19c26f6c1eb0a15378e0b88dcc9ba7088411182728ecf1dcc1a38766822f088408b476d9b9e1db415f87689b9f0b2c16287c2973b034c01342dd85ba38ba5c0c119023a2d5a006c00d0016043a5a6c71f09092d2635a81fa822f088c1364113969a045c0898b8089c3138c270411382262d5a08bc11702362d225a6cb9d16ea04845a64dcd8a2e3c3c1074a8987522a22270c4cd09c137060b08159021136d66da8b81023e2d5a6dac123024a2d226d8c3ff0aa20f724a5c07300ea2aca44ec4d709be227245cc4e309ae22e2240c2330901217e06b820490bb217c4a582c510b9217e15f82cb10bd141e28b83a90a0d238627188e09b5f0ebc7a944d189be1342470c4d711c123b628b83a91e21138626b88ec8857138404184690855))) (q (q (ReplayFast.packedGroup 6 0x222368c11d01d5166e0df859a8d3f016c700456b881e28e201ec60f0ad600f41488f3e8cfb167c322461f822a0f6a2e2c13d19860db4101459387520e1c28786d103f516361a08c8683ef05340fb455d88a21634226455980360a8414e80b319ed154e00d83b704fa0b6c65c8a8f03e22dcc59d802712962eca2a6c37b06e20c021edc28f0f99031e00d80c71739033e00d80cf1a7505ce2248c4f0ce1036600d8173006d01a64d084d9118900961a68e30803701a400d80250f821a7c41d80d907b620bc286854d106a131447680e508c1153606c8a68892f1bfc205c38718fd006e00d881c87b311ac29842e79c061ce2070c38306820f02010c5211691006e00d8c0107b1006e3bf801b01c20f6200dc01b0d3e1e9c41d401b8d3e20ec01284970fde187c00d83d90ab2154c2a6855d0f2e21043e087af09c611ac6ef8c7b10161ff41a48c91004217146998ba6804b03641ed8ddc8037154c2ac82e70aba15342c980210c761fbc06c83db004a006c3cb840b08ca147c43e81a30c330ec433e45938fde1e5c17385930c760ed40f6840b0c3221f42908cbe8c330d246834593876a0f641c8855300363b1c67f440b8d3e20ec2c9846b0ffa1ebc271861885cf164c1d983d907220f1406c8c5704fa00942ae82e704c2102c1c047ef87b203643f78e5518ad1fbe3f7861f0592210272ac3d907223ba41ec8553003630cc67f4d3381b2154c1ed855d162e191262bc3b319b52cce1c88ee88c3f0f6406c85e50cea187a58dc6b50e7237c2411c38d160919f61a48e448bbb2c6c39c447d8a2e3c62220c0ff05710f66034847d0bba029c1ec83db0882154c27581110802006c2ae83951dd2383c322887d19fe0f6c1ec8b5f183e305c33e8bf88bbb11f406c85590aa615341ed855d16660e4c774882288fb11f42c9cbbb108111f634f883b0b2611ac23e8c570efd11f623e8069166603641ed83d90bba39ac22045dd8d3e20ec06c83db098611745348ddd08c2144c07287a71a65164e06c85590aa615341ed855d0b262ccc2ee88239d0e11822eec025076632646a94593822201a420080d907b60f646088c191852164c0548e5516ad01a62ee85cd0d3e208c02a8069197e147c2774e6b824e1182709c3931c1d34ce2968737193a34cc3cb469f81b21a7a699c7c113aa20d2689c0fb0e792dae1a88c90945f3a6c6824619945e2ca20bdc29102f5036630c80d8969303ec70947d9817204ba205c0550c1e2b3206cc84101b2044468980e1059e1f6206cc5530ab2180420584c307b60f643bf80ff08be113428f851b0172035c06c883b106a1f643d7874d071a143c5a4873890fb202c31e8834892f145c3e040e187b20384226440b8ab2154c30082191a66102c1ed83d90882113406b8b6b1dde147c43e877f1a3e20ec1ed8841106a11ac60c8c23092e2f3a699c06910460f6c1ec84410152344e1ec8b330bda112a599c3d91666113264fc3930789321e3178c9f1e8931c61ce8c708f4f143c28687a6990b344c1e04c8389e230e263ac14f18e931ee2958ce916511af635e852a98e7345435e8df098e303546654c678a22318e3198cbc98c30e8454f4c5f96a2316e35d848898af0f6406b844c98ab19d42f28ee498a717945254c4b86aa0f32103c0d7040d2d9e1c78b66985f0e6c1824c1b88122d6a609c67b02050c6616c83390c7a0c62600c3d90bda03642294b6d86ae0f325b5c1eb197d2d9e16d834906092d8e16d834907620c9a517cce90a610836072820c91e330d460082ed17c918661ec8ef88b8b1f0407387ee881701a44114405876a39aa046c3b31a6501a6034840508162dac517808c880b0f645b583db181d02361ed83d9011a318c2118c5e811b10442058c6880d310141ed83d918362db4131806918a62d8c478860316da186430d8b670b8a31c2034c3d918362db420085530a9a170c60d840300d2320c1ec8b6d07b6186c4784069983610141ec8b6d04c6100c62a806904d630bc1348c4b0aa6157460986c7194e35ec04683070c8e321a617cc570806316a609c29101ed2d8e6098b63185d304e60d840707b2304a60dc3db1835312e1ed83d918962f8a5c8c28f17212db65b68c67080e32025b6c40d080631ba5b3cc85080631ca202c40507b60f646308b6716da100c5b74c6187b60f6463d840f0836318263dc3db07b2319c2048c7a9b3336646054e138776328234fc51b0d3d309e28d850a96d70f6c5b58e71145f0f6c60c8c2d1d26102420085530a9a170c44f861b18522d5c613826904c615ac5f18bf3007a01a45178e1296d7105c2018c1a96c710042a9854d0b85101674583db07b210145b1840b16c9101620b840516d53a2e20f8e8a9d3b0b6c1cb8ec29c7f0d3471f4e9387b23042746c6b70e42121a745c3db07b210942098c5e9d0f37740104c658ada31921f0c4270ace00c41f0870500ae046c21380869d0301647404a3980ba00bc51c4e838ad216da740c02f03660222738ce71185e308c2068c1a9cff39fc5e68499183d39fe24b849517ad39e62b68e129ce339c46128411183139c6211840b183939be2b48a3c9cdb10e472d4dc38b2204943098dc285ab0aac16a406380c63742733c05d005a06e40444e63824a11b21f7c3ef011139862d686449b8716dc6e18c6c9cbb10b472d4e498802396a71ec587097d) (ReplayFast.packedGroup 6 0xbc042840109661a346228dfd1a7e30823d8ca510f621eec1e181178aaa153c68781170152170a3d8c395044a089c3d88add07011ec6752855b0aaa18041d887e104462fec62282ab0032008c3d887dd1d2a068453887828f93217c3ddc20b0ef51ee633d8ed28417082c3dd88188d170cd416c8d6484170b4441e82cb04160e843dc87d48547145c643846b0d15082e08887bb04161eec11082a30f861f5416588188f870e7c62942a38222004400f881f05461eec3e182c11b9e1f7a3e1c7c3058a1f22151c22504420e7c2f282a28f771fac3dd80e88fd71fac07483b311e11fae3f087bd0fc21fac2ad85550c0204445a0822301ce2e5c1558ba295ab143c16e4aa3844e08846de4a9d89ce347a54dc3a70fd51e161a383430f09082e3f2820a8fc307b43f0482b8022007c40fc7e501c51e1e1a3833d0f0d20561a58d5a8ff3088c11281c51d92082a3f4c51d1a211f9e07e8d0c8fa30a4c1488b788f9f145c68a47b782fe2c4a3c9c38702591dde1c38b248d471a8c3d5838707821be435a8793160e20aa367c7cf057e1f9a096c5170a1e0f0416e86f70172327410880e502591a8e1d483a50f69139626986ce856b088c11283bb05690c4e26c8a8e851b170c138420b84161edc3b482cd0eed082e3b98815059e1f220e2c1c50f861f7c16687e8838b07143e482c70fa1071615f82c3102903a63fc820b14a20ecc1d883b507460db42aa855f0c8e1f543f587bd03ce09ec111822704420b043bd8355022e03a4054830100fe2a6c3c9881f028a05d419f84e517ba2f6c5ef8aa3038a0c4c14686b10d452a6e00c8023038e06823fcca510762201a105ca51076a1ef452883b30faa1fac10580e905821dea105ca5107661fac3ea827b0ff20e241d8880705b2079c1da83a30032008c0d0879302ea2a6c0728a9d04152a6e1d987eb0762201c3c98175004600641da81a104462f241548b9281d302940744a7182ea2f62528c39514a20d541e24a51844a089c1ca838100aa1734338854f0abe18e215ac0fb056903a6111822101d123c6112822707222fd472083808fcb17b43f1c39f17e91f861da839519991eee1c887b98bce2fd23dbc2cb05a21f423d9c0a5022d1db61d487bc8d9f14640bb8bb285df11c424341ff871634620afc22704420bbc0af863103fe0e6c18141ff8ff207fc0af82ef1536044400880230442007c17486cf01561ecc07187c706da05ac3b647b396f20bb45be46cf822200641778223044e07fc00880ad0d9e057c5288e3b03261ecc1db8e008f67088431888f102222d043d987e101ce1edc3dd84c70f711f863f087e5098e1f8a528c1ff0222004400c80ad04420bbc0af8223044e1b3c0888d7116821ecc31987e301ce1ee23d9cb9905da2e520ffc2ef022d057e1778a9b03fe29441d883b9076e057a3b6c011003e080c071415f82222d041b687b30a9e088c00880190abe007c31c8a71022e02b40af80e316f61db45ba4a7184460884136840102222d042ad85550446343c2e084370c0229c43b68ba31c2e2e6a538cb97023a2fca3d9c111168200441138221003e0c0477780e316f22df45ba8b7705d61eca528c1ff153604442a78011044a157c00f87c701c629446ea47c783d6089411383a1070107fe1778a9b022200441128019044e088400f8b8915aa30245f480e31b8229c45d2838103fe2efc1758e030f8d2e961118bf707720edc5a0876d17491ece3d980e70fb51db63b682a90fbd0bbe0888011003e2a6c1a5834f06a60bbc07180231aa51e061358a0285df33741108b790a9e0044011855f02ca2ddc3c08e0305de18e45c44e0385961fc23c0c7c70f02052c3cd4dc183d63702700c3290aaa157c3224a9b95361f525f3c293051e2f9a54dca9b017a1eaa6e0c3b1072633326adc2491a0d0aee15d87fd0569353628f83f508bd34961da8d24995f05fc19c863d075a32ba589c4c9162526164c2820e9a770b6c1a6830494bb17b452e45cb850a172a699c177099e3732696c0fd1b2d33de26b8a8e99330ecc64c4cef89ea30e2661c4cf0a5921be1c9820510de080a65fc515151d328e319848898fb133c3a6486f98fa2c244374c878a2e23aa388c3b519dd028678080a10e2131ee1fa889498bf37642444c5b89ba0d1c6444c4f877e3862600cc9d19192ece1d48b0b9616083a5cecc5b03f12dce1c38347164b2c545824b238a22055462f4abf82ee2afa050c7210d81025e0508097004d2c7e018841b00b63d92584c0b3008e006a337cca106da08122d2c51d0742080c1028f331a5a3444059801a82df169433785c702dd1a1e02b86868eff06b43bf4ad39b2235247444a918b8e169c2b0411b98562e9c08d8b5e951f14342964a8787ce03742264a7d881e3a1200dc01b194529e600d8a8694eb006c7044a71803629e2527c01b15a5290600d8dc082b7006c0ad4a3980362c8a43ec01b161117c600d85f09083006c58f483b80362c92329c01b0ca520d600d8a70905f006c527481d80362a42084c01b0211040600d81009017006c53a4801803629f23fec01b1f010c7e00d831e8eaf006c3ab45d78036175a3f7c01b100117d600d85f48f9b006c79845d5803617523e0c01b1e591ebe00d8d5a8f4f006c6a6416f803605ba2b0c01b0ac1009e00d80268f2f046c69b447f948211fa3bfc02f00b2)) (q (ReplayFast.packedGroup 6 0x302c0e38c1f1bd201820e3c58f1d0610440e342ab800630f40f48beb178200e473c86cd0d26183c01a8bf90d0e26c455d842917ae307c4398c36834307a45f58003187a15a422481a117150a963098c2a83d3000c61e8bc103d200b45af825b054907a60f48b5f04b607a45af8003187a0a965fc8d910dae1c4c71e8c1f00c630aa0f4c58700a2000c61e8bc1023204740dc8c0b04b22fe46c886d70d263ddc636411d95a62fe472d811d183e10b412c81cd903e30da08ece5b08023a243468d2900ae3742001cbc100062e9c08e8c1f039a2fe401a822b17d507367158b5f005a0a94115804b17d62e2c1478261181607340f486c91d110476615811d0487098c5fc823f806a09a45f5411d9782000c5d3811d16be00b42078da917f209846058e6703761a3c29e8d0304c209746058e3317d506ee20787968007000c5f581bb1cda30da0ddc00317d608ac0dd8c1e845710bc72d41bb80062fac1158b5f04ba2fe45e081bb005a016c2098d9a845710f472d400398562f0401a8bf9007215e411f8c370872098c5af812504c2302c0e682eb1b2a012c5c5828f04561b2c36686990d26000a11fcbc1006a2fe411f82ab0486130c03f8125084a06ec424826103c50aae2618bc1047e00e4200843d085e2d7c60f81250376017453e8b8d18ca1a3c6218c3f1a060ac430a82610a66302c422884d058607a2121c26316bd08fe088826316be04cc0258449054a30fc60f856d052215aa0e6c1bf037230dc6cf8bc0838f30dc6c580618cae311a01ac035183e090c5af8061182e38ac61e8c2b0c26071c5d3845918860aac0e68111024e0f6c5c541cd80c2305c1218b5f006a307c0e38ba708b2310c6158e2b187a01142188071045208fc35081cd084630da0e3c24316be00d460f8061182e38ac61e8c2b0c260aa46c8861f023a1b545c586df08920b4c1488c3e80c330ac0308ba7006a307c07b8061174e090c5af8035183e165430584b30f8a2e2c01f81271c3a30f421b81c6896701845d38035183e090c5af8ad90832105c61e8c371bae128e2518456855b116460f40f788b2310a030c061023a30aa030c24316be12cc5c5803f00c20aa401a8c1f00e230ac51a8c3d0b4210dc156869f01ee1b1c365869b0dbe1b4416980af0c06184461f82250aea393454882e5004d1a7e01a8c1f04862d7c21b85a105223dbc61f42ad806a307c1218b5f086e01c42d080e5055912ce2b981a1851e045405881a08487090c60b85731856049458f424380b600d460f8243187a12cc6978d91188612d622c8ba6896700bc3698d03061b399473c8b8b089230fa121c02f00b60c342598ba705521a1c347868d1a06329c73c8243187e14f42248e37171512ce01a8c1f08b230ac34f8c42861b00d460f842f0af2168402d830d174e11646158c43024a10946978c370dae21e45868693178226c45eb430d861a30dc2128c2a861b046401a8c1f085e15e42d0802f10f22c345e08bd7136206b434784b31a06310c6d58e790c2a30fa135c41b185500d601a826b16be103c615426b806a09ac60b8403185509ae01a84011b9209aa01ac30d006a2d7a186cc2b005e0bb60928da884d730f42b4826b05da2d7c0178dc318550bb61358035806a30aa135cc3d081a30aa01ac035096a30f2116cdff147900d601a8b8b1bfa1b1c38188bf182e10f42248c3f04d615b473c8291181600e41168bc105da395c62340359c2e310c3e28c17087a389c01a859d1cf2394c61f8c470c2a3932122c6130db9071e122830d00da38ec0568c3704d6071c3a48c0a861b307c1358d9917ad091611f8071015a09ac605884117ae0cb41868891048a310c22c8c2b023a2e9a122cc2b1c2e307c34f8b5f00e2182c2ca811102462e2c01f81cd182e387461e8437015a09ac605884117ae09143698ced117d21063a881c7186e1d267148bc0839b01c4114823f1c5610c461e80ad0ad21d8413781cd00ca2f5a34fc1250d3e35247a844ad8c12162c1118125084e2e343a485b7183e01643a38bd70d262c240458bc1035606ec70884ad186d20f632d8c36903f196c60544898a2205542444801874219c23f5c135062206bc0c047e3965233a463e47e194721dba3efc34306f106c61c386f70df2327435a8c8d036207e2227c5e3089d1e6e1db879a8fbb296c02a47b7875a1eda2c6c3830b1907de28881f68fb70554633432186ea0c823e4c05b1b8916963e385a480c7103403147b186ee200218dc3b7063517460f685d08f372c9c4204783873229d2385c82f149d1a8e0088b36847715d411d459987621c2a2adc51f1655093613e824c86f33214296428d873e17b475442258faa1f8c3ea82250bca0212112c5cd00aa08941138ce0838b0edc6c441a1806a2c841174117870a0e1c3cd40ed8a3a14dc2aa854f0446088405284ed0519021604283790f621eec11180190fca071407f82b9026219ec0548d1f0a362ad46c3845e810b0db43d887bb04161f24042811701da06841118bfb0ab6155400880230c020ef4622834b0f560aac0b287db0f06052c5e140ed84462fec2aa855f04120ee407e8647175231242cc80ec83431eec3d881170666088c5fd808506da1f242aa80190046157c1db8647034231245ec83150d461ffa042c7bb041606ac2aa854f044608845fd8bed014a09c45b085c300b6) (ReplayFast.packedGroup 6 0xac01e8c3c8113096c5f5407d83722f0203dc07b16be000c60b802b187a00c403e8ced150501f63a2868f0006305c03d8b5f006200ac61e85671b8e1a1c6218ba708b2307c51e8c2a80f701845fc807b183e00ac61e858f007b000c60b825b17d600f461f825f05d501ee03d806117f2211c56c84a680f730dc0308bf904be302c015865b187901e61708eea80c3018460f8c2b00c700ac61e8003182e159c116406180c601845d340638006305c0158c3d146a30aa030c02b187a16440018c170ace116462187610c12000470d402b8056090c5af402b8056302c03c826717d500ae0158bf900b6000c60b803100c6018436b86930e2629140448c3703662f5c3a8807c80c300ac5fc8003182e00c40608ba700c209045eb406180562fe402d8003182e00c4060807f00c2307c08d80870d1a1a6c6158ba700f22fac3a8807b186e02bc5e0847f0a7a1cd2057c22100562fe40268139004e02bc15486d08183018460f802b17f211647a88c4280c301e45f5822100562fe402d8003182e00c439884831af62f5c153830701821c5434a80610112021c5e081ab0222013409c80c302122be2061c07f0235030601582ac80fb335460f407980560732031c00304d6305a015c003182e098c5af826b0006305c1318b5f00620984605825d17d600ac3478d031cf2392c1558c3e805700ac5e08003182e098c5af803104c2302c12e8beb04461a1c7408ba717ae2c243e28b8a8057000c60b826316be0984605825d17d630ac015841b0ca101862048e66805730ac0928b5e800700ac5af8003187a01841318bf880c3000c61e802b047e2d7a001c07d17d600ac5af8061185610ec61b840100f2307c2c7800301821d0c6948dcb00c62f5c5d3803517f2088c58482451715030603e8beb185601e47378c1e80fb01840158b5f000601f4623821d05fe324c055816880fb01840158b5f087607a203cc02b16be38ac2188061187900ae03e8c3d00f22fac015822b183d00ae001807d187a01e45f582671816013c08e8bd704ba2fe402d821f1b3e30dc0df8221028a2b5c56d83d3082606845d38b0900362e2c057802b1ce61a042cd8e8f0d1e1a342498697194e35ec1858309026e30ac09080c101860e3413d836a834301e45f5807d187a000c12e8bf91b3e30dc2098267181606fc53f81191cfa1b5a08ec00300fa30f46cf8c3700f22fac1338c0b023a307c3aa825d17f10476001807d187a367c03c8beb04ce30dc605842f1cae19646234079800601f461e8579009e01e47288c1e80f3000c03e8c3d1b3e30dc209805d07d600bc03c8bd71cfe06d41f74079806a2fe4111800300fa30f46cf8c3708260174017807f009e04e413080791816009c52180af0d1e1a3434886971a061a6c3798c2b023a2e9c08d81bb01d611b429e82c3045d04761118b0917162d2c727407d823a2fe403e8c1f00c2100403f8c2b03422fac0e3825900ea01e46058ba702362f5c031870d07e1068608e8bf900fa1d3c60f411d80c2047434886f3080230ac3098e62823b047401a8bea823b047403084010006161c17c87c91716292461581ab1d09047660585b100fe06845c5827500560184200807d183e017473a8beb038e01d403c8ba717ae06cc08e41a185aa095c03ec07d03410b562d8807f04e9095e60f8c0b05aa071c03c825685ab16c403f8276838f068460f858f0446018420082591816071c5c5802b023e34da0e3cc1f038e095e5eb81b30b1e01842008449185630fc3af8a7c838f000c0278139004e071c61b81cb05a9071e03f80610b62130c22241a180c230ac0d08c430c0e162c2168c370b5e100409281c7011619543498c4718921d1c2db86670ac630fa0e3c2230006013c0df81b518162f5c09c8899063a009c12b8cff02023cba0d0c061085a30dc0e3830d18160184615840115b2160c17681a1187d0bb62b1860d04b22fac017829105da39e2186c061085a20f20d0c7fd08aa3472030c0031cae311c32b81a11816000c72b8c470aca013c030803517f2097c5af802f0e4a30fc73c860f05220bb63658d030e961d142e785430b6d0b565188d1680c3073412f806083d3195461b41cd806a2fe20d0ce5b17d501860f48b5e800706845f5858700c234c4001806103422fac13281cc855b33545fc41cd839a30f20e3c655188d01860d08beb00c22e9c0018bc116be00b40e382ad183e39245af8bf900b630f46158125010e1a3465382d501ed0ab65af81c717f2000c61e8bc1005a10541768c2a838f000c61e82ad038e310a156c30d187e000c61e81a117d601845d38bc104b2302c15684150b1e1d7c733430d83422fac0018c3d04b20bae60582d38cae0aae6248667188d071e5e0802d03422fac6158427024a2e3460f82591816196c72e8c36834301845d38003187a2f0401c81c705a630fc0d087451a0639942248b8a834330f41558b5f187a07a422c81a085a72d7c01a8bf9187a00e4114860f1cf21b3468186930e8a07a4741877f0b162f5c6218f391ced07a62138c2a838f30f42b4830d0d96340c3a58745038e30fc307829103d20aae60f8e6f185507a661f84591b6e310a0e3c5690afe30ac51e84bf183d0686621858b0c123a0a030c1e917d600d45fc8003187a2f0401c81a1187e183c73c8d030e8a01845af8119055501860018c3d04be))))) (q (q (q (ReplayFast.packedGroup 6 0xb561eb83d506f20d9c1b48e0c84af20b412b87ac85a70f5c1e98dad19d632fa12bc3d107ae0e8415a85150a1a095c38f8d2a856b08fc41c422d8e3e08b2156c14516cd0a9633b856e847f3b7411f426b8cee14e211fc23f103509666598794847f347c12c883f047e09ac29a828f8bc60a94228426b84b235f441f4259851e16d430182ad047e0f441eb83d307aa09ac68f882d09861eb427981e5070e1444419807d1d4e1efc28c82590de2140c37786fd0e3a1ca47a284850c9e127212cc3d107a6096203ec07d106509ae15687ad1a3e130c41684e904d50ab611f82ad051e16d430181eb07a2324c28d8d1f0a163bc466e8eef1e6604f40658019056a13cc1ee81d50a96154468e86291b2a170c62c8c770c9e31e215ac603077e2ad408582d111010ab641f82ab8ce63182154c17f14aa0f3c24f42a5889619ac0258caa853307b428d876f021a230422f85ff10ee12c4285428f847e208207bc15701ed09ae12f879484b32b045628dab159d095e7678202847f08fc3df8d5d098613b412c82570f29098e3198b2284af095c416825f87a20f5c12ec511029a3a34583425989ce08fc3df87ad106616941dc807d9012192403e42579036349411f87be848b1aec5824243977620fa120c0a7025508fe68f84ed0f2a139c26182410e3e20cc28c823f0e5a1b14317882d07a2206c6e98631045a2a040a28df30f59090627382410a3220ca120c729098620cc11fc3d707a605dc24f422f871e3542116c48b09f2123a115c34b1d75089e13e836f05c20a7466580490031089616d8c2e84470fac6a24221876e37aa10fc38302962c540fa421d8bb2007a105c33d067e0ce4469407780ee30ea0f4c0d716390736298852f0a2e135c4b641c78a4602240dfc1eb0b8a142a0ddc3930e210686558873882f7146c22e416f88d63c5a0b3c16702de22cc0aa88e682df052c0a7893682cf248c46a814d13bd004600887e082cb004458440978022025a0afc0111521056e008816e8273004443741378022154a092c0110ab1033e00880ce818f0044063401b8022006a090c01114f10476008870a823700445494117802216ca084c01114810406008815a81ef004443e40ed802217c2074c0111075038e00886528187004441a40c1802220ba057c0110ba1022e008881c81130044084408580220402040c0110bad01ee00887ee80c700442fa406180221f3202bc0110ba900ee00887c0804f00443ab402380221cca00fc0110ac100660138011803e004404287c68023007c01d8223004608846a9801104da09c471a861b0a7d0046011803b1aa63bbc1d0822300220064113822100ae09bc18185c11cae113c05640578bc638d201dc3a10a9e157c659863915f9007e00f87e501d1007e3d5881900f6007c0318221044a1f74030839b199a021401d85e317ce015c16e403b80761e1a030c7850022008c0b2822500c20e1c11083c10df21ad404087f30fea143c2f18be715d102061128061044202241478be7175a178c0404089870e0f0437c86b505ba07d4287814b0f1902060a5878e80c7018c3f280850ff1007e03d80890116007c77e87ba80c719cc040401f8fca045c008801f0172038c3d980a5066604c43d580e500c60b741e084f70dee327410887bc81130224045c7a301160ccc1a983590ffe1fc416c8d8f1019022e3d9820b0ee50226044807b0aaa153c1118221011609bc3d98d790442082c3f2882b0ed21f4404080af0c362e1a045c33306b2022c3cc87a90f3e145c1c183c10dfa1bd467b87a48117022c1ac833301821fcc16c8d8f104d0306199820b0ef6143c16e80b91df9022e1a983330f421ed4401820b0ee202943c940898aaa153c111855f044202246bc83531032030432580010116018440240c1810a3c82045c63d1061022603d88190f561f943ea80af0fca022c04440af8442178c5f340898022088400f808916f1022e3f28011003e0a3c14885e3170e022607187b3056a0ccc56a86ce810308845f682250522178c620407d8c7a0002031c06301d901ee3f2807b00fa0e94403407d81d2206203dc0e902be20643b68a9b056a1dea031c51d1af90186166822480b30e6442f40578a1e1444413404381ae148c07e866e807b135c7a9403b8022008c1a58167154500d62768d1e806308dc525402b8cca18fa001c05f01621a0a000c003182e00ac61e8001083230aa000c00116be000c60b8031006a1d1c3498687174e1d14676806117f2088c03d802b187a159c6158443024a37ec22c808701162e2c6218059095a2f5c6058b0900f900d60158c3d054a00f461f8035186e01845fc802b187a000c60b8dc7188600045af80310ace2b642db858f183e30ac0928043010e1a3c3488ced0de6115423785250c2e0b4c60581d5178200ec6238d1d063d010e02b84b4807b00ac61e8003182e371c621800116be159c30785b70b1e307c61583e1096900d60158003000201ec2618446800330ac0008c3f007a2fe401a8beb008608840158c3d0b22000c60b86131476018c51a8b8b183e2e9c09380b3064a0a6403887831aed00060158c3d007a2fe42c88003182e159c30785b701021d143a18ba719da37f460f8c2b1a4600043b080f6807b000c60b803d187e05ec044403d805630f403d803d0b1e307c21a8c37005630f432a82aa807b) (q (ReplayFast.packedGroup 6 0x140a2b2c5550bce10de21b8cc91956112a2b1c0c50aa9158610181668a8314942a0455f82d20cac5e1416782d22ee4611846902cd15662ac855f080e306a2afcc1d08422d522accc0f182a10545a945559c3215ba2a9c1ef163112f623a83f5097a335c57845519c3230b22a7ca0b058a271a2a0c4f502d222741958bb88a031404066801886570cac42b884b0296222229fc3a91705082e29f820b0a81151627585c1015634822a1c233192915061a3834311a114fe10588db068a274a29ec33506f114ce26b88a88a0f135c271884a8a03140400c450388ea130223bc08908ee115c44a433b86760d044eb45018f5e02da27fc39d15c912d61c18d46863f1d0437f8b828323064418f448f8192123a23dc5e51995080e26b84e311e5036e1ce847708f6080c06d816a885f08cc3e143d1868213641bc424b86ee2a543d740858a420eec6508d11032e02120eac24b011602320e4cb6b1dc632441d983d104fa07ac7778cdd19c2055c0e481d51cf6032400c83fd09790c7e0c3801885ab15bc09fc13f05e222ac33a84b4827f0bc433b813f085e32441a782d4827f0bc42178811085e09f41788c91076619d425f8395115604fc2f68af6827f09f418f81ed027e0e02217c2f1115619d4217431f82da251428785ed199602e427f831f0a5d13fe28787390d6a07ec1c589e8827f3324734813f0edd00f61d780e70079136e171867c897f0bc425f8c55167222ac4d182c1139512fe64988ab096b28a416789a28967005c005816a815f148c72180ae892f09241a98d4085e30bc47668496895b136c319866282c7146c1848d5d1dde3ccc0df816302d50d961b28d8e866305c41248330893b0eec2d24497945222ac1688a0c8927005c1ff42f185e2289a244cd1d01c511562708c8285e322ac50682f109250c762f1880118c20e840f584510a46112c68e8583018205cc18e8ddc85e311542f18a0d11560e7c64982f11996174c24444938596268a244c0b9128a164c4b7445589121152247c0db003112262448a28891733dc50e4489915619ec2358c2c81ef3bbc0ae80f719b9121626b899a801306043548008848713741214483829e070a0d3c141034d11fe58d8f1c88df18cc0a78a3e88ab304c455443781be1c3a217c9cb059228a2215c2d90672363a209c15704050bc61788a0c87df0e2c0fd43d789da14da1eac39119a50f4e285862d07b90f461ce8ce486d30ebc0738f5309ae28721b1c8eb1b4e3c72002c3e50895000e0028002801300140044361800a19fa177c4dd0911071e225850b07be0bba0b1c51d02c6030c27981c707f2117a18fc46b14510c7625f8012862302143ae430d874e07fa178c2c513950b564fc864905a7238c00041238676299208ac593022a048c28342b589b22702154c4e31bbd089e040822681ef032407b425f87620d3c64f4243829e328a11fc34706f103162f2852303da332458e844b1a3a160c06f80c1023a36541fb8ddc805709f452e4005800a00ac40d882d05a6097c3ca8da3152e1df416287ec800b00143df407d892e1d02015c02b000a1efc3e58833082607b406282b50a1e07941eb83d307aa133403e8e0d195a3c94562850508ad00ae18e8005018a0ad43df8795105a0534178871f0e721c1c298877d08d6090a002c0c5056a143c11f800506c600aa11fc0c5056a143c1b4802b863e0c32002c31f0552124415a8517018a143c11f83d107a60c342968dcd0e721ad40fc8acb15822b14255842d15b6396c55b82d509ea124456d8005157a0d6c40d4005800a151418887eb0d5a00aa16ac0c5056a143c29687390d6a07e40fd80050a820b543f58e391c6d077e05281de863b0c7415a431f86c20ad2154c2a905a70ad418f881b05a620ca154c2b50a2e0314287831f061a0da46e681710a5a1cdc39383d707a620cc1548dad0c7620b440483ef0c321fea209c2b50a2a20ca208c2fb1929097e15a80c509b2097a1f8c0b916390fbe06283d704c50fae1c3817f0a322612062c0c505690f860f5851f1a9a2a1c28580f301f211dc00c43db8a4207ac6a6850b150e11dc0444165876a14840b2840484b3027c0c280950031086e29080610435095e1d082591e2a095c10043998322337406ec0cb01ba00621b3c5770aea200218ec4e30639031641684d701890d8626b882c863f133426b8824863b135c3c542f187a20f5c286848684b3013c72b87251001095e2248800818b08fc41c80c50a1a20b2062c2570f5a0f5c1ea80c5042a1efc0f385171c1a07ac1e98acb094e2b1210ac521080a0ed466e8eef02cb059468840c59036095c3d68215018a0d1c12c40c587a20f5c1e982d50a26145c3df8cb3063e03143ca883f0efa0bc4318882d090a1c8c38b842b10420b146fa87ec842b095c3d6831d05aa13fc28085170ff61efc18f8215107d0bc640085e505961f5a10ac38307423bbc7958219028a20243f68a57168e0b6437b86f90dda1b842ed827905e21f5c1148d1a818b03f410a866f1e660314030431f85a2010c3be431d86861fea12bc25710650c361eb83d503ce145c70642a987ae0f4c154430b8776021410943099dde3374799830885a720b428a83d107ae143467b82d305aa1ce43278b4c8613032c07b40f581ea3c7a16ac3d707aa14b416a873706c60d8428142ed87723882175c6311991) (ReplayFast.packedGroup 6 0x18cc177421f875a0faa0d8c341043d059e28781b0811b02340b3415f858a057a046c111011901b6254806c883b0e2c20e4437876e125a218c3971d890e662628cbe830f061c1cc442f8ad208c2117c3b1045d10161cf847a85ab008c16a43c78862360a1e1c27d0db50d561db881486570ea44c24137872e04da191c50f0a550c6e1cf85e50ce10c3e1d383a912ad0bde6748312847f138c11f42978a1e0e1c1bc4295858e25ca133c2c711f5092e28b8c72844f1ac439d85308393265c2bb4199817207da0b3c15f13760b3c4ba415f85920b044c840999bde26f2046c2d114020b2c4bc404d847a0134024820080eb147c750406d9ad6057a029c27d0119008e011805300ea2dac03a80530046072401180531dc601b404c40758046014c64c802300a632441a7816700da1d64283807482cf086402940db9bbe224a04cc8a9111e216c215889280a7014c62a802280eb213c43388a9111e31d444940538046014c74a802300a601b4625855f00ea0fd428f809906ee13fc011805318960e441e380db1e063bbc3118d69098102660298d05004501d6029802300da0f3474a82f680a7008c1c88d2700ea0664011839102ce0f0c04c805282cf0e441e2837506ee0ed42f68e250ea612f2029c023033201d4649840100da0f0c1ad835500a600345318af914d20fd46ac8e771b26099a029c02306aa0d6c64985211a22065c04480df046a0f9c0b4805280eb008c03a83911a4d01d60cc8023072201d4035830f078a0ed40b3407583320c3c03a41999a9a008c1c88d27061e0664678802307220f1458b85a91abe092c119822684971524664419980460e44693830f00460e4428f83c506ee17ac1258297080a0662125c30f0a3e0a541258464861f008c036835b05ef0d546498540844f089c57542e38c823502133c32b00022ed45d58597175d0666597819880db008c0368e990046099c0368e9484cf0bdc011839100da0f1c133840114d20fd473b8d0b15f20b8c2f38cf885c712a466b800117f62f642cb8c208147028c1f3844284cf008c036839105c6179c31083cd04ce28ba17bc02300da3a54011806d05ee179c310878107990bde6a682e380da14942c08cee85c3171c2ce830e844f0a04542408d84a6089c06c838080db008c0368b33004601b41d9827d0722149464882190bda338c06f832307020234170808b063502361d985ed04fa0c8c17b839107020b8c25b83f501190c8e2f68ce301be0e4413e829d03de075406c42e387020bdc171408d8a3e02340858cfd098218ac66b842f18ad0b8e27a8322811b147c67a808d0bfe35d46d984c0844f0b8c12a8226885f33f44ca84c08647147c21784b70c560c8c32383fb097104862f6843680db04840368edb004501b60368023072204841e283b506ee0dd43a98461097a17b471244bd9ace16c42df8a691a7a3322230cd4d00db008c090806d1db6008c1c883c5076a0ec403a806b02cf17b4536406d8046048476d806d0a3e008c1c88121078a0ec41bb8a0302ce066414bc0950aa614020ccc0ad00e206620b3c2350bdd01b6011839102420f141da806d001a298c03985ed02cd01b6011812107220f141d883b5140601b4597809f030e140203ac51f052a0a5c03a824b08b90a5e14a829708ba16a4125429599e20a520ccc51f08c235846c984c080f3066403c429799fe099214ac2650b4209d2132c2750aca09b2125c27504da15ec44f41678f5e0492090c0230cea059c011835b0a4a048427a83c307220a5404cc099014609941258d671a860a6a14ac02306b6149409084f507ea147c0b383c306aa0d3c1c88db5097a2be46b38a6900ea364c2608509096e0a5c14a844b1afe1c6c13844bd9b6a0f0c06f824a82cf008c1ad85250242353427a41218046059c64983c300460e441aa835b0ac2170409083f5088a02642f38a6d1a99092e28f8d11032e02220b3cc9300460f0c1aa834f06b6059c09084bd00460d6c1aa8c931a9a059a090c3910a4210146888197049610146da80b30242012c55644bd95f212f42d9424b81460994125806101660a6a0b3c58102cd16ce57c8c7a8b03138c2c045b180ea01ac13a45818a4a160416488e88b57145c35e8c868b03232c26a88c889771c9422642a18542160414d442f8a3e10bc1c044b79a960e02217cd4b096e12ec1fe8cfc885310ac4f8441d85b2052c6aa4115885210745b240238ade10bc0118e190026045414385e5163a332422580df019a025c65541159c32045401188e10b6216aa217c023085e38622aac553011504562aa8115004615bc2d8c5e7002633246c5844a822b04540118cc90c6a18dc28f811d0b5f03041fd845c822b149408a867b0a6630e22d5cac9199218dc31a851f018a004c060848914d22bba2cdc39714b116562d5859f0889045608a8023085e1552134c4fd19ed04562b182690a1e045416289568b2711ac512458f85a20b144e842698b1e008c28f85550bce164c13e85fb1c2a2b8464a82690025164e6648b1d0c6e18d42c8c0c107c5163e6498219058a24822c5c2c5123d161e26b83788b07135c4a0457793ca2c1446c456d8a1e04522b5c50f0a1a24ba2b3ca0b13ba2d4449a45658af6170a281c2c51389008e2aa851f0bce158c2b283f514d235342fd85f30bee0e7c58e8cc90896359c0b9802300e6))) (q (q (ReplayFast.packedGroup 6 0x105c270850f0e9a1ce435a8199071a3c740fc884f029a22a20ccc41709c21d3439c86b5090e0b2447d8a25033226a2243c875109e22a40ccc1990e1d105e29181ed03ef008c287850b08e2105c4d489a110ea2314034846b029a14c439c86b50e3e07dc24380b9098f0f7c2264417882e0b0c457441780460b9a1b7c1f306dd072620b8189098e105c0e48043125107262a183870a1e131c46c89e90b5233a40e44543882e03f629080fd08be154c1fe855d018e2c7213fc649000226d431e89ca833709fc0cd42b58a86133c15a45439196131446644c7898e105a26fc4cd09ae24ea263c4c704ff0e6c13f41af89aa06ba26ec2bf0a99131e1df8525033509fe57e81ed01fa148c244424189122bf205bc27f016d06266d180fd0a4634b40c1818908be031c23182411b0d110616389a8882f131c4d78441098e2a9c1df8525082d131e16284418882223a24dc2c7115d125626682f088831254649831d088112561df852506de105c220c3bf0b2d0dbe29181ed018a0dba212c5ed0be1108e33d833a882f17b406285f086eb137c26b8a1686df0e6c54f8b1d15fa004c24482dd807e35da140c50f04bf14344a0412f81ae04ba128ccaf0dd6294a095cebf0bea04aa115c1150455050e1b78142822b094408a841e84a3105c211842516d108ae57d8b6e81df2aac07740d18bca150c14083770bca2ae4119834b01a2166c53d8d17007609442c041dd892a126c0e1419183ba076405384ee8317147c0c884c082c333441ba83cc81df269c07781611776288c5088347031633ec3bb8ef1128d062e0b0825f0736288c0778afd0c62062c7788f2b128e289c411814d0a222bb20c5c161177628440778347144636843bb822b128d03be4d3816104be2eec50888f905ba03bc109802103150b7612f8161144632cc4a38511177628446d0844113fa0cf41f882dc8883097c0b08a23177628446d08971098e062e15f89ce81eb19d45b640ef9e4a062c07a834d01dd0c0e05281d884570afc0b0825f139e08ac2fd844084bf269c18181610d0a27ac26e8ef1128e097c4fe44dd93d6137477883031422251c51189cf068618cc24c8b3d144e0b5c0c983530ef1184e28f85098aa6031a26ec2bf14210c0e0b08bbb134e27ac18188dd11f20e245118a1113fa0ca467d8cc107810c0e0b0859902c214245528a1082c3058451542d381fe147c30941a7877603ec0f685230ede0b4c0d3416182c2269a0e2c51105b6382c18181450c622e720b0c1c50c360584142c3951dd107164d381610c3632640e2816113fa27ac76b894704bf10ac51141c582c2097c30d82db06921de41d88c9f01fe07146ce828500761a8c68b8b6684bf097c30d894711f227ac07f8a23068a208c26e84990c661adc51386891a9a2b9c331461b8586273a12fc25f02c30584508461787c2081a30ac51f0aa5184e711850b08ea03a20cdc5f1032b03f4291846300da117a008c0fb0e7a148c3b784630336065422f80c71b0e2abc22683e7002117c61cd8b0e89631f6c37285f085a7142c258845e834f148c0d342138c920b4c4fe41a783da03f4109850b034e35820a9c13502a6000a306c2551b7d182e07286098a3e154c2aec51f1c46117c03683fd0ab900260a480088abb031c22844e5868e13921f0c0d707c21572026c3a11db20132303c34d0a8608cc2cd82bd857a09fc0ac411d823a03045cf43cf89420f3c5334107814e041a263c34d05b60edc530824906aa1de450c8e3f0c7605c42638a2681df03bc052815903b117d607c80188be30e2c65b4129817204a22f7c4ef03b905860b08a2a825302940944161859a269a0acc15902c200622eec353180d0dd61bb837506b21d4a2edccc70515087e19e821e893311cc2648262891f198c24c865e83ab12a41ee413b84fa0ecc6708cdd1e663bbc09d81d5091d175e03b84628bab0cd410f45d1858a213a20fcc691902107c5b844c7898e2c422d9c3370b66265a2e7c5c109f2377a2e2c1a51b0117061d6863d0e5d16de2db86b287730ee44ff45b78e4e2b8a2d9c14b160116c62fd879a8b5314546614597811a22022c0c34b15651536163891488ab0e9c070433b8a4a1152150c33b02022d1c150437b861e0382080c3850706261a06ac875057e220a067c0fb019d024606a834b046633142a6827f020202441278ebc860b0dec1b88304815f0ee4057457b8cf6320a057cf33015e3bba2bbc949059e245a2b4c33300fe3bfa2b2c4cf0ec9158665a8df2819f0ee410980f5032a033c3b1812900820802049c0f90125157e4de89670a830ebc69941af88ce14c2091c3a90245059e1c3850f0a2e0ea40b3852d06f206bc6e6452b8bba14c2241c337090511961c2838310d50cfe290810d07f61192194c33f07120b640a78cb08127024c0984321859e25ca15dc24904e508361248ef7065205c4106832085430b2c4c5425390b60b2c48b422b83d60e841db82db07020a0c6d2825504a600ec080822a837b0edc0f5839d04fa03546388d0905420aea0dbc2cd1215059e1c381bd02ce3d1435981b7180106f6647838702ce06f47a2450981fe300a191cce9064507960f286b91e1913fe27188ce897b149467744b991f6136451244b79106125e4e882cf12f511ee161887488c325441f5c2c312e50b9e16082c9135106be0d782e685df) (ReplayFast.packedGroup 6 0x2394069c051007a066c0b2839b15fa178c31b8635023a038c06985410a1a081a069c0e301a62172071c96701b715042868a0a80a300f424885250845013e0a283af0a2a12442a0817709f22c2c39783330c76391416f8d06807b038c5dd803d15560b5201ec1650336038c009896f009e268c02883af0a2e036c4a1850f02b600f4245415b8a1e0da445540db875e145c06d850f054622ac01e8e050a59036e0288944809f05940cd80e30026013c4b740519dae12fa027c9a3009e143c028834911ea0aa44fd4051871a0ebc287851711ea138c2968dcd1bbe1ce40b889fb0d6a0ec416d83270c3207e42d68dbf0559013e0278ed71289013e09f833a8027038c02780f501c6013c0288012807b1ce435a8737193a0e340b081f88027004c027819b19660a040118517007a056c45380db127d056e15188a8807b056c01e88ae82b70a8c011847a81b70d8c4cf404f8026013c0718bbb0336080c76b860b01370ebc1408f52809f038c0cd8bbb009d023e02b8450809f147c1d785250406023c2868a471ea6013c0728d4d09ea2b240fb885a811f0ebc047404f83d60ebc5238f531b9a05c40ad804e811f023c454851711d6327439b853108d211ac50a408f8a2e35340728211193a1cdc29885931151013e06d884e8027038c0b2804f039a0d5c143838f00a22db41e283770026026c0478019018e3afa028c357071e0a1c30480f901e6031c00c8159089a026c02881d903c60c041be84a4839b2eec0118cb312e6219c4a8890508d6143c78e86b50e720732027c0e3033605945dd82b51dae25cc292851f0c12154c07c80f3018e0064226804f07ce22e427a8905117a25b44b4814d08ce2f1a15ac02308c1081e15f89a081c7038c10382f107360ad42f18afd0c6e18d458e8013089603041e38e6a8607378406b84ba85ef11a42d540e3840e147c1cd82b50bc62c742258afd0026154c025863501c601ac170c0b30031034e1cd82b50bc62c742258afd0026034c0548caa852b143c2868900840f081c514819b040e0b1c506422f8e721ad43ec8e58840f08bc1038059052a0b8417b84d714490bde30480e511da143c286893e85c30b1c0cd4295833608bc10380590a4a24d414a84c30be223842688a6907ea029c1708444852b143c1d7860b1ea508be0b2819b052a05944b3422d8a3e3b9a103c2f10046165a0a9c51702a633da0cdc065135d05860a2822c82a7143c1d485170e6e1ce464e86b5191a084464781531cb101960328165040e255c1178161071e383c13f41619966066c1ab82f71242058428b852d0e721ad439b8c9d06ae25ec1c681f9028a08b41d689b503260c0a116c357041e05c41814207845e08b40b2895700ca081c659819a840f26f428b80650a5a1d0437f8cb3061e081c2f286071369081e28b852d0e721ad447680e500ca081c490812982523962187c40b12410bde28b80230965066e287819a80130e3457480bb03f200cc004424782fe1702117c4d7138d08b6292842513a226f4166897a83330e8430b4065935e059403288cf0332255c5558ed70a2e138c490850f0a5a1ce435a897b1046271a103c517096506665dd8198839305dc27185ce8333255c0cc81c90046325c13f41c98a2e13fc2594199992612da0adc0e5045e18645b18641095e2c5c6b585c90f4d01960b2819900ca056c467830f03d207240b38920839325545b988fc82b7019446384e312a6145c1cd8aab15fa18c44db81c9151e081c2278739028a0f7c11640658736149433d85f10cda13fc2f485d90c6a00ec2c48add067630e424883fb09ea30845788401094a0fb40ad87fd17b21c540008bfb00ca1b6418a82468393254c46389b70392145c17b43e9920e0b3448f41c9918e25d44db8823123106660b281c903310ad61cd8a9e83930e6c57e86350c6e178c0e4827f05b60d2c58e80c108962cec1f4861c83930e6c57e86370c6a2c7428f85908333165c29282d50332008c2bd419989220ad20b2c199039205944de87cb08ff29ac13f419b8a1a246a0b2c1c90332059438389bc82cb06644d784870a8606644678165056a066c6498883056a157416a87390e3e248428789c705d62bd20cdc19b02ca21a445581bb10a231f439c86b5104621ea0cdc165033611fc2aec53108d6247c63e89c888ff1ce435a89211e3a25ea0b2c883004605944e8847f12f505961c781651241150e5dd8486896724844418f1912f5066e061819b04fd121e0cc81c9137906660cc87070a85066624380230966066416a8a6b0c92000431e89d6890f121c0cc888e890f150c0cc84b30f96121c0dd8395076a0f2c09f89290aba11ac4f6455d8a2a3c5c4c3454d94de36d22a1c19903922772259c199039212cc4478c9305aa0dbc4f688d9125211ac6f8850f0e721c7c664863115ea2792259c199090e12cc44789ed11b2261c494847f88d611fa259c199039212cc0dd8884896706ec0cc848703920b244ed4487833207241b7cbbb13b9085e6b484b3042d06660cc818906dd105e73b861c86df06640e4881311360dbc1648a1286df0dbc4098cb3126906660e48199082e1c1c02c8934882f06640e48417177606ec42d82c91291105e2928935063a10942cb419b876a0d244a58f1e82cb37cc0b28204833306642928707033506661b7841703320b5417388aa8333)) (q (ReplayFast.packedGroup 6 0x381478c41e59342078e15f89c6839303540c488a88253250406ac1890252035400481c90d6a1ce41cc821903c607943e589bd1bde226a0f2c2f1027e07da0f1c00903921ad439c839903c614340f287cb085107961c589a3139604fc45589fb04f62b7c16c83ab03c907de1ca8e9083c727743e589e881ab062410c8ded01a907265a8888f0eea261a094ca6b039204a43e589348253148c0e48945126a0e641da87371a221c9c0b881290e01072610c83bf0312243442d4191874e24820a9c3531ded04a631e892c82370afc49040f58672294a078c2d9067212c2071c4dd07d101f643a82a3135100ee235894880130ba4004816500fa00ec0348cb3120901f61748009007601a4659807d00ca038c15f893481c700ec0348cb3122d01f6174800900ca0ebc1cd803b007a01a46598d270922137c03e8dcd02fe24b203ec4f90a1a091c495403b85d200240b2803b00ca01f415f896705d200240b2803b00fa019403480f507d501f6174800902ca254201dc2e9001200f426682e900d203c41a6803b0a1e002401e874d0e721ad472f8145044a18c4292849100fa01941d78dcd02e2038c57480b9057e0ad450540f185d2002401e84cd00760ba40048065075e01f4287803d092201a4292874d1b9a1ce40b8817f0d6a397c15f814513e2038e1ab819080770ba40048065075e01f428781f3007a1244034803b055a3d4c39c80e50d6a038c07a81291325038e1748009007a124401d80e300ca325c220899281c70ba4004803d00ca0ebc2878dcd02fe262a03ec50f03e60ba4004803d0922059407182e9001200f4248806500fa03c470f407d977601f2078c50f092a291a03ec50f03e60ba4004803d0922059407180090b2e03c403e82e9001201941d78069069a143c01e8491099a2e046e6873902e21ad45b186191cbe16b40a28dbf044903c6174800900ca143c01e84910076291c43a407d8a1e07cc1748009007a12440b2806500fa038e4b581c90e9901f628781f30a2a038c048807c81c70ebc248803b148e37340bf886c81630d6416d8249030a178411c801901e20a0c36d407d93fe224c0b7892c8067078c0ec84c31bc5009616d8778801301a4659821900122544004802500660ac201dc4cd090900ce00482a7006615b44d087d302a500ce004802503ee01a2012c009122e00241cd803b070e145c287852d0e821bfc7a283330e721ad46478e59006623b40588737193a323409a814502e2017c03481ab00fa038c24880251315038e0c086a70fa60d8201dc00900d23b8c4c94009823600ec10c8009059a25ca01dc009043201a47718966801300242c180091282038c004820f0a1a00ea107c069041e24d2004c06901c60e3400482ff052a04b62b683a906ea22a4053812d067a298415442ff8012038c26b82958a1e00ee47680e50075009616d83b71a7600943068326841f0e6c1ab829481c7083c07182df1281038e10780e305f70b3451240e3841e0b3426b850f07520e1428b88ed06f237340728171067a038c4ff420f801201a477189348013002410742eb9b9a0eb44fb420f80d23b8c505400989ae143c28b852d0e721ad472f814515d202e41cd80691dc6002410789f11a7618c450682b5898e0a32107c5170a1e14b439b8c9d1e320eb452a820e801301a477182a703561244175800907460ad44f840098a2e143c29687390d6a3d4c6e6805f102e0022175c50f0a2e14b439c86b51cbe052457480bf1e320eb47a98dcd102e000a16fc50d09ae0ea41c285170a5a23b41bc8dcd0e820b34072833302e21bfc6038c7f13fd083e39b8c9d0a2e083c108850f0e721ad472f814915d202fc153880f000507de77181f68573147c22f83f514090ad61248e3e8563135c48842ad8e9a0e6448841c98e721ad40e442a989ae27da14ac675167d0a36286839908e6376a0fbc4d7131901a603482e9009e07dc103c27d051907de034802305d2013c0fb8cb90a4a13c42708ac883ef01a416a815b00a301a41cb82e9009e09f4028852503ee3aac011827d0bce32541cb8afd15860bec17f84f10b8907de03482e9009e149413e8425199217b42088b2c839b097c1bc406980d20ba408d804e839324144338f0d12a1069e1d688de80d301a43b381c9097a01a60e4806905d2013c0d3833a83931494174804f193219ea0d3c0ff1a9906960d38d4c80d306940e4850711c20b2c03441c98a4a069433d82e9009e0a9c61c84f5080207240fb81cd17f507de29281a50cf60cec174804f056229a20e6cd8d07e630820e4c52509ea069433d8d4d0675069e28f8554834b0ba464c804e82c32d0c39c415b892219246b1800082370e6c2f18afd0c6e18d403185cb0c3a16e408d411d871a143c0fc40e38696301a069c5bb0b7e007a01dc39b0bc62bf431b863500c6172c15c861d0b4600ea068c011034d01461748219009f014464b804f007a12440b281a5117a124429284f109c22f440bf88de812329540bf8c9d0e6e3a8c5c084f90a4e1702027c03d00a2066c0b284cf0122150406883b1009e14342878df31281034604885410a1a07244fb40919776024414a85a9120a1ce435a871f12da208c57a82eb12a10246649846080a3066c01e805101a6038c0b288bd09221384048850d11e502461d38a471b9a213c0bf88df057e231404880d081c7) (ReplayFast.packedGroup 6 0x2f9461a8667052230c20a4c2cf13d903c606580d5001203c408e81291291047616780ca81e303c4493895d09ae11f2078c46b01e2145c0b7892881e3143447f84d70a55032e01988af0066032c161888281970a1400340bb81aa032c07880070176143426b8969148e0e4c77489be819703c400380bb0066052434284690a1a135428b85290e721c7c17b8eef028a33740ab8f3302c218cc65e84bf09aa143423485170a521ce438f8ca308e218cc39d868905ee0e4c77489d10b6a032c08e80dc82c30e4c0e44149800e1a1407880d5064103c601980f11145047632e863b07fa062a078c007017600cc06a80090d0a219c44780f108ce22ba078c4d70a2e3bbc0a2850d0a521ce439d871f0d12318c45588af0c6616d4256865d06660ce431d8eef02ae337406e81871e0e224a05dc4d70066001c0788bbb0012035405d8129127103c60038bbb01e1041e286815501d503c607884690a1a14ac167894881e300cc06a80090a1a1d6429687390d6a223c5a8885a8177248c4f0888712b2145c0b740a7814e0a4c5c740a797223142019c0071dae001c1ad814902c203c405d84c3023a029c083803303260eb4154411d86ea02ea019c50f0a2e00cc0f0814502e236bc08e4149829225020b0c0d512da052626b80ba81e3381405d40eb8a2e058429640bb800e1a140038ed7029202ec05fc9490252289205dc0f1041e05240038395045e349c1c4850f0a2e14b439c86b503f2051c0fd80bf017604a4414811105d627dc0be83ad06c23d4c34e80e5042203aa117c007072a3ba416189208293083c00380f1001227941ca89290292349c4eb4149871a143428b852d0e721ad40fc814903f602fc3fb8111075a3d4c6e680e5000608461538608841f001c76b820e83ef04a448241e58942275a0e4cee9033503c60038ed7000e0e540e480f103ca349c28785170a5a1cdc3738129143e32bc4fb41e581e2072400383951a4e25044a281b7125903c60e48007072a03544828d2701aa25b406a896f01e2258a0e4c007072a0354004895f0a2e24a4287852d0e721ad408e814503ca0d440e441e58a4a355c0cd83af1b9a00cc0b880a70bdd072600489e90122275a0dbc63306720942095c50d00bd038e06a895080bf0ea428b805e812f145426687de800f038c4c98009000e025c071812b036e0e8457e85e303d601d40028f1a836f0bc426683a115fa18c42f18a0b1a6a0a32095c0e314260b3c095412d86a60aea095c0e3012e226a071c0e30256035404b89510752145c00381eb074206dc0e486f7193a084407282410a3e04b417841c98a2e14fc0e441b783d6149433d8ed31e0617a4004812d00ea0bc2096c399134104ae07180d50e821bfc4a880e3075200245c1898681c70b2c0718097001204ac45485170a662a3a095c7410dfe0ea45c1888e81c7025c06a82cb10cd025e003885f06e23bb40ab82af01ae3afc09580970605001e0718007001227740948a0a82370ebc4de40e3926a001e0db811b01c6145c00380e50752084464e86f70ada04b40048b8310d506de071812d0236143c28b800701ca0ea410886bf0d6a396405c856d059a2c74004888d16a2229a071c0d512a20354096811b036e0b2c071412d800e083c28b80e50752084464e86f701fe04b45c18c9d0e6e145c0e4c00919ee25fa096c3a9057e2e0c0cd411b800e0394004811b04f6145c1d48211193a1bdc096838505963d141a188528237001c13d851701ca0ea41088c9d0dee002407f811b025b2e0c4844007825a264c06a812d1e16072400381e51e323c5c23482b909290796003812d1135072649a812d839204b42b680d503c70b2c4a841df85a2253a096c12d0392001c0ef8009111e387c2fd855b1e1222ac2ea889283bf001c43a82cd115d04b60e480070259072648b82cb000e216a096c0d500122184071c12910c9017e1a18586800f001c50584d7000e15ac00480d50471001e0f2820f000e038c096805f030700244c3412d81c607240c1812903c60e1c09641c981c600244f284d703070e1c28783a90a2e0a5c6e6852d066605c439c86b503f205140ef40e39282145c67b81c907520c7a003c20f03ca038c0fb800700bf04a44d040078356083c07181e5030607dc17d850f0752145c0888b51098a135435986b5193a1be439c82bf059a323410884b50a5e017c23687190d361a9400341f7830600240fb897f098a13544c08d4d12f907de00489e503060b3426a84c5001227846a689e683070e1c28783a90a2e0a5c6e6852d066605c439c86b51bca07e2071c20f0306038c48884c509aa244c6a6890e81c7250410782df01c5060e0c181f6841f035411781b683cb130c06a800904d2130c107822f0a2e0794261820f045e097c1d4851707061f7a13dc0d51209083e26180d5036e145c0e4850f041d09a62b582399e1614b439c86b50acd0796287852d0e721ad40f2418384be0ea428b83831b9a0de40b88335030508be06a8905044b04a44b6420f845e14b20fbc009124e0b3448441e58fb20fba0e4c009125106de004895e8307038c2ee81b713fd050e54c816481db0abc0a18183062203b20a1c3bb061634440ab84130a0a050a06ac30901a904a65a886b50e72135c134826281eb18cc07a40d581aa04a43e5821903ca282a094c12901aa072450f89a10a2a)))) (q (q (ReplayFast.packedGroup 6 0x220c0dd825e811f11742a983fb0a16037423a808e812f148c0f680c519523174120403d81322eec04b803d0132004c0b282e90356044404d81ed0a46142c23880f10e7202fe101853108d602fa078c0f1050206ac35a871f165225047178ca281e71f8c0be894081370ed41c98ce71be6218c10b4099812e044404d82d50131026e04b809b007a004c0b287e3058a24d2078c14f0296250204dc09b063a004a06dc14f044d026e04b8c9302bd025e009809701361c1c009816510b6029e09488a88137025c0dd8012812f00f4009816503da025c04d8281014e036c594814b0d6e1ad439086f908aa282c50684d90a4205840ca81c681b7004c07e8944814f216c186889a8137004c0218097007a004c0b2889b115222ac1d380e107b61bf418e88a30dea06bc4574097807a004c0b285150fc6025c778812f1269025e44d88a9074e143404b403d807a026c45b801302ca04a4479409b8136004c1ea80068137001c2b18012807b004c02183090ba200f2027c2d111f500f60dd80f711c9004e01e896d002600f408e804f12be14340fb803d00260474027895f117a3b5c0cc818712dd00f6009803d023a233c0cd8aab12f60e2404d89210a1e052c71680ea81370474467819b1dae06644de858d139500f606d803d0026026c00980a70a2e0474027816113d21e2447a409b823a013c078812b023a038c28f86090aa6039407980c70032026c22683e70ecd04ae4f48a1f09c2032a078c50f023a150446c822d11e5036e01e8013023a013c49488b7075e145c1408e2f128215047a98097128a039449a8bbb0c11025e1c183d0807b004c01e80a71dae0474027809701b6059c0b089e881b7236447983830255025e0538161141900f6009811d009e00f406b80db01e2059c04b89e882cf004c06b851706f61bf437a8313012e287a078c0d7023a025c47a40db81ae3b5c506809787c2080201eced7023a025c06d89e5007a236206dc58d04cd025e06d88e4807b14342a04013802600f44ab4013807a004c4338bbb058a259a032c18f06a63c1a01ec01300ca00f45dd809905022eec07882d500463814523819b1242025c4de403d80262eec0328df71106216c01e889b02ce213a032c06500262eec11785e3100218c464980071dde05146a98a6303d6153c113817f097d019600981eb0bc6200411786311926001c6a98a631dde051403288ab02ff147c244407d800e213c454889b0a1a119411f4065844e22a201ec3af000e179416a88a910b613141168dcd111e05fc30388928027004c4b9806505aa00f400982e712ad0196009806512da00242f68cc90c6234d408d4065807a004c28a846b12da257c1cc84c508e61ce40f0871f120a084423788bc807b219c009c07d00ca00f40098239190e327439b8399144908e6457801380fa019401e823900ca0ebc1748013007a22a428684c51b9a05c40bf88930012149466484250c6a2d8c730861880fb01f412889d1138e11ac0cd851704be09a416a8007119e136463a89b5069e0d145ff4269833611ac28b850d0a5e1ce435a8b511242324c0cd800702fa233a0f8c1f1021d01f6128826900fa1434512407d948e289425c807d098a0b52134c251190e327439b846b0a623a8c16a800704050946441888f04a222ac16a851f000e213c454851709b20c4c065873910b61c7c0f582638a1611c42374251875e09444278d330a1a22a2128c0071926094212fc2d11379094642d822d115108e6643846b193a1cdc751422f99260022116c4c50195089e286839908e6131462f41df8596077a07bc0f7000d08466498006841f133c113856484172ec45dc8a7706b907ee09e816a83f30b5400341e186462d420e6c523039332a42444191802a2bca0c5cf0d16a226820b0cb1d01c6184a0adc473099a098a0a1c63d13e104be0ad816507060d043f184cf0a2a06440e6410185d21c1c0538491023a0582053c0a7025e01440c58ed713ba029c097814300a2257c5458aab0201062e5dd80a7025e01444ee80a7025e050c028892902ce257a0a1c12f0285061e26785150a5a1d0437f837b0abd060e3f18182825f3bc45dd812f014e1f8c54c8183926a1634482417d8a2a0c4c28686331bb2337a097cbbb1de2029c3f180a70a2a24d41c1819104be08fa053cbbb023a01a446c811d11ca047403484910a4a178c55588c5025e035c02684f109c2029a097c11d02b622f41d48097116d03ee07d812e82b70474384815a82c31494384867b06ba082c6b18b34803b00740b040978716143c04b416f8252271a0b0c35902b210c209bc34d026d052668e82e4823b2aac003411b898a0a32068c18901a102666f68098822b144457a41078986045207cc5ff067d03c61d4811a8027124400940e381f208b205dc19b135901460d58050809f0ba4027403d85d200f205bc0cd016d01961748064806707b423b400780662684003868500fb038c00380f1072602ec019850d000e3ba403e40f181c63b5c00340e38066060c0948033122d032e1c5810680fb01f44bd40bb81c600ce00380bb019600cc16083931dd2271a065c0071776035405d896d0066145c0654033806602ec45440cb928205bc51240bb800e1a1405d850d0066035400480cb01e201347778145029204744b9851709ae18cc67b87390e3e318c25f84eb1872) (q (ReplayFast.packedGroup 6 0xc4af8003000e0474008803b0006004c0038207130e0e3408e88d90a1e03ac0a689e4800f00840038b39002500ee001802b1251008601580030026223c49489dd0ada08644af401189c62362003c003111e27b4235802b050224a44f2800711b21364298852b0e72261c38f82d5199218c408a4007800627b44f2888f0026001c01e8023098a11cc16889dd00a2275c12383d512bd000e00882030005004600184cd0079000e00180110076004c02f850f00422ca435b86b50dc61be439c852d0a26018c2d9841d096a05c43188081072a2d24338816d0b9a17a402a82d281031dbc4b3406381a2258a010c03b0006047400988bd0202008447a405f8056017c0094003802200ec28b811d0222004c15380630a1e0e2c075852d029605440a387390f22069c35a8f531b9a000c1f740638026081c28b81e7023a00ac45b892d122e0b6419b8ddf0f9e0eb40ba838909f61b04361836b06561ba413c8935062e0ecc765404389e22ee2008c0430076004c1c5850f023a018c0408b2902961ad407587390a5a00446898224802300440b64081823a23cc47a80cb1a2622f2021c02b0076010c49a807d872a349a02fc0d11209010e01589410502004c10389170712017c0088904807700ec03e8043007a0b5404080cf0d6a1be425a809911bd0206015825280870e0c01582810a2a010c1d2853c80fb00ec1df802b050201f416a82f11e56094c06786b50e7214b428b81e30eb101f601d83bf0056149403e816900c6250445b814f03060d0410540638fc6018a03ec02b0502145429687390d6a00ec0098007073e09f42f6807d19360fba03ec0070ade00ac14085150a5a1d0437f8013189e174c29f8904807700ac040807d007a0b540478bbb01aa1ad439c8531007602fc05340d5810201f401e82d5011e2eec01580cf128222dc4968917007614c439c86e10651023e01589351136264c06a8f1880fb00ac1408515008614b439b87390e76327435a868914aa159c079807d000e03d41ea896c810300ac1408013010200f404786b50e7214b428b80d5177602fc455819f10cd00ee01d885a81ab004c10c8f0a811f020416a802b0ace2eec04780cf85aa00f401582811652062c427408f805615dc42d408180560a0400984910a2a14b439c86b50ace03cc028807d916e018e0ad88f280a30e540038cc90bda3ca40188dbf086e18e2021c02b125a056c4fb402b9de2010c0288063002600ac126807d01020b2c4c340818056010c031805106dd01f6031804300a2223a03dc2d113d900ae031804300a2004c44789ed00560b3c4c340638026018c04083a10086018c57e8631002601f403d84bf01f625ba03dc01301b62a644b640639de2023c021806300fa026c009805100f5026e4b982d110cd01ee0cf807a811f018c02184bf02fa023a04cc0510542224a047ca2505a222a203ec08f03d201f2047c0630086004c03e858d010212fa03ec063077e149433d80430a2e0d041c18f450dfa1bd418983a90b1a01440d58a25143e080c2b783d9033201f2040c1eb0bf6023a03dc52107760e840f583db0ede03e42a9850b04ae067403d8e6901ba11d4229857d1015018e0408bbb0102018c08880130742178c57e8631013211a450285fb089629a41ef8a0b023612fa04cc043010206ac4708013049a264c29887390dc202644f883291415026602181ab010223841a283a115fa18c4298873b0d12198431d8013049a264c00983b70a621cec35887390dc20e240218eef028a0bcc0e182d706610206031811100260264040846b08d2286c54381a5097e035402140818102004c0888043005606ac04d84bf042a033c45c896312a214c439c86e1065225b2067c0431be2010c0f587370e72327438f87cf0a3e098c4fb409b8086133c298873b0d62026c0bc8483019e289204dc17d13ed020608880f1097e08540218051002600ac026809b12e6138c28b80808137044407884bf042a004c015809b059e254204dc51700860144009802b009a026a040c0810a6103c602180cf01ab05f451240cf802600ac06782cf1341033e0be80428133018c509846b0aa1018e03181e91776226a031cef10132004c457846711462a1c03181a51155026677880990086226c4498337019e22ac10a824b10cd033e02184cf02f214c439d86b10ac1026604c8ef1113622ac067821510cd033e04c804300a2226c16a88ab009a145c0218013013737c4040c737193a020204cc0430356004c04c80631dae033c4b340998086133c298873b0d621cdc64e8051002605dc4ea80e500c6035c0de8201009a051410785690381018e021817d1151010e1088043002600ac462806305962392040cbbb07660d3c124826d04de083417183670c8633643d880d3087a0adc2e3844a80c7010c1088013005623145dd82cf11f5014e13e83b71a12018c13e83b71a12336c12a805301020a72021cef10085023e28f8e230216023a021c211109d00f6003811d05a9004e04c80fd008600f400989cb012f058404b4099813203f407b409981e200f4009809902220b5406a88ce813300f404d809881e303c407ec013063a010a07bc03d002605943f1817d123503c601e8013092211fc01e801302ca22c40ad88ca813704744674099807a07e44224043802600f40b289d1008605bc49040438086) (ReplayFast.packedGroup 6 0x37401980e100260b1408580fd028e02140b2410b80be04e405d8085810a1f0a07ec3a50bca0e7c085822901fa05440798085846a0214048410b874a17943e1829f01e602e40d840fd85b20cdc1c58837168a062a070c06900260b2c07e403380660204165801280670c6c3188033025e051c0ba8eef00be051409c868b19820382019c033012103b65dd80dc818b03745dd80c481bf0b0404040c581de03140bf818303563032062c0c501de057c0c180130022017c0318383075a048c1e0801109ee13f437c805f0e3e018c121808e818b19d406e40bd868a27b201ec05f0079027604e8df8816f09dc760826c812f27b40a5819e80eb0b2416889b6806700cc1ed80330376022401185e304ae112a030c5df0b5e015a019c0cf017a03141c880330ede043413e8197033a02dc2f580188067031405e83b500f601440f68097199217b4794854900ea18042c28a69053e13d406f80cd00c200cc10d40c58112025c01140bb81760b1408e40bd811201ec02881ed01da02f4096816d0c9a03e423880c516a103b603d805103da03b4096816d0716052c32681f5025603e2076c089059e03b201dc14d007503b602880ed012e042a076c38d00f607b404b89ed0296193407681f5025711c4062c6b70e420bba044c0ef002101ee077817e80a31f2c6d1805109d2022403d8f2106da2bf2044c023002101ee0f68f2300a2128c6d1807b1e420ddc1b687cb00a213a454b818d0a42130423a845d0bee030402b8585053a013203dcf2b1b4607b43118cb30189014602885210a6d01463e58da3011201ec0288f2b0079014654b812b00a20082095c7cb1b4601ec0674051874e0e1c04487cb1b46060c1e086f90d6a0b140958b5100a104261628020811302240c68f230212076a044cf23050e027c044403d823a03dc0b0842b0079031606281cc834f17a410e41a586963a720d0cbd316ba06b45de419b894e36c202cc059143906263928cab0ce102fe4998059128502c61c38a8a80b3016451280b1070e02fc54588fa816302fc24c89ed099211cc3db80b107360e1c4ff834d038a0afc11989a8816302fc24c89ed0f6e27fc05889d0817f25cc0c480dd12e6289408888fb033606640b8817907721fa202cc0bf13da01644a440bf89220ba477880be833f27b40a7893e833722bc06e8e971292274475882bf1351050e0a18a0c83330e1c62d4025869600920cac103002103f610c80fc8317052c667818a80db146c6a2806d08c5005600a8d871a89063e0f681f081b303641bf837300aa173414e8a3681f70b2416080fa83170b640a5848c830f126401e4183802605fc1a1806282ff017c0084003800624f2077c00301dd040e001810282fb000c6d04175800629ca0b7c003117505b600188c282cf000c4bb4165800626ca0b0c00313dd057e00189fc82bb000c477415b800627d20abc003138505460018902828f000c4b041398006256a097c00312c904b600189828257000c44541298006235a08ec00313b1046e00188f88217000c47b4107800622d2080c003131103f6001894c81f7000c4d240f98006267207bc003126103d6001892481e7000c48e40f1800626e2076c003144103ae001897081bb000c51540a18a3205dc2658abf0142193c58540db837e2ad41b68863011103561198397198a0af470540d180e20ffa065cd67140502fe00180ef01960b3405f40cb81a23b3406540d19d9a27b2067c003128d02fe55580be819728a45128499129102fe4c389a31342126448b40a7801212fc757807b992601ea04dc0031431026611581070132107c20d8c6e8133109c723407b80062aa4008404d809a01a6001898e809b000c44b8871057e21fa013c00313990026659800900d2013404c80690556026c013807a8137009c447409993ba009e013800900d201366f9815702ba0ecc33b8dd307921cfc29d402780d23b3401340358c5617e43224027809a009c0348009093a026c18c851906860e0c4ff832b1e8a27dc37d8633006a1a244f985b5091d01360138069001212744b389f1036e282a013c02719ba01340048491030a0d4c06e80950bc2361426d812c804f0024013810b078501a6031806909220246001821280d3384c034408f8006288a040c003134d01be1248c4c80d30024076800300222aa40018011001207ac1ce897118261f0c2028319046e032402989fc8013002465989af00d232cc004806f111e04e46598e1312be297c360872b03ca2792037c00900de0b1465989dc80df32cc004888e8057000c0154069801232cc031c00313d5017e001806e80a3000c452403d8006281a01dc00313c500ae2488a6b0425008e0018c1280130c24004401380062842004c0090026008600189ce8027004c004cecd0011004600188ac8013002401080231dde055c1d08205092207ac008402380060efc609887e80430024162849a8027002400182c5115900260098ce71be6055c24881eb177600440018a231c260022009c003092207ac1d08a11040a3bbc0ab82ab00062844008c51b0a1607541f14009800627f40db8970800f000c50782c91371000e00982190006002403480131dc6149408e803d0a2a008c003850f026e109432484051c0a000405c852d0342050a003c00300d200f4004802b0026241409b80911259000e003801301a2))) (q (q (ReplayFast.packedGroup 6 0x12c099400789da0032001c17f00c6001c08d808f0256001c0bf8003029e00440b48f2b05e2132c0214011815e000a003c0070021000e0bf801d0022060c0038085019e000c009817d00ae25b40b780910271015e2ed83f103e9007600980110bc60b1400e4053807a227a028c02f010d01360268c10809f1814614404d96ae057c60c404996a6058c607403d8aea15e4225403390863bcc22b80f48047008c0198b5302da2d6a019c151182a05d4028403182ca2d5a011c05116ad00860248021182a055460e402182da0584607401f95120a2a00eced3003e00840118675002603ac03d86030066004400e8eef1e6607ac0408063007a16342d882f1027a1932011c01f01ba008c008401f90020e840f5801f0c0600cc66e80c900421f0c2c28052803f1ee40108801074207ac2fe83b30252189c01880e90f3a007a024cc19182205746124039826204cc03980c70a3607bc65d400d807a2314555800d11ca213c02780390ce6046a01ec03d119e046c02488fb020e03f2024c00d059a239201ec00d057e239201cc1a9023500d6226876b1a6204ca006cedd0235001e0068007018a009e06e8023859e0202006c00706b60444006802300420ecc64f805e80471664003400d800e031406f4007804e00340118111009a001c0848603022204bc07880e700660e7c2f28ca506a6060c5368b988047004c01e82d101ba0b2c0068ca5030a020413e83c3073e1794092400d8222003427684eb0012033c00684ed022205fc031800d09da0444275800900460bc40138039006a0b4406e849912da298418c815a807304440bf80bb006a0b14079849902ad00d60c380f68047044400684eb001213b40628023005716640c540238222040c06e813f059e03e448b817f093204b2006c00d00460314088817f005600e406e80fb059e0ecc09680f906b6327c48b842b020200d40c98db8807300342cc8603004600ca01ac24901f500ae2778023801a04741ad800c8013002425f400d80ae008c274802b006a00740138039001a01a201cca0300ee146c2fd845c806b00d402b802309d200ac01c83590092211c13881431b6a0c946f34051984a026c608404981da396c1388049023e04640cf80510892105a024cb5b16aa05845ab4035804613a401583530072015c011801d0056009c01a804900d2008c0158057006a009c024800d8222280c0068dbb032d01262de8353049209b40248ead047901260248db4806b16e41a9811109d20074013806700d200d41aa8249039636fc13683050a9a1b6a034c1111b6a2a3450140678222120409b80d5049e032a02bc02b00ce0d6402b8069011a08cc526823b016d019e0158023003a044427482f100ce068c034c35304923cec132859f0b3a0882033c06905a2019a034c9ed024612642818a0880cf0b2403a89ab0932059a02bc02309d2068a01cc27504ee211c0a340238072008a028cb9b02ca2e8201cc603005604440c18b0306a600ca015c02b00a204440c1849103ae073c0e981ab17962ec401e8135060e01e40348643095619045fe802300ce015c0c08c050d4e1aac68186d71af62fbc12d8be1007239e2034c09f012a04440a9832d009a001c12d839f0bca1ebc14e403d803a00f4168806880a313bc015c02b09d2025428d8d451b0e118a015c4e9012a075c0e7802700563b340828259034500d60378153006a1de2015c11114c6063c08780b500563b3428d81110b2e0f4c670402b8222043c05a8d6706da3b342cb829b04b6146c1de832d0eb60cbc22e4027804e06bc0158ea70a3a086427481d1076a050a013c02700563a9c10c81b10cf201420d8c53b005506be01580271a723a9c10c805180a2050e324827f00020b140a14027804e044402882f1004e00ac75384910345059e49982c91231009e10c83d505ce125a003c027000d00ae0b380c50222324c01582f11e56017a0b3c21901020b0401040fb81ba03ec16781668347044417886490002050c168863d13fd067e5bf816517090676550844b085a35120cbc5e70895063628c8177193a1c9c4ea849f01ca088a0c5c11100bd021e20080868137108404d41758836026a0b6c4190135059620a809a82c7103c04d4161881a026a0afc40901350576203809a82ab100c04d4151884e026a06ac35901a903f615580fc80c3147c030414b824e0b7200ec111014d005e00b801c827707ac09d4041840201043b141479cb603d2095c603006504a613e839107660e02091c58b1265020e041809a81df03bc08ec6770799026604c84470135016602c8a08821b002c00787e70345042e2bf8d30820f146c76840f5888603b62ac809a815f180c057803281c316dc582409b81c2281476e809a81c303b407082c7137d03b607a809a81c3038407682cd143503864cc810701363ab407041079146081c4cc40fd9d5a178c51b86731a02146c0e440159542114400a88c081b7357428d81eb0b4a036c0b140f59d9a286a076c09b0ce60a3a070c2d1143500ee57f84e48007000c083812902aa0572001c003007603d2037c3b700dd031664980ef1866017e067815f0022017c031842b011d024628881fe806700cc034811a810b021408e838701e902161c1838b01ed01a606e8089163a178c225804b177602442a28cab1b2a0c6c2de8de700d100ce04480ed018a) (ReplayFast.packedGroup 6 0x27c44ee806502b2069200bc5ed08a2112c1f3800519920e7c05a808f003a0fe40278501002e05ca031ca3300d6003200cc063003100f603d803c800f001c06a406f800e381a036c007032101ae041801880cf02540364061812a077c00c405f800e04fa02ec2c50031016e6da801880b3044c00c405794060062029c007151901465168018809f0254254404b800e35da023c0070159011604a8a12808702544e84041812a289201fc09513fd00de04a89ec805b02544a4402985a20062013c2c90031008600c80950b1d006600c802a803b01ec231845f008603a200cc029000e025401083bf0032007405d81210b2d007600c801d005a07ac32684a7156a11d4003801d0012095c7998e07004d00b6010802d00710066004800d012a001c03e88ab006e00640108473098622bc16680dd10ea1acc5838c9310b500de01b80398012003201bc0070432000c03e88ab004200dc0b8817905da295c5b98854806f001c00180210332216a010c013004100d603d83d2805f0254017400b83de002a019c6250aad00c60038058805b001c433885b006e22a2013c07d016e03d42ce844b01ea01840134029800e22a2010c007113500660038866802b012c17040118a3205dc269814d0a2202841af80211912193c0704007802201ec0498015015e00d40638007085a0fdc22581a7001711e4065400780f600440578029026203fc0498035018e019c00a80b7005a0f9400385f70be6030408b8148800f01ec00880af006a019c04980c7005204c407f80b7005a1124003803907be00642618ef1002a002c04480cb08e2011c0d08611006100b622584430cce22842e382e501a500a602f8010803300645ab80a90021006603f8039179e006401f81b317fd006600c802916b200b403f800b176e0be40194007800e004200cc019007f002c0064019836a308c03f8133035a30645db801100ba0444043868f1a0600fc00c8449064a304402b8be2807f004417482fd05f22f8c21782310ae615c4645843918d500de1d48b72802300ac00580108063284c4a4825d1449008e00e802a801f003c01f80408043091408a401d801213ca00ac1ef006e031c06c401380f60322005c02b001301e4004809501b6037c05b4009802601e400480810062008c03d800b158e0544519401380f200240408acd006201dc0114009839e029400e80a7012201e404080090042004c02283c70216396c05a80b7002a01ac73b86a0804301e4040805300a1004e03c802100f20204052809100e2361c04f801d014e0214047844d009e35da004cd2d1b2e01d4688836d011a0314004805b0296004c226405b80ea013e0628120803b0d6c1e6835b00b601e4046809500de01cc00e81cf0091007604a808d00b601e41ad806f00e60a1400e804f1a61007604a808d00b601e41ad806f00e6007401840739cb636ac42383c704e501be02d808500e60a1403c808d012a00bc0e78d7300de034422685a707c501be02d807900dd00be01780df004501de03d800a80e70d6c07740699de212fa026c5951b7d011e09e845b1a9e011c226404980d200c605a80b7009230940188cf2805f00bc026406f804201a60488053016d016e037806880b30234004401580d6114400a80cd04b2359a024c04902c6054460e400b81c6142c392800f0016066a028c07b0bae02da027cd6b016d01265ad816116a900be024815502ea2d52008c01109e500660548133009e0064039802f00a218445ab405180f200347778097169d00be017809d1556001411e4033826205a40b5813d1f123ac4019402f80a204cc017804f80f2035a017c133017201e4039800d003201f401780eb13da3bbc0448aab017e016405e8511071626a40fe829105e900be076813102221844307807717c6013c612802f04c2116402d805d17e10146098807900e6003400c807d0222014405980ed0c222f8c027802f08b2017460c40ed9dde025a059c0eb011202ca075c131022218445f1804f005e116402e8bc4816727b4319805880a318c44008168805f00bc73c86c900a101de0dc8bfe80e701dc67c4019815201f403c800701d6068408680a90262001c07581a100e604cc0598ad10032050406540eb80f202a409980d781ae05a2073c44b094e038e22880cb009636542a5854709260f7206fc5a1004d036e2ce80268007036c0014007800e000a06ec18d000503560ce8002807300e400140cf854a000a00ac0150005032e613800280db01b400140c984d6000a062c3d7000502ee14c8002816f05ec00140b59a8a000a057c5370005026e54e8002812b3b3400140918352000a047c8c10005023675780028113216400140858a6a000a040c4e9000501f6273800280f7146c001407989da000a03bc673000501d628e800280df19dc00140698a76000a033c5390005015e598870500a10046001805700062a74226845100221c9202fc43b086a000c22681271a8900162f48004807b07ec285402b9a3e000a013c03d0b85000e0018088802301140084003804e000c01580630007009c0888002804f009c088819500fa19ea013c111032a19ec013805e80c70e4c013811107960ec40d4812b0329009e031813b004d018e64986750cee03ea013c6770cea009a02bc51b01c61422021cd1d07f235ba00ecd9f03b1004e02281888023)) (q (ReplayFast.packedGroup 4 0x1400089670432009c4de4005808a0d1c0038037000a0102003c04103322dcc0b883a50042009401f400586ca2dca000c005000e00240058eef006228c4543817709a612440f58209028a0034065803d08e204f40198edf018603745ea800107f21abc32781dd179900366b6801b07f202d2005c09b00d1002600280310019001e0028031001a001c002c009000a004c014893480130014004800d006200b2004c005005a0064003809b00d200ec02240078356001c007804700de01c405a400784ae00ba002c01703e60014011802b0c2a0024003802f00920ff4253801d14662b1c00a8050800f01b4228810b0899001600b801303e60014015843b087e10d422680b50146012a002c007041207cc002806700a6016a002c091000e19a42e68005002200ac03e8433016a02dc14482b301d201540058035070100460488007000a007c05b808f14d20fdc02f81a70016022c1f38099001200340088a0b13420b34020401f81d2002c00f844308b2015a00fc3e70892022c02c400783e6001c01540178122033c00b8120803b02d4015802f00b2112403180e6802f005c006809b00be00440588a0a802f17b422880cd1992005c072808d0012017c055801f009a007200fc51900ba007c1a1821f005200fc01b81370085007650583cf0932) (ReplayFast.packedGroup 1 0xac01c8013000a000400180051269000e014802c8003001c000800319260182003c0030002259a002c0050052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25296 : (runProg 6 (evenMask 217) (s25296,get4 s25296 0) p25296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h84 h88 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s25296 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4474,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z719 u80 80) u110 110),(R Z5710 u106 106),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1818,(R (R Z7437 u16 16) u80 80),Z1818,Z1818⟩,(R Z2835 u127 127)⟩,⟨⟨Z148,Z4822,Z148,Z148⟩,⟨(R u93 Z1077 93),Z6162,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2152,(R Z7797 u104 104),Z2152,Z2152⟩,Z3320⟩,⟨⟨Z340,(R Z5066 u106 106),Z340,Z340⟩,⟨Z1354,Z6438,Z1354,Z1354⟩,(R u45 Z2305 45),Z3620⟩,⟨⟨Z536,Z5437,Z536,Z536⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2555 113),Z4062⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4587 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5843 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1834,Z1834⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z182,Z4864,Z182,Z182⟩,⟨(R Z1145 u88 88),Z6242,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2212,Z3388⟩,⟨⟨Z366,(R (R Z5114 u63 63) u127 127),Z366,Z366⟩,⟨Z1400,(R Z6566 u64 64),Z1400,Z1400⟩,(R u109 Z2421 109),Z3710⟩,⟨⟨Z559,(R (R (R Z5493 u63 63) u106 106) u127 127),Z559,Z559⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z7076 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2604 113),Z4142⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4720 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z957 u20 20),Z6002,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1866 u104 104),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3041⟩,⟨⟨(R Z269 u38 38),Z4956,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1204 24),(R (R Z6311 u16 16) u80 80),(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2241,Z3463⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,Z6690,Z1425,Z1425⟩,(R u49 Z2493 49),Z3764⟩,⟨⟨(R Z587 u16 16),(R Z5566 u106 106),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7200 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u84 Z2673 84),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4771,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1024 84),Z6078,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z7734,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u102 Z293 102),(R Z5005 u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1292 93),Z6350,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2260,Z3564⟩,⟨⟨Z499,Z5253,Z499,Z499⟩,⟨(R u29 Z1471 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2521 113),Z3868⟩,⟨⟨(R Z616 u80 80),Z5613,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1735 u38 38),(R (R Z7400 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2773,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4511 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z724,(R Z5734 u106 106),Z724,Z724⟩,⟨Z1822,(R (R Z7441 u16 16) u80 80),Z1822,Z1822⟩,(R u24 Z2847 24)⟩,⟨⟨(R Z165 u20 20),(R Z4831 u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1091,Z6178,Z1091,Z1091⟩,⟨Z2159,(R (R Z7802 u64 64) u104 104),Z2159,Z2159⟩,Z3333⟩,⟨⟨(R u103 Z344 103),Z5089,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1362,(R Z6502 u104 104),Z1362,Z1362⟩,(R u109 Z2324 109),Z3639⟩,⟨⟨Z543,Z5449,Z543,Z543⟩,⟨(R u29 Z1505 29),(R (R Z6943 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2575,Z4082⟩⟩,⟨⟨⟨Z35,(R (R (R Z4669 u63 63) u106 106) u127 127),Z35,Z35⟩,⟨Z883,(R (R Z5859 u63 63) u127 127),Z883,Z883⟩,⟨Z1838,(R (R (R Z7464 u16 16) u80 80) u104 104),Z1838,Z1838⟩,(R u113 Z2933 113)⟩,⟨⟨(R u84 Z186 84),(R (R (R Z4888 u63 63) u106 106) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u24 Z1154 24),(R Z6262 u104 104),(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2222,Z3427⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5126 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1408,Z6586,Z1408,Z1408⟩,(R Z2456 u64 64),Z3718⟩,⟨⟨Z563,(R (R Z5505 u63 63) u127 127),Z563,Z563⟩,⟨(R u29 Z1556 29),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2614 113),Z4170⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z967 84),(R Z6026 u64 64),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u102 Z1969 102),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z281,Z4969,Z281,Z281⟩,⟨(R u24 Z1211 24),(R (R Z6322 u16 16) u80 80),(R u24 Z1211 24),(R u24 Z1211 24)⟩,(R u60 Z2245 60),Z3489⟩,⟨⟨Z466,(R (R Z5189 u63 63) u127 127),Z466,Z466⟩,⟨Z1440,(R (R Z6716 u16 16) u80 80),Z1440,Z1440⟩,(R u113 Z2507 113),Z3800⟩,⟨⟨Z594,Z5573,Z594,Z594⟩,⟨(R Z1655 u80 80),(R (R Z7294 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2720 113),Z4326⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1031 84),(R Z6098 u64 64),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2048,(R Z7742 u104 104),Z2048,Z2048⟩,(R u126 Z3199 126)⟩,⟨⟨Z321,Z5017,Z321,Z321⟩,⟨Z1307,Z6374,Z1307,Z1307⟩,Z2275,Z3575⟩,⟨⟨(R Z508 u106 106),(R (R Z5276 u63 63) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1476 29),Z6842,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2526 49),Z3990⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5642 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1762 u106 106),(R (R Z7408 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u126 (R u102 Z2777 102) 126),Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R (R Z5746 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1826,(R (R (R Z7445 u16 16) u80 80) u104 104),Z1826,Z1826⟩,(R u24 Z2856 24)⟩,⟨⟨(R u84 Z173 84),Z4839,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u24 Z1108 24),Z6198,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2189,Z3353⟩,⟨⟨Z353,(R Z5095 u106 106),Z353,Z353⟩,⟨Z1370,(R Z6530 u64 64),Z1370,Z1370⟩,(R u45 Z2336 45),Z3645⟩,⟨⟨Z547,Z5460,Z547,Z547⟩,⟨(R u93 Z1528 93),Z7017,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2579 49),(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4690 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z907 u20 20),Z5962,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1848,(R (R Z7469 u16 16) u80 80),Z1848,Z1848⟩,Z2946⟩,⟨⟨(R u1 Z195 1),Z4907,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,Z6282,Z1193,Z1193⟩,Z2230,Z3434⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5143,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1412,(R Z6602 u104 104),Z1412,Z1412⟩,(R (R Z2460 u16 16) u64 64),Z3735⟩,⟨⟨Z569,Z5522,Z569,Z569⟩,⟨(R u93 Z1580 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2628,Z4198⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z971 84),(R (R Z6042 u16 16) u80 80),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z7547,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,(R u60 Z3060 60)⟩,⟨⟨Z285,Z4979,Z285,Z285⟩,⟨(R u24 Z1221 24),(R (R Z6330 u16 16) u80 80),(R u24 Z1221 24),(R u24 Z1221 24)⟩,Z2251,Z3498⟩,⟨⟨Z476,(R (R Z5221 u63 63) u127 127),Z476,Z476⟩,⟨Z1445,(R (R Z6782 u16 16) u80 80),Z1445,Z1445⟩,(R u113 Z2512 113),Z3825⟩,⟨⟨Z601,(R (R Z5583 u63 63) u127 127),Z601,Z601⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7300 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2758 u38 38) u62 62),Z4354⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4808,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z6118,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2083,Z7749,Z2083,Z2083⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨Z329,(R Z5038 u106 106),Z329,Z329⟩,⟨Z1328,Z6394,Z1328,Z1328⟩,(R (R Z2291 u106 106) u124 124),Z3593⟩,⟨⟨Z512,(R (R Z5306 u63 63) u127 127),Z512,Z512⟩,⟨(R u93 Z1486 93),(R Z6857 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2531 49),Z4002⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5662 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1788 u39 39),(R (R Z7414 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2810 u39 39),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4550 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),(R (R Z5782 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1830,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1830,Z1830⟩,Z2871⟩,⟨⟨(R u84 Z177 84),Z4855,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1140,Z6218,Z1140,Z1140⟩,Z2199,Z3375⟩,⟨⟨(R u24 Z359 24),Z5104,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1383,Z6546,Z1383,Z1383⟩,(R u45 Z2395 45),Z3689⟩,⟨⟨Z554,(R (R Z5472 u63 63) u127 127),Z554,Z554⟩,⟨(R u93 Z1532 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2590 49),Z4122⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4707 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z923 84),Z5986,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1858,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1858,Z1858⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z247,(R Z4930 u106 106),Z247,Z247⟩,⟨(R Z1197 u88 88),(R (R Z6298 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2237,Z3456⟩,⟨⟨(R u65 Z434 65),(R (R Z5156 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1417 60),(R Z6622 u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R (R Z2485 u80 80) u104 104) u110 110),Z3759⟩,⟨⟨Z579,Z5537,Z579,Z579⟩,⟨(R u93 Z1591 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u84 Z2661 84),(R Z4226 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1017 84),Z6062,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u103 Z2022 103),Z7691,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u102 Z289 102),(R (R Z4990 u63 63) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u29 Z1255 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2255,Z3506⟩,⟨⟨Z488,Z5237,Z488,Z488⟩,⟨(R u84 Z1453 84),(R (R Z6786 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u113 Z2516 113),Z3860⟩,⟨⟨(R Z612 u80 80),Z5603,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u126 (R u102 Z2768 102) 126),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z6142,Z1042,Z1042⟩,⟨(R u109 Z2128 109),Z7757,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3310⟩,⟨⟨(R u103 Z333 103),(R (R Z5050 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1347,(R Z6418 u104 104),Z1347,Z1347⟩,(R u45 Z2298 45),Z3615⟩,⟨⟨Z522,Z5427,Z522,Z522⟩,⟨(R u93 Z1491 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2551 113),Z4036⟩,⟨⟨(R Z694 u16 16),Z5693,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u103 Z1798 103),(R (R Z7421 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2820,(R (R Z4466 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4494,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z720 u80 80) u110 110),Z5712,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1819,(R (R Z7438 u16 16) u80 80),Z1819,Z1819⟩,Z2840⟩,⟨⟨Z159,(R (R Z4825 u63 63) u127 127),Z159,Z159⟩,⟨(R u93 Z1082 93),(R Z6166 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2156,(R Z7798 u104 104),Z2156,Z2156⟩,Z3321⟩,⟨⟨(R u103 Z341 103),Z5068,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1355,Z6442,Z1355,Z1355⟩,(R u45 Z2312 45),Z3632⟩,⟨⟨Z539,Z5438,Z539,Z539⟩,⟨(R u29 Z1501 29),(R (R Z6939 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2556 113),Z4066⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4588 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1835,(R (R (R Z7461 u16 16) u80 80) u104 104),Z1835,Z1835⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 Z183 84),(R (R Z4867 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1146,Z6251,Z1146,Z1146⟩,Z2217,Z3408⟩,⟨⟨(R u24 Z369 24),Z5117,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1402,(R Z6570 u104 104),Z1402,Z1402⟩,(R u109 (R u103 Z2423 103) 109),Z3712⟩,⟨⟨Z560,(R (R Z5498 u63 63) u127 127),Z560,Z560⟩,⟨Z1553,(R (R Z7078 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2605 113),Z4146⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z6006,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1867 u104 104),(R (R Z7484 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3045⟩,⟨⟨(R Z270 u38 38),Z4961,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1205 24),(R (R Z6314 u16 16) u80 80),(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z2242,Z3465⟩,⟨⟨Z455,Z5179,Z455,Z455⟩,⟨(R u60 Z1426 60),Z6694,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u49 Z2495 49),Z3793⟩,⟨⟨(R Z588 u16 16),(R Z5567 u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1639,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1639,Z1639⟩,(R Z2675 u124 124),Z4314⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4774,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1025 84),Z6086,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z7735,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z294,Z5007,Z294,Z294⟩,⟨(R u93 Z1293 93),Z6358,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u60 Z2261 60),Z3566⟩,⟨⟨Z502,(R (R Z5257 u63 63) u127 127),Z502,Z502⟩,⟨(R u29 Z1472 29),Z6839,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2523 49),Z3875⟩,⟨⟨(R Z617 u80 80),(R Z5633 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1736,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1736,Z1736⟩,(R u126 (R u102 Z2774 102) 126),(R Z4394 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4512 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z745 u16 16),(R (R (R Z5737 u63 63) u106 106) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1823,(R (R Z7442 u16 16) u80 80),Z1823,Z1823⟩,(R u24 Z2850 24)⟩,⟨⟨(R Z166 u20 20),Z4833,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1095,Z6182,Z1095,Z1095⟩,⟨Z2160,(R Z7805 u104 104),Z2160,Z2160⟩,Z3339⟩,⟨⟨(R u103 Z345 103),Z5090,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1365,Z6506,Z1365,Z1365⟩,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z3641⟩,⟨⟨Z544,(R (R Z5453 u63 63) u127 127),Z544,Z544⟩,⟨(R u29 Z1506 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2576 49),(R Z4095 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4670 u63 63) u106 106) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z904 u20 20),(R (R Z5865 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1840,(R (R (R Z7466 u16 16) u80 80) u104 104),Z1840,Z1840⟩,(R u113 Z2934 113)⟩,⟨⟨(R u84 Z187 84),(R (R Z4893 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u24 Z1155 24),Z6266,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2223,Z3428⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5131 u106 106),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1409,Z6590,Z1409,Z1409⟩,(R Z2457 u16 16),Z3719⟩,⟨⟨Z565,Z5510,Z565,Z565⟩,⟨(R u29 Z1564 29),(R (R Z7173 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2615 113),(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4744 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z968 84),Z6030,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z7522,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u102 Z282 102),(R Z4972 u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1215 24),(R (R Z6323 u16 16) u80 80),(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z2246,Z3491⟩,⟨⟨Z471,Z5208,Z471,Z471⟩,⟨(R u84 Z1441 84),Z6729,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u113 Z2508 113),Z3813⟩,⟨⟨Z595,(R (R Z5576 u63 63) u127 127),Z595,Z595⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7296 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R Z2731 u101 101) u125 125),Z4330⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1035 84),Z6106,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2050,(R Z7745 u104 104),Z2050,Z2050⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨(R Z323 u39 39),(R (R Z5020 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1321,Z6378,Z1321,Z1321⟩,Z2277,Z3579⟩,⟨⟨(R Z509 u106 106),(R Z5292 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1483 29),(R Z6848 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2528 49),Z3991⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5646 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1765,(R (R Z7409 u16 16) u80 80),Z1765,Z1765⟩,(R u102 Z2779 102),(R (R Z4418 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4536,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z771 u80 80),(R (R Z5749 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1827,(R (R Z7446 u16 16) u80 80),Z1827,Z1827⟩,(R u24 Z2859 24)⟩,⟨⟨Z174,(R (R Z4848 u63 63) u127 127),Z174,Z174⟩,⟨(R u24 Z1111 24),(R Z6202 u104 104),(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2191,Z3357⟩,⟨⟨Z354,Z5096,Z354,Z354⟩,⟨Z1375,Z6534,Z1375,Z1375⟩,Z2382,Z3649⟩,⟨⟨Z548,(R (R Z5463 u63 63) u127 127),Z548,Z548⟩,⟨(R u93 Z1529 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2587 49),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4691 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z920 84),(R (R Z5970 u16 16) u80 80),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1852,(R (R Z7470 u16 16) u80 80),Z1852,Z1852⟩,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z221 65),Z4911,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1194,(R Z6290 u64 64),Z1194,Z1194⟩,Z2232,Z3451⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5144,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1413,(R Z6606 u104 104),Z1413,Z1413⟩,(R (R Z2461 u16 16) u64 64),Z3739⟩,⟨⟨Z573,Z5527,Z573,Z573⟩,⟨(R u93 Z1581 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u60 Z2633 60),Z4202⟩⟩,⟨⟨⟨Z87,Z4755,Z87,Z87⟩,⟨Z979,Z6046,Z979,Z979⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z7590,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u102 Z286 102),Z4980,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 (R Z1224 u20 20) 24),(R (R Z6334 u16 16) u80 80),(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,(R u60 Z2252 60),Z3500⟩,⟨⟨Z477,Z5224,Z477,Z477⟩,⟨(R u84 Z1447 84),(R (R Z6783 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u113 Z2513 113),Z3830⟩,⟨⟨Z606,Z5587,Z606,Z606⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7302 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2760 u38 38) u62 62),(R (R Z4365 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4809,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1039 84),Z6130,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u45 Z2084 45),Z7750,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u103 Z330 103),(R (R (R Z5041 u63 63) u106 106) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1330,(R Z6398 u64 64),Z1330,Z1330⟩,(R (R Z2292 u106 106) u124 124),Z3595⟩,⟨⟨Z513,(R (R Z5309 u63 63) u127 127),Z513,Z513⟩,⟨(R u93 Z1487 93),Z6863,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2532 49),Z4006⟩,⟨⟨Z671,(R (R Z5671 u63 63) u127 127),Z671,Z671⟩,⟨Z1789,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1789,Z1789⟩,(R u103 Z2816 103),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4551 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,(R (R Z5785 u63 63) u127 127),Z776,Z776⟩,⟨Z1831,(R (R Z7454 u16 16) u80 80),Z1831,Z1831⟩,Z2877⟩,⟨⟨Z178,(R (R Z4858 u63 63) u127 127),Z178,Z178⟩,⟨(R Z1142 u88 88),(R (R Z6234 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2209,Z3382⟩,⟨⟨Z360,(R Z5108 u106 106),Z360,Z360⟩,⟨Z1388,Z6554,Z1388,Z1388⟩,(R u109 (R u103 Z2410 103) 109),Z3691⟩,⟨⟨Z555,(R Z5488 u106 106),Z555,Z555⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z7073 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2591 49),Z4130⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4708 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,Z5990,Z927,Z927⟩,⟨Z1859,(R (R Z7476 u16 16) u80 80),Z1859,Z1859⟩,Z2999⟩,⟨⟨Z255,Z4932,Z255,Z255⟩,⟨(R Z1198 u88 88),(R (R Z6306 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2238,Z3458⟩,⟨⟨(R u65 Z440 65),(R Z5172 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,Z6630,Z1419,Z1419⟩,(R (R (R Z2487 u80 80) u104 104) u110 110),Z3760⟩,⟨⟨Z580,Z5538,Z580,Z580⟩,⟨(R u93 Z1593 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u84 Z2664 84),Z4230⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4767 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1018 84),Z6066,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u103 Z2023 103),(R Z7705 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u60 Z3072 60)⟩,⟨⟨Z290,Z4991,Z290,Z290⟩,⟨(R u93 Z1281 93),(R (R Z6343 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u60 Z2256 60),Z3545⟩,⟨⟨Z491,Z5242,Z491,Z491⟩,⟨(R u84 Z1456 84),(R (R Z6787 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u113 Z2517 113),Z3861⟩,⟨⟨(R Z613 u80 80),Z5604,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7309,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u126 Z2769 126),Z4370⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4819 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z6146,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2133 u106 106),(R Z7769 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z334,(R (R Z5053 u63 63) u127 127),Z334,Z334⟩,⟨Z1348,Z6422,Z1348,Z1348⟩,(R u45 Z2300 45),Z3616⟩,⟨⟨Z524,(R (R Z5430 u63 63) u127 127),Z524,Z524⟩,⟨(R u93 Z1493 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2552 113),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R Z695 u16 16),(R (R Z5697 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u103 Z1808 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2823 103),(R (R Z4467 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4498,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z721 u80 80) u110 110),(R (R Z5716 u63 63) u127 127),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1820,(R (R Z7439 u16 16) u80 80),Z1820,Z1820⟩,(R u24 Z2844 24)⟩,⟨⟨(R Z162 u20 20),Z4827,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1083 93),Z6170,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2157,(R Z7799 u104 104),Z2157,Z2157⟩,Z3323⟩,⟨⟨(R u103 Z342 103),(R (R Z5072 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1356,(R Z6446 u64 64),Z1356,Z1356⟩,(R u109 Z2318 109),Z3633⟩,⟨⟨Z541,Z5439,Z541,Z541⟩,⟨(R u29 Z1502 29),(R (R Z6940 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2557 113),Z4070⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4651 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5849 u63 63) u106 106) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1836,(R (R (R Z7462 u16 16) u80 80) u104 104),Z1836,Z1836⟩,(R u113 Z2927 113)⟩,⟨⟨(R u84 Z184 84),(R Z4884 u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1147 u88 88),Z6254,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2219,Z3422⟩,⟨⟨(R u24 Z372 24),Z5122,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1406,Z6574,Z1406,Z1406⟩,Z2435,Z3715⟩,⟨⟨Z561,Z5499,Z561,Z561⟩,⟨(R u29 Z1554 29),(R (R Z7079 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2612 113),(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z960 u20 20),Z6014,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1869 u104 104),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z275,(R (R Z4965 u63 63) u127 127),Z275,Z275⟩,⟨(R u24 Z1209 24),(R (R Z6315 u16 16) u80 80),(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z2243,Z3467⟩,⟨⟨Z459,(R (R Z5182 u63 63) u127 127),Z459,Z459⟩,⟨(R u60 Z1429 60),(R Z6698 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u49 Z2497 49),Z3794⟩,⟨⟨Z589,(R Z5568 u106 106),Z589,Z589⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7257 u104 104),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2682 49),Z4316⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4777 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1029 84),Z6090,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z7740 u64 64),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z300,(R (R Z5011 u63 63) u127 127),Z300,Z300⟩,⟨(R u93 Z1299 93),Z6362,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u60 Z2262 60),Z3570⟩,⟨⟨Z506,Z5263,Z506,Z506⟩,⟨(R u29 Z1473 29),(R Z6840 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2524 49),Z3881⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u102 Z1750 102),(R (R Z7404 u16 16) u80 80),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u126 Z2775 126),Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4526 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R (R Z5742 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1824,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1824,Z1824⟩,Z2852⟩,⟨⟨(R Z167 u20 20),Z4834,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u24 Z1106 24),Z6190,(R u24 Z1106 24),(R u24 Z1106 24)⟩,Z2161,Z3351⟩,⟨⟨(R u103 Z346 103),Z5091,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1368,Z6518,Z1368,Z1368⟩,(R u45 Z2330 45),Z3642⟩,⟨⟨Z545,(R Z5457 u106 106),Z545,Z545⟩,⟨(R u29 Z1508 29),(R Z6951 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2577 49),Z4102⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4671 u63 63) u106 106) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z905 u20 20),Z5954,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1846,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z1846,Z1846⟩,(R u113 Z2939 113)⟩,⟨⟨Z189,(R (R Z4897 u63 63) u127 127),Z189,Z189⟩,⟨(R u24 Z1158 24),Z6270,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2224,Z3430⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5137 u63 63) u127 127),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1410,Z6594,Z1410,Z1410⟩,(R (R Z2458 u16 16) u64 64),Z3724⟩,⟨⟨Z567,Z5516,Z567,Z567⟩,⟨(R u29 Z1565 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2616 113),(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4747,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z969 84),Z6034,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z7524,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u102 Z283 102),Z4973,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1216 24),(R (R Z6326 u16 16) u80 80),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u60 Z2248 60),Z3495⟩,⟨⟨Z472,Z5217,Z472,Z472⟩,⟨Z1442,(R (R Z6733 u16 16) u80 80),Z1442,Z1442⟩,(R u113 Z2509 113),Z3818⟩,⟨⟨Z599,Z5577,Z599,Z599⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7298 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2734,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4801,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z6110 u16 16) u80 80),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z7747 u64 64) u104 104),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩,⟨⟨(R Z325 u39 39),(R Z5036 u106 106),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1322,Z6386,Z1322,Z1322⟩,Z2286,Z3589⟩,⟨⟨(R Z510 u106 106),(R (R (R Z5297 u63 63) u106 106) u127 127),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1484 93),Z6849,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2529 49),Z3994⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5649 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1786 u39 39),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u126 (R u102 Z2780 102) 126),(R (R Z4419 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4538,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),(R Z5770 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1828,(R (R Z7447 u16 16) u80 80),Z1828,Z1828⟩,Z2867⟩,⟨⟨(R u84 Z175 84),Z4849,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1127,Z6206,Z1127,Z1127⟩,Z2197,Z3359⟩,⟨⟨(R u24 Z356 24),Z5098,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1380,(R Z6538 u104 104),Z1380,Z1380⟩,(R u45 Z2383 45),Z3651⟩,⟨⟨Z550,(R Z5466 u106 106),Z550,Z550⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z7068 u16 16) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u49 Z2588 49),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4692 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z921 84),Z5974,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1853,(R (R Z7471 u16 16) u80 80),Z1853,Z1853⟩,(R u126 Z2979 126)⟩,⟨⟨(R u65 Z232 65),Z4916,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R (R Z6294 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2235,Z3452⟩,⟨⟨(R u1 Z408 1),(R (R Z5147 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,(R Z6614 u104 104),Z1414,Z1414⟩,Z2467,Z3756⟩,⟨⟨Z574,(R (R Z5531 u63 63) u127 127),Z574,Z574⟩,⟨(R u93 Z1582 93),(R (R Z7193 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u60 Z2645 60),Z4206⟩⟩,⟨⟨⟨Z88,Z4756,Z88,Z88⟩,⟨Z980,Z6050,Z980,Z980⟩,⟨(R u103 Z2020 103),(R Z7605 u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u60 Z3066 60)⟩,⟨⟨Z287,Z4981,Z287,Z287⟩,⟨(R u24 (R Z1226 u20 20) 24),(R (R Z6338 u16 16) u80 80),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,Z2253,Z3501⟩,⟨⟨Z478,(R Z5228 u106 106),Z478,Z478⟩,⟨(R u84 Z1450 84),(R (R Z6784 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u113 Z2514 113),Z3854⟩,⟨⟨Z607,Z5588,Z607,Z607⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7304 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u126 Z2762 126),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4812 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z6134,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 Z2121 109),(R Z7753 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 Z3305 126)⟩,⟨⟨Z331,(R (R Z5046 u63 63) u127 127),Z331,Z331⟩,⟨Z1333,Z6410,Z1333,Z1333⟩,(R (R Z2294 u106 106) u124 124),Z3613⟩,⟨⟨Z518,Z5420,Z518,Z518⟩,⟨(R u93 Z1489 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2549 113),Z4033⟩,⟨⟨(R Z692 u16 16),(R Z5688 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u103 Z1796 103),(R (R Z7416 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2817,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4552 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5839 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1832,(R (R Z7455 u16 16) u80 80),Z1832,Z1832⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u84 Z179 84),(R Z4861 u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1143 u88 88),(R (R Z6235 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2210,Z3384⟩,⟨⟨(R u24 Z363 24),Z5110,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1394,Z6558,Z1394,Z1394⟩,(R u109 Z2412 109),Z3707⟩,⟨⟨Z556,(R Z5489 u106 106),Z556,Z556⟩,⟨(R u93 Z1534 93),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2602 113),Z4134⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4718 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z5994,Z934,Z934⟩,⟨Z1860,(R (R Z7477 u16 16) u80 80),Z1860,Z1860⟩,(R u60 Z3009 60)⟩,⟨⟨Z261,(R (R Z4936 u63 63) u127 127),Z261,Z261⟩,⟨(R Z1199 u88 88),(R (R Z6307 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2239,Z3460⟩,⟨⟨(R u65 Z441 65),(R Z5173 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1420 60),Z6638,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u49 Z2490 49),Z3762⟩,⟨⟨Z581,(R (R Z5541 u63 63) u127 127),Z581,Z581⟩,⟨(R Z1604 u127 127),(R (R Z7197 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u84 Z2667 84),(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4769,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1019 84),(R Z6070 u104 104),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z7732 u64 64),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u102 Z291 102),Z4997,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1286 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u60 Z2258 60),Z3546⟩,⟨⟨Z496,Z5243,Z496,Z496⟩,⟨(R Z1462 u124 124),(R (R Z6788 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2518 113),Z3864⟩,⟨⟨(R Z614 u80 80),(R (R Z5607 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7321,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u126 Z2771 126),Z4374⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4820,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),Z6154,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2150,(R (R Z7775 u64 64) u104 104),Z2150,Z2150⟩,Z3317⟩,⟨⟨(R u103 Z335 103),Z5059,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1349,Z6426,Z1349,Z1349⟩,(R u45 Z2302 45),Z3618⟩,⟨⟨Z529,Z5433,Z529,Z529⟩,⟨(R u93 Z1494 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2553 113),(R (R Z4047 u63 63) u127 127)⟩,⟨⟨Z696,(R (R Z5701 u63 63) u127 127),Z696,Z696⟩,⟨(R u103 Z1809 103),(R (R Z7435 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u103 Z2829 103),(R (R Z4468 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4510 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z722 u110 110),(R Z5733 u106 106),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1821,(R (R Z7440 u16 16) u80 80),Z1821,Z1821⟩,Z2846⟩,⟨⟨(R Z164 u20 20),Z4828,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1088 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2158,(R Z7801 u104 104),Z2158,Z2158⟩,Z3328⟩,⟨⟨Z343,Z5088,Z343,Z343⟩,⟨Z1360,Z6494,Z1360,Z1360⟩,(R u109 Z2321 109),Z3635⟩,⟨⟨Z542,(R (R Z5442 u63 63) u127 127),Z542,Z542⟩,⟨(R u29 Z1503 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2558 113),Z4074⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4654 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5856 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R (R (R Z7463 u16 16) u80 80) u104 104),Z1837,Z1837⟩,(R u113 Z2928 113)⟩,⟨⟨Z185,(R Z4885 u106 106),Z185,Z185⟩,⟨Z1148,Z6258,Z1148,Z1148⟩,Z2220,Z3424⟩,⟨⟨Z380,Z5123,Z380,Z380⟩,⟨Z1407,Z6578,Z1407,Z1407⟩,Z2446,Z3716⟩,⟨⟨Z562,(R (R Z5502 u63 63) u127 127),Z562,Z562⟩,⟨(R u29 Z1555 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2613 113),(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,Z6018,Z962,Z962⟩,⟨(R Z1870 u104 104),(R (R Z7486 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u102 Z277 102),Z4968,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1210 24),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z2244,Z3488⟩,⟨⟨Z465,(R (R Z5186 u63 63) u127 127),Z465,Z465⟩,⟨(R u60 Z1432 60),(R Z6710 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2506 113),Z3799⟩,⟨⟨Z593,(R (R (R Z5571 u63 63) u106 106) u127 127),Z593,Z593⟩,⟨(R Z1654 u88 88),(R Z7265 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2708 113),Z4318⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4783 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1030 84),Z6094,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2047,(R Z7741 u104 104),Z2047,Z2047⟩,(R u126 Z3195 126)⟩,⟨⟨Z308,(R Z5014 u106 106),Z308,Z308⟩,⟨Z1304,Z6366,Z1304,Z1304⟩,Z2273,Z3572⟩,⟨⟨(R Z507 u106 106),(R (R Z5267 u63 63) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1475 29),Z6841,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2525 49),Z3974⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5639,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u102 Z1751 102),(R (R Z7406 u16 16) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u102 Z2776 102),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4529,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z5743,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1825,(R (R Z7444 u16 16) u80 80),Z1825,Z1825⟩,(R u24 Z2853 24)⟩,⟨⟨Z172,(R (R Z4837 u63 63) u127 127),Z172,Z172⟩,⟨(R u24 Z1107 24),Z6194,(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2162,Z3352⟩,⟨⟨Z347,Z5092,Z347,Z347⟩,⟨Z1369,Z6522,Z1369,Z1369⟩,(R u45 Z2333 45),Z3644⟩,⟨⟨Z546,Z5459,Z546,Z546⟩,⟨(R u93 Z1527 93),Z6952,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2578 49),Z4106⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4672 u63 63) u106 106) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z906 u20 20),Z5958,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1847,(R (R Z7468 u16 16) u80 80),Z1847,Z1847⟩,(R Z2942 u125 125)⟩,⟨⟨Z194,(R (R Z4900 u63 63) u127 127),Z194,Z194⟩,⟨Z1190,Z6278,Z1190,Z1190⟩,Z2229,Z3432⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5141 u106 106),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1411,(R Z6598 u64 64),Z1411,Z1411⟩,(R (R Z2459 u16 16) u64 64),Z3733⟩,⟨⟨Z568,(R (R Z5520 u63 63) u127 127),Z568,Z568⟩,⟨(R u29 Z1567 29),(R (R Z7189 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2617 113),(R (R Z4188 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4750 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z970 84),Z6038,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z7532,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,(R u60 Z3056 60)⟩,⟨⟨Z284,(R (R Z4978 u63 63) u127 127),Z284,Z284⟩,⟨(R u24 Z1217 24),(R (R Z6327 u16 16) u80 80),(R u24 Z1217 24),(R u24 Z1217 24)⟩,Z2249,Z3496⟩,⟨⟨Z475,Z5218,Z475,Z475⟩,⟨(R u84 Z1444 84),(R (R Z6749 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u113 Z2510 113),Z3823⟩,⟨⟨Z600,(R (R Z5580 u63 63) u127 127),Z600,Z600⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R Z2757 u38 38),Z4350⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4802,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z6114,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z2055 u39 39),Z7748,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨Z328,(R Z5037 u106 106),Z328,Z328⟩,⟨Z1327,Z6390,Z1327,Z1327⟩,(R (R Z2289 u106 106) u124 124),Z3591⟩,⟨⟨(R Z511 u106 106),(R (R Z5302 u63 63) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1485 93),(R Z6856 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2530 49),Z3996⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5658,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1787 u39 39),(R (R Z7412 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2787,(R (R Z4420 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4549 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R (R (R Z5773 u63 63) u106 106) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1829,(R (R Z7451 u16 16) u80 80),Z1829,Z1829⟩,Z2868⟩,⟨⟨Z176,Z4854,Z176,Z176⟩,⟨Z1131,Z6210,Z1131,Z1131⟩,Z2198,Z3373⟩,⟨⟨Z357,(R (R Z5101 u63 63) u127 127),Z357,Z357⟩,⟨Z1381,Z6542,Z1381,Z1381⟩,(R u45 Z2386 45),Z3656⟩,⟨⟨Z551,Z5469,Z551,Z551⟩,⟨(R u93 Z1531 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2589 49),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4706 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z922 84),Z5978,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1854,(R (R Z7472 u16 16) u80 80),Z1854,Z1854⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z244 u101 101),(R (R Z4920 u63 63) u127 127),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1196 u88 88),(R (R Z6295 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2236,Z3454⟩,⟨⟨Z429,(R Z5150 u106 106),Z429,Z429⟩,⟨Z1416,(R Z6618 u104 104),Z1416,Z1416⟩,(R (R (R Z2483 u80 80) u104 104) u110 110),Z3758⟩,⟨⟨Z575,(R Z5535 u106 106),Z575,Z575⟩,⟨(R u93 Z1590 93),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2651 u20 20),Z4214⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4761 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z988,Z6058,Z988,Z988⟩,⟨(R u103 Z2021 103),Z7690,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u102 Z288 102),Z4986,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1254,(R (R Z6341 u16 16) u80 80),Z1254,Z1254⟩,(R u60 Z2254 60),Z3505⟩,⟨⟨Z486,(R (R Z5234 u63 63) u127 127),Z486,Z486⟩,⟨Z1451,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1451,Z1451⟩,(R u113 Z2515 113),Z3857⟩,⟨⟨Z611,(R (R Z5597 u63 63) u127 127),Z611,Z611⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7305 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2764,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4815,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z6138 u104 104),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u109 Z2122 109),Z7756,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 Z3306 126)⟩,⟨⟨Z332,Z5047,Z332,Z332⟩,⟨Z1335,Z6414,Z1335,Z1335⟩,(R u45 Z2297 45),Z3614⟩,⟨⟨Z519,Z5426,Z519,Z519⟩,⟨(R u93 Z1490 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2550 113),Z4034⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5692 u63 63) u106 106) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u103 Z1797 103),(R (R Z7420 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u103 Z2819 103),(R (R Z4465 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4586 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R (R Z7459 u16 16) u80 80),Z1833,Z1833⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R u84 Z181 84),Z4862,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1144 u88 88),Z6238,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2211,Z3385⟩,⟨⟨(R u24 Z365 24),Z5111,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1395,Z6562,Z1395,Z1395⟩,(R u109 (R u103 Z2419 103) 109),Z3708⟩,⟨⟨Z557,(R Z5490 u106 106),Z557,Z557⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z7075 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2603 113),Z4138⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4719 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R Z5998 u104 104),Z936,Z936⟩,⟨Z1864,(R (R Z7481 u16 16) u80 80),Z1864,Z1864⟩,(R Z3025 u63 63)⟩,⟨⟨Z264,Z4953,Z264,Z264⟩,⟨(R u24 Z1203 24),(R (R Z6310 u16 16) u80 80),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2240,Z3462⟩,⟨⟨(R u65 Z446 65),(R Z5174 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1423 60),Z6658,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u49 Z2491 49),Z3763⟩,⟨⟨Z585,(R (R Z5550 u63 63) u127 127),Z585,Z585⟩,⟨Z1606,(R (R Z7199 u16 16) u80 80),Z1606,Z1606⟩,(R u84 Z2670 84),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4770,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1023 84),Z6074,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R Z7733 u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u102 Z292 102),(R (R Z5001 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1287 93),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u60 Z2259 60),Z3547⟩,⟨⟨Z497,(R (R Z5246 u63 63) u127 127),Z497,Z497⟩,⟨(R u29 Z1468 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2519 113),Z3866⟩,⟨⟨Z615,(R Z5610 u106 106),Z615,Z615⟩,⟨Z1712,Z7351,Z1712,Z1712⟩,(R u102 Z2772 102),Z4378⟩⟩,⟨⟨⟨Z141,Z4821,Z141,Z141⟩,⟨(R u93 Z1076 93),Z6158,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2151,(R Z7781 u64 64),Z2151,Z2151⟩,Z3319⟩,⟨⟨(R u103 Z336 103),Z5060,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1353,Z6434,Z1353,Z1353⟩,(R u45 Z2304 45),Z3619⟩,⟨⟨Z531,(R Z5436 u106 106),Z531,Z531⟩,⟨(R u93 Z1496 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2554 113),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z714,(R (R Z5704 u63 63) u127 127),Z714,Z714⟩,⟨Z1815,(R (R (R Z7436 u16 16) u80 80) u104 104),Z1815,Z1815⟩,(R u103 Z2832 103),Z4470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25296 ok25296)
