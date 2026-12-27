import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31777 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 8781478931584518651940) (lf 90117)) (node (lf 1384489) (lf 711652306021744664) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 9298167911833444024360) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1130533259848810532) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552868493) (lf 878285499884830736) (lf 9076870042139403075640) (lf 112711552868493)) (node (lf 855780147877691534) (lf 138548666662936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8117504253868195217548) (lf 11677532206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110620845065368920025317422) (lf 140753461272686) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108257235091) (lf 783720904101576748) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 954875276826345500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 7896125303430559924288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716105719864) (lf 130853024677926) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 8191210140077751713934) (lf 8264825971336519286800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548467) (lf 86868935426078) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 1135030259722092640) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 8707691942095406694412) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 8560181054193896308774) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 711652309242986520) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 47834058006599) (lf 98967589650476) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 127553751547952) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 83567716098072) (lf 1153035867104346182) (lf 96216999387275)) (node (lf 35737416605737) (lf 810740295393411100) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412365) (lf 7084369478396991160372) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 114358739402766) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447049751) (lf 13087703092) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669491) (lf 1135030259721961500) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 9298167925027583557696) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104127525053) (lf 129754720993336) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6510092317) (lf 6420178585559972954128) (lf 6510092317) (lf 6510092317)) (node (lf 4362575925) (lf 774711500119310376) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1269808) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 8781478919489890746382) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 1071965570347876400) (lf 2617368583)) (node (lf 59926672416781) (lf 95667712540696) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101532530700077023300) (lf 918828887218683948) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449976939) (lf 936856485035114564) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288473615) (lf 107214463729692) (lf 1153052360450097232) (lf 3288473615)) (node (lf 3691421747) (lf 963865983540641820) (lf 3691421747) (lf 3691421747)) (node (lf 53331750363153) (lf 12080234548) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566549) (lf 135249863294996) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782210711) (lf 954875284275494988) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 8264916051025648255006) (lf 3825655861) (lf 3825655861)) (node (lf 778267) (lf 917576) (lf 778267) (lf 778267)) (node (lf 3449251) (lf 134153707094086) (lf 3449251) (lf 3449251))) (node (node (lf 88255274378863047984037892) (lf 7084333429808762830864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135012671898681516) (lf 8264952085320225423400) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925351) (lf 15973179502) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 9076734914359372414996) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11476787339) (lf 3408249) (lf 1099009158747635760) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 10201137176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 9298167914032467279916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623630630988) (lf 1107994368239648838) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10134659219) (lf 548892) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 1135007169977434140) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8929188018558074372242) (lf 112162400469046) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 65428660084791) (lf 107763145932836) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 101165338640532) (lf 14362894422) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288719513) (lf 819742001116659742) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 15033172046) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 135255768875116) (lf 3522845) (lf 3522845))) (node (node (lf 56628540203047) (lf 918813493921644560) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362543153) (lf 92366493515816) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 1130494775464869902) (lf 7852564549) (lf 7852564549)) (node (lf 3375433) (lf 9002947939163911618582) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 8707908128071660404772) (lf 1138821)) (node (lf 31339370061863) (lf 864774695634042904) (lf 31339370061863) (lf 31339370061863)) (node (lf 42336097181701) (lf 138549740404776) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449927719) (lf 91269867372582) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891648401546) (lf 878294295977984016) (lf 7674737355146901635140) (lf 918828891648401546)) (node (lf 1071961176664227982) (lf 810734797835190300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898083468) (lf 95665028448302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040935598) (lf 101164465455116) (lf 16040935598) (lf 16040935598))) (node (node (lf 117110136316053) (lf 918841537910636588) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796951) (lf 1135019264605519900) (lf 31339772796951) (lf 31339772796951)) (node (lf 12617996332616565440534) (lf 954868679756595264) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2072827) (lf 13153894448) (lf 2072827) (lf 2072827))) (node (node (lf 6509813789) (lf 774698303697944592) (lf 6509813789) (lf 6509813789)) (node (lf 1564851) (lf 116558836432926) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 10403020812) (lf 16980353229) (lf 16980353229)) (node (lf 3391789) (lf 8707908114877520871436) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 8781695105466144456742) (lf 2483200005)) (node (lf 1400875) (lf 6641584554839210524696) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 9297978762848117375020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161865) (lf 130852286480432) (lf 7584161865) (lf 7584161865))) (node (node (lf 96217938911371) (lf 954870333587488792) (lf 1153052359779008582) (lf 96217938911371)) (node (lf 62126769446957) (lf 1008898681950502940) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 7822284277342989189172) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 17181032462) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 100615582834835) (lf 954870336271843392) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 16912449564) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255833) (lf 138551351017536) (lf 15101255833) (lf 15101255833)) (node (lf 9335178535360133824700) (lf 108864805060676) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6510092305) (lf 86871082516496) (lf 6510092305) (lf 6510092305)) (node (lf 4094074925) (lf 9297933724652820332584) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 13154607172) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522869) (lf 1153052356020912142) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4765048839) (lf 3309935) (lf 1062963868517138480) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 8264952076524132401176) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 963864884029276204) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1044942873944719428) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957261) (lf 13086818332) (lf 1153051262549065832) (lf 5435957261)) (node (lf 12282388627) (lf 98960878764060) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 8265105214304626065460) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664576213) (lf 10066722838) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551489900690) (lf 13690830915) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542185) (lf 7084333437505344225310) (lf 35737953542185) (lf 35737953542185)) (node (lf 614427) (lf 112157702864972) (lf 614427) (lf 614427)) (node (lf 3383707) (lf 129756331606096) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552453) (lf 810727102998806544) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 819747495990444072) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 16510050422) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 9076843000750429503508) (lf 3522881) (lf 3522881)))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 140753998102576) (lf 24740957921293)) (node (lf 26941189316623) (lf 963853888912998424) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 138550008840236) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590605) (lf 1130534362313244752) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161207443) (lf 878307491057238046) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 954868679756480540) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544200348022960848916) (lf 954863184077553718) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 135805928259798) (lf 129753378816036) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1269907) (lf 917571) (lf 1269907) (lf 1269907)) (node (lf 101716973658265) (lf 7896071241543333707806) (lf 101716973658265) (lf 101716973658265)) (node (lf 9224371956932425629850) (lf 963886876006727764) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473695) (lf 17181818990) (lf 3473695) (lf 3473695))) (node (node (lf 100617059377319) (lf 918813496337596432) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624304824) (lf 9298077839840896450600) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443580645) (lf 1130531059349127182) (lf 16443580645) (lf 16443580645)) (node (lf 3375437) (lf 6789149506826970382372) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 936839987327270950) (lf 1138823)) (node (lf 57727649128485) (lf 1008889885857382424) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 7822203208151649861676) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 1130533259983028262) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 9664225296) (lf 1153035866970128452) (lf 25840603766799)) (node (lf 26941189365777) (lf 954849988058529820) (lf 26941189365777) (lf 26941189365777)) (node (lf 52232104501263) (lf 8265105211006091182126) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856946257) (lf 129751768203276) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954862087250813074) (lf 1008913530458210348) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 65424633159703) (lf 963886874261880860) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650899) (lf 12885540928) (lf 16577650899) (lf 16577650899)) (node (lf 14020088513050675347548) (lf 15972810800) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4362330129) (lf 79169669267472) (lf 4362330129) (lf 4362330129)) (node (lf 1466539) (lf 9298167906335885885470) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 10403086356) (lf 6510338079) (lf 6510338079)) (node (lf 3359023) (lf 8781397854696597929998) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 1044936275599491120) (lf 11074117765)) (node (lf 15772000427) (lf 8264898033328603856920) (lf 15772000427) (lf 15772000427)) (node (lf 117661100425350) (lf 7822284272944942678060) (lf 117661100425350) (lf 117661100425350)) (node (lf 108807456308923179341512744) (lf 17181925424) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 783705509597364358) (lf 1135014318682636312) (lf 9003056057440805912656) (lf 783705509597364358)) (node (lf 62125695639569) (lf 810742494416699420) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843434513) (lf 98963563282484) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 101165002326036) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171548823) (lf 13087801408) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925158) (lf 7084306415907579953182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14363033752) (lf 7516831816) (lf 14363033752) (lf 14363033752)) (node (lf 141304157438144) (lf 130855037943876) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 319523) (lf 6420241635954756255760) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 7822203205952626606120) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 13288562758) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506487) (lf 1098959680723877908) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 140751447654448) (lf 11208417415)) (node (lf 103915460010125) (lf 100065759117336) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 954857686519414828) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 1130538759554515012) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 114908697059469) (lf 13086867484) (lf 1153056760107286632) (lf 114908697059469)) (node (lf 64324987412501) (lf 1008905279020367900) (lf 64324987412501) (lf 64324987412501)) (node (lf 15034097808) (lf 1135006070466281524) (lf 15034097808) (lf 15034097808)) (node (lf 139104664330421) (lf 114359276273686) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253401) (lf 138551552344142) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 95668115193886) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 1008918474234003532) (lf 1810635) (lf 1810635)) (node (lf 3244303) (lf 17181573200) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 7527091316375616405520) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 7527136365566029725736) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 698136016963354636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227973) (lf 9003083046053221351444) (lf 3227973) (lf 3227973)))) (node (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 8560226100085774745656) (lf 81000834017446539126980612)) (node (lf 91276186993368266130636814) (lf 954846691403137048) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510062301381) (lf 819750794525327406) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598572) (lf 1130533264412213352) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 29139004465171) (lf 1134993975838007326) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 1135012667535654940) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416787) (lf 9298167919530025418806) (lf 16443416787) (lf 16443416787)) (node (lf 135805122822326) (lf 17181212708) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1302559) (lf 684626310076760080) (lf 1302559) (lf 1302559)) (node (lf 864792845495894168) (lf 86866653675550) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321693) (lf 1135023662652325972) (lf 6510321693) (lf 6510321693)) (node (lf 3195173) (lf 639588116121894924) (lf 3195173) (lf 3195173))) (node (node (lf 127004935774343) (lf 1134986279256702992) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441922744) (lf 1134999473396236328) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676933) (lf 747687708499165220) (lf 15906676933) (lf 15906676933)) (node (lf 3490125) (lf 828752495148138532) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 140748628820006) (lf 1204363)) (node (lf 128104447402149) (lf 6346391613663047041048) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026932878448541828) (lf 7822230229749414133804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577847527) (lf 101163324604464) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 878296495538143256) (lf 8560226107782356140102) (lf 43433863667727)) (node (lf 62125695688745) (lf 1134993975837704220) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465358) (lf 9298167915131978907694) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856716849) (lf 90169483231246) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 13087637548) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 1008923970718318620) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577650887) (lf 116561118134336) (lf 16577650887) (lf 16577650887)) (node (lf 114852565098911132447113276) (lf 107764488110136) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4362313753) (lf 1008885487810871312) (lf 4362313753) (lf 4362313753)) (node (lf 2056363) (lf 138549069316126) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 11007123492) (lf 15101321431) (lf 15101321431)) (node (lf 3522863) (lf 1044913185855242254) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 140749836845104) (lf 13221798021)) (node (lf 1417261) (lf 774702706307989528) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 105564659515436) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542568) (lf 1107986671658254392) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1187857) (lf 107213658325020) (lf 9003074071839315427408) (lf 1187857)) (node (lf 91882494649641645491191824) (lf 1008900880973791260) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192781) (lf 918833287546896436) (lf 62128917192781) (lf 62128917192781)) (node (lf 16309182643) (lf 127553281785876) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532435) (lf 1597512) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 6420241643651337650206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 14362001480) (lf 761939) (lf 761939)) (node (lf 3162371) (lf 114362497499206) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 774698305979777040) (lf 1466531) (lf 1466531)) (node (lf 16980123837) (lf 6715425583125804515368) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 15570526312) (lf 1925349) (lf 1925349)) (node (lf 3440955) (lf 9002893894868871446548) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1006739467) (lf 3539313) (lf 1108013059601662000) (lf 1006739467)) (node (lf 846771849111306380) (lf 864774698855563288) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 963864885774172204) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 1044943973456347206) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13959831694) (lf 7516741660) (lf 1153056760509939822) (lf 13959831694)) (node (lf 64324987297813) (lf 100060390408220) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 864791189248278582) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 17181098006) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261038683667218452) (lf 1135023667417153620) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115288719541) (lf 8264952079822667284510) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 138552156323916) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 135255500439656) (lf 3424537) (lf 3424537))) (node (node (lf 8412526037914533249156) (lf 864770298527350800) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 864783494948585512) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 137998104920076) (lf 7047258181) (lf 7047258181)) (node (lf 3162439) (lf 1153056754470141972) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112709673787531) (lf 3473789) (lf 8781695115361749106744) (lf 112709673787531)) (node (lf 131403384971407) (lf 9298167903037351002136) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 8265006131814288850990) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 1130537662727225452) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 46732801187861) (lf 878297596123529256) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 116553870278684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416773) (lf 138550679928886) (lf 16443416773) (lf 16443416773)) (node (lf 7852597305) (lf 108862791794726) (lf 7852597305) (lf 7852597305))) (node (node (lf 855771350710796430) (lf 6641512492847125954576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417835) (lf 918821192918990878) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 123159664394326) (lf 8389369933) (lf 8389369933)) (node (lf 3326245) (lf 828739301008605196) (lf 3326245) (lf 3326245))) (node (node (lf 8486322024707362447522) (lf 117657408552976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 116559507521576) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 1130512369127571492) (lf 15369543845) (lf 15369543845)) (node (lf 3457359) (lf 1107975676205858852) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155659) (lf 3375445) (lf 9002839860469435924516) (lf 155659)) (node (lf 26940786663461) (lf 756688302966538264) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 123156577386536) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1130534359360454692) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 79169333723152) (lf 1153052358839484472) (lf 112711552835717)) (node (lf 1071961176664260774) (lf 756691601501437980) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707800064226900869260) (lf 918829989012013102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040935654) (lf 140753864188020) (lf 16040935654) (lf 16040935654))) (node (node (lf 117110136283283) (lf 878297596391964716) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 963882476215304220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 8265060184905422045248) (lf 1761367) (lf 1761367)) (node (lf 206715971502136) (lf 134151559610406) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 2080612377) (lf 83572547584016) (lf 2080612377) (lf 2080612377)) (node (lf 1548459) (lf 10603839518) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 15033303136) (lf 16980386013) (lf 16980386013)) (node (lf 3309863) (lf 1153022669072302092) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3375457) (lf 9076689888258703278118) (lf 1089541)) (node (lf 127554691580068) (lf 8264852997332330070040) (lf 127554691580068) (lf 127554691580068)) (node (lf 56630151028807) (lf 7084369473998944649260) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 138004279394352) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 918841536568459288) (lf 9076843028238220197958) (lf 87420906365063)) (node (lf 26941055115281) (lf 864783491727163420) (lf 26941055115281) (lf 26941055115281)) (node (lf 62127843434573) (lf 8264961099116549947444) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 127552879132686) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84022336846697872777953286) (lf 12214362166) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 15033171996) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 123158187999296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131228) (lf 134152767569976) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362280977) (lf 7084261372214724771856) (lf 4362280977) (lf 4362280977)) (node (lf 4362575917) (lf 7895981175048344272936) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 2056240) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391797) (lf 7674737325460087685134) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3342701) (lf 1107994367903711280) (lf 4764852231)) (node (lf 59926403915789) (lf 6715425574329711493144) (lf 59926403915789) (lf 59926403915789)) (node (lf 1477224663142154308) (lf 7896125292435443646508) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040960235) (lf 1130517868833275972) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957263) (lf 107214597963804) (lf 9076897076931306881104) (lf 5435957263)) (node (lf 12282405043) (lf 95665028186140) (lf 12282405043) (lf 12282405043)) (node (lf 62127843385361) (lf 8265096207105371308084) (lf 62127843385361) (lf 62127843385361)) (node (lf 8389566517) (lf 17181081620) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145159) (lf 1008918479804039244) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 774706004842872862) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 16912449608) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 135253218738246) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414891845003001860) (lf 7822203192758487072784) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 9297969753449839362088) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 16846274670) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 1153035863748902932) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 1108016358136594480) (lf 13624270987)) (node (lf 1062952877763625100) (lf 918817892102406168) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114897932) (lf 123156845821996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824881924623630630956) (lf 1044949473161969744) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013707411) (lf 1597468) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 12214255644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 1008906378532208694) (lf 1744981) (lf 1744981)) (node (lf 13798700558169410289718) (lf 108862657576996) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 237595) (lf 1135030264486920288) (lf 237595) (lf 237595)) (node (lf 101717107875993) (lf 100066161770526) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728667) (lf 138546787516494) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 17181802604) (lf 3359007) (lf 3359007))) (node (node (lf 88859811084653856798556166) (lf 79170072281104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11806208975238779568176) (lf 1134999473396187176) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 85221681004558) (lf 7852564517) (lf 7852564517)) (node (lf 3408201) (lf 9003056025554968707094) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1153049058962374692) (lf 1204357)) (node (lf 57727649128487) (lf 83567715778584) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 6641611587432091074604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 91267719888934) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828891447050372) (lf 774708755769425936) (lf 8560181070686570725444) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 864777994168942620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806791) (lf 11677581358) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040902830) (lf 108861046964236) (lf 16040902830) (lf 16040902830))) (node (node (lf 117110136283269) (lf 94568939372588) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772698647) (lf 13690830876) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 963875879145553984) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056435) (lf 13288128560) (lf 2056435) (lf 2056435))) (node (node (lf 2080579601) (lf 783705503086903312) (lf 2080579601) (lf 2080579601)) (node (lf 1564843) (lf 8265105202209998159902) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 16845471756) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 1153051256375050252) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 9076870032243798425638) (lf 4630683653)) (node (lf 3154485291) (lf 6715371531134182948888) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 100067101294636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161833) (lf 130850138996784) (lf 7584161833) (lf 7584161833))) (node (node (lf 96217938911367) (lf 1008913529116033048) (lf 9076897071433748742214) (lf 96217938911367)) (node (lf 62125695672337) (lf 92366493253660) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523123217) (lf 9298023803242437673012) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312604388730732592) (lf 82473304375316) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 118207768879251) (lf 1008913531800387648) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 6346436652957855711262) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101239449) (lf 112155421147208) (lf 15101239449) (lf 15101239449)) (node (lf 141304224555201) (lf 114362363281476) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10625612833327407104016) (lf 7084306408210998558736) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 4094074909) (lf 94569274638376) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 16845930564) (lf 15101305041) (lf 15101305041)) (node (lf 3359031) (lf 6789140490831622602772) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134610055) (lf 3342703) (lf 1071971067906097200) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 810731503327019032) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772262603) (lf 94565516820524) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 1130533261996294212) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398541) (lf 112155286855708) (lf 1153052362060709992) (lf 44533509398541)) (node (lf 16308953267) (lf 918833285130780700) (lf 16308953267) (lf 16308953267)) (node (lf 15034097868) (lf 117659824472116) (lf 15034097868) (lf 15034097868)) (node (lf 139104664576181) (lf 101165136543766) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026202252887867526) (lf 13691805772) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543157) (lf 7895990176750040891422) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 13690847308) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195149) (lf 130855843250256) (lf 3195149) (lf 3195149))) (node (node (lf 125905692598437) (lf 7822230214356251344912) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 819747496393097256) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 16846340214) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1153049057888632852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143965709) (lf 3539321) (lf 1153029269094957112) (lf 42333143965709)) (node (lf 61026184060967) (lf 83570400542744) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 7822230230848925761582) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1130537660848177232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161436819) (lf 954870333990141982) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573477) (lf 963875879145439260) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879316) (lf 116560447045686) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 135805928259766) (lf 130852890460196) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269899) (lf 1597552) (lf 1269899) (lf 1269899)) (node (lf 106115288604825) (lf 8265006123018195828766) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321749) (lf 117661971955796) (lf 6510321749) (lf 6510321749)) (node (lf 3178785) (lf 135256305746036) (lf 3178785) (lf 3178785))) (node (node (lf 96218610196615) (lf 9298077826646756917264) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 112161460944936) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 1071941932995690510) (lf 15638241477) (lf 15638241477)) (node (lf 3391821) (lf 8560036937906308562980) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1044926379994775590) (lf 1204359)) (node (lf 57728185999397) (lf 83570400133144) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840311429) (lf 783720900679024684) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577798375) (lf 1071947981182058534) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 13087408144) (lf 9076843027138708570180) (lf 43432789811215)) (node (lf 62125695688749) (lf 963857187447488540) (lf 62125695688749) (lf 62125695688749)) (node (lf 61028197523471) (lf 963865985285799982) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946225) (lf 135249326424076) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230218758660702340) (lf 94568939651116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 116555749425180) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134423) (lf 7896161332227578953792) (lf 14430134423) (lf 14430134423)) (node (lf 14020088513050675347516) (lf 16375513136) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6509813777) (lf 918813493921284112) (lf 6509813777) (lf 6509813777)) (node (lf 1466523) (lf 123155906297886) (lf 1466523) (lf 1466523)) (node (lf 6376054863) (lf 16845537300) (lf 6376054863) (lf 6376054863)) (node (lf 3408175) (lf 1153012773601722382) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 1062950674377408560) (lf 13221601413)) (node (lf 11745452171) (lf 756688307798474776) (lf 11745452171) (lf 11745452171)) (node (lf 126457193447558) (lf 7896071249239915102252) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638249700) (lf 1130511270958104632) (lf 15638249700) (lf 15638249700))) (node (node (lf 783713206245908618) (lf 10201096216) (lf 9076843033735778336848) (lf 783713206245908618)) (node (lf 62126769446929) (lf 918828887084204060) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750395977) (lf 1135006070465953844) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 107762072190996) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834823) (lf 112155286896707) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925142) (lf 8264898036627138740254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034138776) (lf 639048) (lf 15034138776) (lf 15034138776)) (node (lf 141304157438144) (lf 134153572876356) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1351843) (lf 6715389541134645952528) (lf 1351843) (lf 1351843)) (node (lf 8389107741) (lf 8264925063722461151272) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 16845946950) (lf 876645) (lf 876645)) (node (lf 3522871) (lf 7305739396888977145876) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 1062977062656868400) (lf 13355901063)) (node (lf 130304812884133) (lf 864774696573861912) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 9298113870836938735660) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 936857584546742342) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731948684) (lf 116553870237724) (lf 1153052362329145452) (lf 9731948684)) (node (lf 31339638464533) (lf 98963563118620) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 12080513076) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 127553416003606) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677910037) (lf 639043) (lf 1677910037) (lf 1677910037)) (node (lf 4362543145) (lf 7084360459103108497438) (lf 4362543145) (lf 4362543145)) (node (lf 2056413) (lf 9298167931624653324364) (lf 2056413) (lf 2056413)) (node (lf 3457297) (lf 129757942218856) (lf 3457297) (lf 3457297))) (node (node (lf 6641602578041397330052) (lf 819734302253563920) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 864783492666884136) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 738675560435449868) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 9076870022348193775636) (lf 3260741) (lf 3260741)))) (node (node (node (lf 81000834017453136398098442) (lf 3391869) (lf 8781587028970692018232) (lf 81000834017453136398098442)) (node (lf 91277957943850287122169894) (lf 116558433779736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323589) (lf 7896026214343152943150) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 1099005862830047336) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29139004497941) (lf 10603749406) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 12885426204) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916693) (lf 123157516910646) (lf 14295916693) (lf 14295916693)) (node (lf 7986913385) (lf 11140464678) (lf 7986913385) (lf 7986913385))) (node (node (lf 2080563215) (lf 5829855753602429288464) (lf 2080563215) (lf 2080563215)) (node (lf 864792845361676440) (lf 86868935376926) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241820749) (lf 14227996756) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 7674485122781442850828) (lf 3227941) (lf 3227941))) (node (node (lf 100617059360903) (lf 9664315408) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441906360) (lf 11274928168) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676901) (lf 1130494776941264932) (lf 15906676901) (lf 15906676901)) (node (lf 3539277) (lf 1044925280483147812) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 9076626837863919976486) (lf 1335435)) (node (lf 128105521160359) (lf 6420178589958019465240) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026937276495052932) (lf 8264952087519248678956) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 107762541953072) (lf 16040911047) (lf 16040911047))) (node (node (lf 81604190059559036492267526) (lf 878300893584719896) (lf 8781587036667273412678) (lf 81604190059559036492267526)) (node (lf 35737416622097) (lf 10603446300) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644899552838074382) (lf 123156980039726) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695761) (lf 91268994875406) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 30238650343447) (lf 107214061568046) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 117655261069340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430036119) (lf 963875880890449984) (lf 14430036119) (lf 14430036119)) (node (lf 141304224719085) (lf 108863999754296) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509797401) (lf 9663905808) (lf 6509797401) (lf 6509797401)) (node (lf 2056347) (lf 6420241649148895789096) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 16845668388) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 1071934784022118414) (lf 3178801) (lf 3178801)))) (node (node (node (lf 882795696851353733) (lf 3211625) (lf 1044942872669356080) (lf 882795696851353733)) (node (lf 26941055131661) (lf 9297933715856727310360) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259987013) (lf 918828887084433452) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638249640) (lf 140754334187576) (lf 15638249640) (lf 15638249640))) (node (node (lf 1140973581) (lf 94562496643100) (lf 1153051260938453072) (lf 1140973581)) (node (lf 91882494649641645491159056) (lf 94565516541980) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53331750395921) (lf 9298077846437966217268) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 129752305074196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 112155421147203) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 6641602572536254922782) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 123152819290184) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 127556637229126) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 8264916043329066860560) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 7084360464600666636328) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 16846225512) (lf 1990885) (lf 1990885)) (node (lf 3473723) (lf 1153029266679037972) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597722763) (lf 3252619) (lf 140753058463792) (lf 9597722763)) (node (lf 1062952877763674276) (lf 105563317338136) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 9298122878036193493036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 1130533262130511942) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13959831692) (lf 13087146012) (lf 1153056760912593012) (lf 13959831692)) (node (lf 93089501971846011145191444) (lf 100060793061404) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 105565330604086) (lf 14295916691) (lf 14295916691)) (node (lf 1135041811574325428) (lf 91270471270436) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10268893333) (lf 14227767363) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974313) (lf 9297969747952281223198) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056415) (lf 14227767374) (lf 2056415) (lf 2056415)) (node (lf 3391773) (lf 17181769832) (lf 3391773) (lf 3391773))) (node (node (lf 8412526040113556504708) (lf 8265006115321614434320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 105564391079976) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 1062934733606715404) (lf 7047258149) (lf 7047258149)) (node (lf 3227975) (lf 882787994900496406) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112711552835723) (lf 3506557) (lf 9003056044246666379320) (lf 112711552835723)) (node (lf 105015105872015) (lf 123155503644696) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 864786793483468846) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1130537662861443182) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 107213658914856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 7516782620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295802005) (lf 12885491776) (lf 14295802005) (lf 14295802005)) (node (lf 206716105818216) (lf 114360350015526) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 999886538786652302) (lf 7084234350616960499728) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1007667) (lf 9298077834343338311710) (lf 1007667) (lf 1007667)) (node (lf 6241755165) (lf 1135024762163953750) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 936825693676109836) (lf 3162407) (lf 3162407))) (node (node (lf 8486285992611741450374) (lf 123154966773776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 963862686750916648) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 1044925283906158628) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490127) (lf 140748494602276) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 8560172045895129923620) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 774702701744455704) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 1134999473396514856) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 1107975676541976612) (lf 7986864231) (lf 7986864231))) (node (node (lf 774698310208405636) (lf 107212047613968) (lf 1153055657374416952) (lf 774698310208405636)) (node (lf 1071952929991475342) (lf 774706000279355420) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898132620) (lf 112161863598126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 90169349013516) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190661) (lf 878307491996762156) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 1008918473160097820) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 918839884616663104) (lf 65426780905495) (lf 65426780905495)) (node (lf 1024123) (lf 17181229094) (lf 1024123) (lf 1024123))) (node (node (lf 2080612369) (lf 711647907975233552) (lf 2080612369) (lf 2080612369)) (node (lf 1548443) (lf 954849989938020382) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 138553498501216) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 1153029266142167052) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 8560226090190170095654) (lf 2483134469)) (node (lf 127555698237606) (lf 711652311524687896) (lf 127555698237606) (lf 127555698237606)) (node (lf 43435608825863) (lf 8264961094718503436332) (lf 43435608825863) (lf 43435608825863)) (node (lf 9076870068535266164902) (lf 129752774836272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96216999387271) (lf 107212584894488) (lf 1153051260267364422) (lf 96216999387271)) (node (lf 62125695672361) (lf 92363808899100) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523155985) (lf 100067638165556) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992432) (lf 129751902421006) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517438318590189256710) (lf 13087719478) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 138546787516444) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101255893) (lf 1135012667536048192) (lf 15101255893) (lf 15101255893)) (node (lf 9445872513900345000124) (lf 135252279214136) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509764625) (lf 711647911196475408) (lf 6509764625) (lf 6509764625)) (node (lf 4362575901) (lf 8264916056523206393896) (lf 4362575901) (lf 4362575901)) (node (lf 15101321425) (lf 12349300792) (lf 15101321425) (lf 15101321425)) (node (lf 3424565) (lf 9076734911060837531662) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3162479) (lf 140750776483888) (lf 2617434119)) (node (lf 90671650296583557193433100) (lf 7084360455804573614104) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1477237857751474246) (lf 8265060173910305767468) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 15906726091) (lf 1044942872669356059) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398543) (lf 107215269134364) (lf 8781713156148537688168) (lf 44533509398543)) (node (lf 12148170899) (lf 11677319196) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 9298113875234985246772) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852433461) (lf 90170020102166) (lf 7852433461) (lf 7852433461))) (node (node (lf 6715326495144419672198) (lf 112163273179212) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655849) (lf 9297933719155262193694) (lf 3825655849) (lf 3825655849)) (node (lf 1007699) (lf 963882476215320652) (lf 1007699) (lf 1007699)) (node (lf 3514795) (lf 17181491270) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044026257412) (lf 783705507516235792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 98967321215016) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 16375832692) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 8781695095570539806740) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7453250302387237781643) (lf 3449251) (lf 140753461166128) (lf 7453250302387237781643)) (node (lf 1433647) (lf 918817894384107544) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1135001672419770412) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 1130531063778312272) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 878294296917508126) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 918839882200645660) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 12214452278) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 114360215797796) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 253979) (lf 15033172035) (lf 253979) (lf 253979)) (node (lf 106115288703145) (lf 7527136360068471586846) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056395) (lf 917582) (lf 2056395) (lf 2056395)) (node (lf 3408159) (lf 134156391448686) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120682653817520134) (lf 79172353982480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744825) (lf 11274879016) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 137998239137806) (lf 6778560549) (lf 6778560549)) (node (lf 3424585) (lf 1153049058022850582) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1153056755543883812) (lf 1335429)) (node (lf 57728185999399) (lf 918817891967795224) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 6715398563727063498796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1130517866820010022) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828891648401540) (lf 107212047974416) (lf 9076689904751377694788) (lf 918828891648401540)) (node (lf 26941189365801) (lf 918821190502694940) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523106831) (lf 954858786031042606) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407344877742) (lf 114358605185036) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 810731505810817156) (lf 107213927071788) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508519) (lf 7516831772) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104419007622332438) (lf 1008911876090347584) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056427) (lf 13959299120) (lf 2056427) (lf 2056427))) (node (node (lf 4362330137) (lf 810727101253779472) (lf 4362330137) (lf 4362330137)) (node (lf 1564827) (lf 117658348077086) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 10403037198) (lf 6510338135) (lf 6510338135)) (node (lf 3506477) (lf 1153052355886694412) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 1153052357631524902) (lf 4630814725)) (node (lf 11745468587) (lf 7084306412609045069848) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768159698950) (lf 7527136367765052981292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129453998121) (lf 138004682096688) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 6420178585566483398790) (lf 83570400452632) (lf 8707908152260916215888) (lf 6420178585566483398790)) (node (lf 35737416572945) (lf 11274616860) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192783) (lf 105565196386356) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 90169885884436) (lf 1990771) (lf 1990771))) (node (node (lf 87421443301511) (lf 12885426211) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669463) (lf 6420223629252828135454) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034138836) (lf 112157702848584) (lf 15034138836) (lf 15034138836)) (node (lf 17249042656) (lf 127556503011396) (lf 17249042656) (lf 17249042656))) (node (node (lf 10625756967207314849808) (lf 9297915697060171284496) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 8389107765) (lf 6715398561528040243240) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 13288128539) (lf 17248821469) (lf 17248821469)) (node (lf 3408183) (lf 1153011674492731412) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 1098992666072973360) (lf 11208351879)) (node (lf 130303739125925) (lf 98966247473176) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 11543363628) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1071964473856475204) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5436219409) (lf 112163272884252) (lf 9076897090125446414440) (lf 5436219409)) (node (lf 8929043885775664726162) (lf 98961281417244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027423888) (lf 9298167918430513791028) (lf 14027423888) (lf 14027423888)) (node (lf 139104664461525) (lf 107762206408726) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7896026205551489900678) (lf 117653516173379) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638497305) (lf 8264925058224903012382) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 116561923440716) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 134154378182736) (lf 3244301) (lf 3244301))) (node (node (lf 99517145063557) (lf 9297969740255699828752) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 8264961092519480180776) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 2097307) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 9003074038853966594068) (lf 3178821) (lf 3178821)))) (node (node (node (lf 42334217707533) (lf 3187075) (lf 9076689898154307928120) (lf 42334217707533)) (node (lf 61026184060943) (lf 10201186328) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 810743597954924590) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 1130538760359821392) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 1008913529518686238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 1008911876090232860) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509764628) (lf 8265105215404137693238) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135805928128694) (lf 134151425392676) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1946329101) (lf 16912449603) (lf 1946329101) (lf 1946329101)) (node (lf 864792845495992472) (lf 864777997390446622) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321741) (lf 9298167936022699835476) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 17181868148) (lf 3211553) (lf 3211553))) (node (node (lf 127005338443943) (lf 112159850332176) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231151800) (lf 954855485617061928) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 1130534357884059662) (lf 15638241445) (lf 15638241445)) (node (lf 3440973) (lf 8781397866791225835556) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1071947978161651750) (lf 1335431)) (node (lf 57728186064937) (lf 10200776728) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026937276964839618) (lf 95669054717996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638257863) (lf 1130534359494672422) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863553039) (lf 107212584484888) (lf 1153051260133146692) (lf 43433863553039)) (node (lf 35737416622121) (lf 1008893184392282140) (lf 35737416622121) (lf 35737416622121)) (node (lf 100949364644900102929465414) (lf 117659421818926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 17181016076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087049461892) (lf 107213927350316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 1135023662652096540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038151) (lf 954868681635692608) (lf 14967038151) (lf 14967038151)) (node (lf 14020088513050675216444) (lf 16509747248) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6510092319) (lf 79170071920656) (lf 6510092319) (lf 6510092319)) (node (lf 2056371) (lf 1134993975838375966) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 10403102742) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 828740400520232974) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074183301) (lf 3228003) (lf 1071957873766367280) (lf 11074183301)) (node (lf 15772016811) (lf 92369177608216) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 8265006130714777223212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 1130517868027969592) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 783713206245908614) (lf 13087473688) (lf 1153049061915164752) (lf 783713206245908614)) (node (lf 91880723694654925561987088) (lf 94563234840604) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843418185) (lf 12080185396) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443662515) (lf 108861583835156) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782161559) (lf 5235081283) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 756691606333358110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15034122392) (lf 1135023662652096584) (lf 15034122392) (lf 15034122392)) (node (lf 17248813248) (lf 135253084520516) (lf 17248813248) (lf 17248813248))) (node (node (lf 1368227) (lf 7084324422609508073488) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 783718701655769128) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 13959913552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 7674674278363839266836) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 1071984262045827120) (lf 13356032135)) (node (lf 130303739076749) (lf 7822284261949826400280) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 116559775957036) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564993069) (lf 1130517868967493702) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 114358941237388) (lf 116561319460892) (lf 1153055660864077932) (lf 114358941237388)) (node (lf 64325255864357) (lf 1135006070465789980) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 138550545711156) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980596) (lf 129752439291926) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825410071) (lf 1597518) (lf 3825410071) (lf 3825410071)) (node (lf 4362543129) (lf 810734799580200990) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 123158993305676) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 130857453863016) (lf 3277077) (lf 3277077))) (node (node (lf 8412526040113757855906) (lf 100065222246416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 7822284270745919422504) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 747682759690207244) (lf 7315726437) (lf 7315726437)) (node (lf 3293509) (lf 1153052356423565332) (lf 3293509) (lf 3293509)))) (node (node (node (lf 81000834017453136398098436) (lf 3416479) (lf 1153035866164822072) (lf 81000834017453136398098436)) (node (lf 91277957943850287122169870) (lf 117657945423896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 100067235512366) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930401964) (lf 140753058881640) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46731190542357) (lf 13087522846) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 112155286896668) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443482325) (lf 1135007169977909302) (lf 16443482325) (lf 16443482325)) (node (lf 7986913337) (lf 101166210285606) (lf 7986913337) (lf 7986913337))) (node (node (lf 86441664369572064459407374) (lf 6198790635077291409424) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516147) (lf 10603790366) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 138552693194836) (lf 8389369941) (lf 8389369941)) (node (lf 3260709) (lf 1153002877862707212) (lf 3260709) (lf 3260709))) (node (node (lf 127005875364007) (lf 9298113855443775946768) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 954855487496159272) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 90170355744804) (lf 16443547845) (lf 16443547845)) (node (lf 3359055) (lf 1062939679261065252) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597579) (lf 3440987) (lf 8560172046994641551398) (lf 1597579)) (node (lf 128105521160357) (lf 6641539518842936737816) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670172895966150788) (lf 810742498443296812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 138001997414448) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370723237347941498886) (lf 878301993096364056) (lf 9002947965552190685254) (lf 81605370723237347941498886)) (node (lf 62126769446959) (lf 774711497837576220) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 11677859886) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 9529851918) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47830836387863) (lf 11677491246) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 14362001436) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650839) (lf 117660629778496) (lf 16577650839) (lf 16577650839)) (node (lf 141304224653533) (lf 114361557975096) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362313745) (lf 6198817656675055681552) (lf 4362313745) (lf 4362313745)) (node (lf 9224227824150015983770) (lf 7084324435803647606824) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 11141341222) (lf 14967038111) (lf 14967038111)) (node (lf 3211569) (lf 1098956382188994574) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3195245) (lf 1071964470836232240) (lf 1105927)) (node (lf 26941055082509) (lf 94568200896536) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 94565516771372) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638233256) (lf 891820488761327684) (lf 15638233256) (lf 15638233256))) (node (node (lf 26939175854093) (lf 107213926793244) (lf 9003083079038570184784) (lf 26939175854093)) (node (lf 91882494649641645356941328) (lf 11543085084) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62127843418129) (lf 112162266251316) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 130851816718356) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 112163272900684) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 7084324430306089467934) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 15033172040) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 129755660517446) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 774698308261478416) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091061) (lf 810740296735686696) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 15838961772) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1153030366190682132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476770955) (lf 3277175) (lf 1071986461069115440) (lf 11476770955)) (node (lf 1062944631225090188) (lf 954846689523990552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 117659287601196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 59930162339885) (lf 1098987171132375110) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1204243) (lf 138546787147804) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 963870381587218460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 1008906378532159542) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 11006246948) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 14228676692) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974297) (lf 98966650126366) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 117655261069390) (lf 1826971) (lf 1826971)) (node (lf 3440925) (lf 130857722298476) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 864770300809052176) (lf 1368103) (lf 1368103)) (node (lf 864796144030826654) (lf 954855485617012776) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315693637) (lf 1071941932861472780) (lf 7315693637) (lf 7315693637)) (node (lf 3293511) (lf 9002893895968383074326) (lf 3293511) (lf 3293511)))) (node (node (node (lf 95117487743109) (lf 3539325) (lf 9076843020541638803512) (lf 95117487743109)) (node (lf 131403384938639) (lf 1134990677303492632) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 105564793733166) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929839) (lf 1108016358472204398) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 83418980840616371454885892) (lf 11275624488) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002857885867424759956) (lf 589852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416725) (lf 918839882334961728) (lf 16443416725) (lf 16443416725)) (node (lf 1693418338862825528) (lf 127554489745446) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 999903581552459926) (lf 684626313432203280) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94905178124558540946620442) (lf 112160789856286) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 14362214486) (lf 8389369885) (lf 8389369885)) (node (lf 3211559) (lf 1044912086343614476) (lf 3211559) (lf 3211559))) (node (node (lf 8486322021408760414342) (lf 9664593936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 117659019165736) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1130531060825522212) (lf 1892455) (lf 1892455)) (node (lf 3539279) (lf 8560118002699601379364) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 1106053) (lf 3424597) (lf 1153029267752779812) (lf 1106053)) (node (lf 57727112241189) (lf 810731499300290584) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 11275206696) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 1130538757407031332) (lf 7449927751) (lf 7449927751))) (node (node (lf 918813498284261508) (lf 878288798419763216) (lf 1153056756886061112) (lf 918813498284261508)) (node (lf 1071961176664260750) (lf 783713199668314140) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 963865983540903982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 9395634188) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235077) (lf 918828892922937388) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772796967) (lf 112157702848540) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672326) (lf 112163071557696) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007731) (lf 12348489776) (lf 1007731) (lf 1007731))) (node (node (lf 4362330141) (lf 756683904920027152) (lf 4362330141) (lf 4362330141)) (node (lf 2056381) (lf 9298113863140357341214) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 16912449648) (lf 16980353237) (lf 16980353237)) (node (lf 3375405) (lf 1153035863212032012) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 8781587019075087368230) (lf 4630618117)) (node (lf 127555698237604) (lf 86871619387416) (lf 127555698237604) (lf 127555698237604)) (node (lf 56630687948871) (lf 819749697698054188) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 138004547862576) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 954846689523949592) (lf 9076870049835984470086) (lf 96217938927759)) (node (lf 35737416605713) (lf 954855485616750620) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 864790089736650804) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 134149948997646) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 87421443301523) (lf 107215269249088) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802505339063) (lf 917532) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430150809) (lf 12885819456) (lf 14430150809) (lf 14430150809)) (node (lf 9445872513899808129212) (lf 17181376568) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6510092313) (lf 8264852992934283558928) (lf 6510092313) (lf 6510092313)) (node (lf 8389140541) (lf 774711502401011752) (lf 8389140541) (lf 8389140541)) (node (lf 17248821471) (lf 16845832248) (lf 17248821471) (lf 17248821471)) (node (lf 3506485) (lf 9076870019049658892302) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 1044949469739221040) (lf 4764917767)) (node (lf 90673421238059478307651620) (lf 810731500642664472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 112161729380396) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1044942876092203076) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288473613) (lf 4832387100) (lf 9003074085033454960744) (lf 3288473613)) (node (lf 16308936883) (lf 864790088797028380) (lf 16308936883) (lf 16308936883)) (node (lf 101553901283135817486237712) (lf 116560312827956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 68727329169461) (lf 91269531746326) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7895918115861830975622) (lf 1135019269370642508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 94568603549726) (lf 3825655833) (lf 3825655833)) (node (lf 1007691) (lf 1008918473160114252) (lf 1007691) (lf 1007691)) (node (lf 3547567) (lf 127557308317776) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 95667175669776) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 7084369471799921393704) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 16846323828) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 9003056024455457079316) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155085) (lf 3473785) (lf 140753863868464) (lf 1155085)) (node (lf 26941189349415) (lf 112160387203096) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323595) (lf 11543642156) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 1130533262801600592) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 878296495940796446) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 105558351282204) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879364) (lf 8265096208204882935862) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135805189939383) (lf 127554355527716) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 106115288703129) (lf 864777995108745246) (lf 106115288703129) (lf 106115288703129)) (node (lf 1663131) (lf 16912449614) (lf 1663131) (lf 1663131)) (node (lf 3440927) (lf 135255903092846) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120685952352403462) (lf 9664266256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197728441) (lf 918826690477129768) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906709733) (lf 882790748645785614) (lf 15906709733) (lf 15906709733)) (node (lf 3457353) (lf 9076870023447705403414) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 828753594659766310) (lf 1597573)) (node (lf 31339370061861) (lf 963853888912588824) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115943859833552900) (lf 7084333445201925619756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 1044926383417786406) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 918841536031588368) (lf 9076734940747651481668) (lf 1171471)) (node (lf 35737416622125) (lf 86866653331484) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028331806735) (lf 116559910174766) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946281) (lf 127552744914956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954846693886673028) (lf 954870334929666092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 65424633258007) (lf 639004) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430134471) (lf 105560633098304) (lf 14430134471) (lf 14430134471)) (node (lf 2072701) (lf 15570108464) (lf 2072701) (lf 2072701))) (node (node (lf 6509813785) (lf 864770297587531792) (lf 6509813785) (lf 6509813785)) (node (lf 2056383) (lf 1008893185466564638) (lf 2056383) (lf 2056383)) (node (lf 6510338127) (lf 16845488142) (lf 6510338127) (lf 6510338127)) (node (lf 3522861) (lf 7674521152677973508110) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 1153056755678101542) (lf 10000375941)) (node (lf 11611234443) (lf 7822176175558769311768) (lf 11611234443) (lf 11611234443)) (node (lf 126458200121538) (lf 864785691690139692) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047028777) (lf 134148203610139) (lf 7047028777) (lf 7047028777))) (node (node (lf 711647915559436422) (lf 1134990677303123992) (lf 8781695128555888640080) (lf 711647915559436422)) (node (lf 62126769446953) (lf 783720896249823260) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412305) (lf 954862082686779444) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986913395) (lf 91269397528596) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985504407) (lf 12885450816) (lf 100615985504407) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 6641584558137745408030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159665344664) (lf 13690830920) (lf 123159665344664) (lf 123159665344664)) (node (lf 17249042624) (lf 129755526299716) (lf 17249042624) (lf 17249042624))) (node (node (lf 303139) (lf 92368640737296) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 7084333443002902364200) (lf 4094009373) (lf 4094009373)) (node (lf 17248821457) (lf 13288824902) (lf 17248821457) (lf 17248821457)) (node (lf 3424567) (lf 1044916484390125588) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 1107999865461932080) (lf 13355835527)) (node (lf 130303739125901) (lf 7084369463003828371480) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053954476615417994) (lf 8265096202707324796972) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 1130537660042870852) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750796) (lf 5235040284) (lf 1153055660595642472) (lf 10035389090457605750796)) (node (lf 1482805) (lf 954862082686615580) (lf 1482805) (lf 1482805)) (node (lf 123159329734800) (lf 123157382692916) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664461493) (lf 108861718052886) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026205551422750854) (lf 13087146062) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639465) (lf 783713204097630238) (lf 3825639465) (lf 3825639465)) (node (lf 1810643) (lf 117661435084876) (lf 1810643) (lf 1810643)) (node (lf 3162383) (lf 135253889826896) (lf 3162383) (lf 3162383))) (node (node (lf 99517413499013) (lf 98965710602256) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 100066832859176) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 2097403) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 1153051256911921172) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 1153030368606601272) (lf 42334217805837)) (node (lf 61026049777679) (lf 8265096191712208519192) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 98967723868206) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598604) (lf 140751448268880) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1220629) (lf 107212987826206) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 105560632983580) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916741) (lf 117659958689846) (lf 14295916741) (lf 14295916741)) (node (lf 1112522164304265398) (lf 135250937036836) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663780156267462668) (lf 16913031292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 833265998702641304) (lf 105563719991326) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389402717) (lf 123159530176596) (lf 8389402717) (lf 8389402717)) (node (lf 3178789) (lf 17181884534) (lf 3178789) (lf 3178789))) (node (node (lf 127005875314855) (lf 79172354031632) (lf 127005875314855) (lf 127005875314855)) (node (lf 140750441922748) (lf 92366493564968) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 1130534358420930582) (lf 16443613413) (lf 16443613413)) (node (lf 3457357) (lf 9076545771971115532324) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1107976775717486630) (lf 1597575)) (node (lf 101716168335525) (lf 6198817661073102192664) (lf 101716168335525) (lf 101716168335525)) (node (lf 954875284410613892) (lf 7527082324569524437036) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257831) (lf 1130537658029604902) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863536651) (lf 878288798956634136) (lf 1153052359644790852) (lf 43433863536651)) (node (lf 26941189333009) (lf 86868935032860) (lf 26941189333009) (lf 26941189333009)) (node (lf 100948774286038799349235726) (lf 1008901981559586862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856913457) (lf 81373390077966) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087250813060) (lf 11543273516) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407855638) (lf 14227767324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038103) (lf 9298113881832055013440) (lf 14967038103) (lf 14967038103)) (node (lf 14020088513050138345532) (lf 2097200) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1946361873) (lf 954842291477118992) (lf 1946361873) (lf 1946361873)) (node (lf 1400987) (lf 10604118046) (lf 1400987) (lf 1400987)) (node (lf 6375989279) (lf 16845553686) (lf 6375989279) (lf 6375989279)) (node (lf 3506479) (lf 936826793187737614) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 1098979471933243440) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 8264916047727113371672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 864785693971841068) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 1130534360702631992) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 783713206178758790) (lf 107212987154460) (lf 8781713142954398154832) (lf 783713206178758790)) (node (lf 91882494582086001678942224) (lf 963864884028997660) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535388905489) (lf 7822338320538517733428) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880275) (lf 114359142055956) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 589891) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 92369580261406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 14227767368) (lf 778333) (lf 778333)) (node (lf 141304157438144) (lf 17181474884) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1400995) (lf 7527046280379342618640) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 95668786282536) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 16846028880) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 8560117993903508357140) (lf 3391803) (lf 3391803)))) (node (node (node (lf 891803995751956615) (lf 3506545) (lf 1099005860212703280) (lf 891803995751956615)) (node (lf 130304812884109) (lf 8265006119719660945432) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162573) (lf 8265105209906579554348) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 1044943975603830854) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114358941237388) (lf 123158389325852) (lf 1153055660998295662) (lf 114358941237388)) (node (lf 64325255864341) (lf 12080021532) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 864791188845625398) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513849524) (lf 135249997512726) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3825410069) (lf 1008922877850550356) (lf 3825410069) (lf 3825410069)) (node (lf 3825541145) (lf 7822230222052832739358) (lf 3825541145) (lf 3825541145)) (node (lf 1827027) (lf 13691125836) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 134155988795496) (lf 3162391) (lf 3162391))) (node (node (lf 8412490009117514285188) (lf 7527136352371890192400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 8265006128515753967656) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 85221546786828) (lf 7852597349) (lf 7852597349)) (node (lf 3342661) (lf 1153055654958497812) (lf 3342661) (lf 3342661)))) (node (node (node (lf 95117487743115) (lf 3441021) (lf 8707908139066776682552) (lf 95117487743115)) (node (lf 96218744414351) (lf 1008889886931681304) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 7896071250339426730030) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 1130534364192292972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801155093) (lf 878296496611885096) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 5235081244) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832803989) (lf 12214730806) (lf 14832803989) (lf 14832803989)) (node (lf 7986815033) (lf 107763280150566) (lf 7986815033) (lf 7986815033))) (node (node (lf 105014031999119) (lf 6420151563962208682000) (lf 105014031999119) (lf 105014031999119)) (node (lf 516139) (lf 8265060166213724373022) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 9298167937122211463254) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 6789140486433576091660) (lf 3309861) (lf 3309861))) (node (node (lf 6715398561535624495238) (lf 116557896908816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 9298113868637915480104) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 891802896575283236) (lf 16443547813) (lf 16443547813)) (node (lf 3408207) (lf 1071946878650023972) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597587) (lf 3473755) (lf 1153029267886997542) (lf 1597587)) (node (lf 101166412513444) (lf 7084261376612771282968) (lf 101166412513444) (lf 101166412513444)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 138002668585008) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365067) (lf 878307490654584856) (lf 9076734941847163109446) (lf 87420906365067)) (node (lf 62125695688721) (lf 783718697226534940) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523156041) (lf 138550143057966) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722499121) (lf 107761669537806) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 47832447000599) (lf 13087653934) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 123152819290140) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 1008911877164236864) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224653501) (lf 127555697705016) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509797393) (lf 6346391609265000529936) (lf 6509797393) (lf 6509797393)) (node (lf 1548349) (lf 7527046293573482151976) (lf 1548349) (lf 1548349)) (node (lf 123160269340830) (lf 16845684774) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244337) (lf 140747018207246) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 140750642249776) (lf 1543626759)) (node (lf 59926672416805) (lf 783709905562746904) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 11543314476) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 1130512371275055172) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898509) (lf 107214061027356) (lf 9076870055333542608976) (lf 44531361898509)) (node (lf 1466419) (lf 864786790262095900) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 1008905279020580916) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329415253) (lf 134150351650836) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118208171532423) (lf 954875276826345539) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813353) (lf 7527046288075924013086) (lf 31339772813353) (lf 31339772813353)) (node (lf 778315) (lf 138546787516488) (lf 778315) (lf 778315)) (node (lf 3416479) (lf 130855172161606) (lf 3416479) (lf 3416479))) (node (node (lf 88253503491431971867082756) (lf 94567664025616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091053) (lf 7822230227550390878248) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 16846258284) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 9002947938064399990804) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624254603) (lf 3375481) (lf 140753326932016) (lf 13624254603)) (node (lf 1062952877763674252) (lf 83570400493592) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827885064449117683724) (lf 1008900882047959084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 1107994370387132486) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 138551552344092) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 100063074762780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 12214403126) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 101166076067876) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 14362001475) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719529) (lf 8264961087021922041886) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 14362001486) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 134156257230956) (lf 3490077) (lf 3490077))) (node (node (lf 30239724216359) (lf 105562780467216) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 1008898681950765096) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 747682759824424974) (lf 7315693605) (lf 7315693605)) (node (lf 3342663) (lf 8560226081394077073430) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112709673787525) (lf 3383707) (lf 1153049060304551992) (lf 112709673787525)) (node (lf 131404458745999) (lf 10201464856) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 95662746697774) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856700463) (lf 1130538762373087342) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516071190675) (lf 13087604776) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 112155421147164) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 7822338327135587500096) (lf 134704470204565) (lf 134704470204565)) (node (lf 206716105818168) (lf 129753513033766) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 999903581552459918) (lf 7822104113566684741648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564861) (lf 963857187447881758) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 138552827412566) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 1098955282677366796) (lf 3227943) (lf 3227943))) (node (node (lf 8486322024707295297670) (lf 138548129792016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 1008898683024703528) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1062939682415673380) (lf 7449944167) (lf 7449944167)) (node (lf 3178833) (lf 8707691955289546227748) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p31777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5340098148a42f06cc01881d28db70d5c1a98a448daf038408646798db616ec36b46758cf216e433a52158e0a15e403684630cbe0924909c8790f1721543c54d178d861b1468b478f8f961e3a901c1a5240548461158274a41f17e40ed453789620aac29b487384ea21cc43a8792a41b190c342520b80b60212904c6b10da905fe1c2837f0b3605fa0ffc3d907b607fa825c3d7065d3e5e07081469ee716dc2dc86849ee31fac43a87f6838306bc0128243038102ee7b880bb1ee6031c7cb46f180b602c2376c6ed0b861bc2824d04920961a3c82352078cda1cb2902d205032e06945915205a40629ea8dfc37d237e21c2901c19f142944660b391190ad148061e99166a33b46740c28a26a3ff067450a47af90ca1eba8fec6df14a10fce1f981a9034a067c50451fba3f6068c0c8819d140147ee7bd8a09030a287a7bdc18b032e2a2a05dc0c101763dea8fcc05b010d47de0b58086a3eb016c05751c5a38a411a7b8c0c3019203347b851f3836e08bc01051f18c221a0a8f7c3d307d147b600a85d0a3d7183c214c3f7085147a630d8682a3cf0fdc024842aa3cb01247a051e385860e728f0c0c31d45477e01b810ea3bb06d430e85d0a3b703a428984e0a3b30e142b451d78c3a1a0a4fac265016927364fa89cd0d82272a4fac6c30d8a27d23cfc85b0f3d475631881e323a71a2441c51d190da1e6a8e7ce6b0de639b28e6c43d1b65472e1168280a393139c8e3c877100f219440350f18e0a43c28e2d04d0de6413a8e1c5d10e161adc2b451c18c2218d28dfc87f0f6946f60d79153038946ee1e383e294bf28cc3178a5e90c721dc37f87418e82218a8dcc6df213d102e1fa840a8fb321b43ec51b78aaa159c24051b5835e07028d9c19d032e2962389c7050e2525ce4b9818712f546c60b9899ca35f0a0434347118e0a1c428d6cd9502a636428d5c705075a1c4a8d4c6110c65469638591a4a34f1d343b951a58d6615a28d1c6d10e494686070810e811b05f41ed80b481130224004808ca1ff0f6487f453b8d9a1b242e844638762197c38b417d82ce05f222fc45f0a76118a8cfc5790cae43c28ceca150e4f062c54d43f387e628440ce8a5687e7065c0d18aec822f162439341118222002c08b43f187e60dfc1f8519b806e105a3acc649089d10de02984368a4321943ac443787fe148430f8436a33317ac20a5197836a0ca410d81fca32b176c0e0518187fe4602165c2cb0739464e2c28484886b0ffc30a8434a3230b0c198518f8032051a8c6c3bd077e076a218c3ff0861462e1fe81b3007200828c4c4d70ad1461e1168258908b21b44224deb9bda37ac2b451858bf200e420c47d590421f523b8c86f0ee110c628d8430a30718548bd51818a3610d2071c0e307391de601a82f702251cf639e877880cb05ac032517f80c602ba8bec3ff086145ee1ff8432a2f3186c8bbc623050545b61ff916ca2eb07240105173892e1d0c3b451718c861a0a8b7c49722ba21c28b6c623086545ae0da81fe8feb1fd443f8822a2d304040838020a2cf08b4143516587fe10da8b1c3ff0c4610da8b0c1b50c4607fa3e8c7d10e9b216c3a6515f87720fba8aec87f0fe9456e3e98755908e1d5241fc85b107d1ea635886d28e8f1d1c3d451598b060ef48abc7090e4d1f3e43787ce901b188c0fe47f990fe20323a1c7430ff14556412878990ea1e2240ac815105a1ec28a9c7d510421dda8a8c589090d453e1db912c8ebb1e94432875ca29b1f3c437883aa297059c0b580aea2931b0c1d68714a28f18ac0de8ff2a28b190c33845a98b522bf28a1c7a510ca21da87cc6190d0520c611682828e93184c319463d8bd21b542e186328c7718ec2db863c8b5320c439590f9099216a43a451418b861724341513f8b6e16e4341513d8e8a21ea427c6190dd51cfe43986590e7e213c355513b8c562f9289cc6110c751d266a087492271214e3a18852a2170ebc885474982ce05f408c89e71a86065c53090ff0262337c69c86df076644c465a91230d860d04160887110e621dc3a4873f0e821eac43087a506321bf416e81dd0c4e18ac0dd822317c944e64f3818516e944de1db83e8a2470eac8915135876e44ce1b583e8a2630d9c8714831899220c2897c1b703720e72896c22d04bd44ae2268568a2530e0c14151278e120efc3368728a24b18ac35451018e0a4402891c7050afa1b0c38a5121878a440a3adc8750eb5447e88283e2a23b071c1dd8258a23702ac0bf511981d205f288bc7c10f4721d43d151158802100c2b4511389aa13aa888c4d50a15443e04181cf04c143be87786aaa21b1964124510b8afa196438b51098586441e11683bb0739441687687c08a6f1c141d886590d4e213442787490e7e1fd443987170a6e439a881c2c1062d44062be8714a1ff059c097817ca1fb17a431950fb8bea106a345c76f0d1321b43bd40b58d12170434540b38166004405a47c98e8e1f223ccc7470f3143e626490f91063279c67d819d15f91cee39d88310b6943e61ea90f7a1ee279a3cac8550f2943de5ba818515f91e4643f8790a1eb038401050f382ce05fa878c6a70e2e43be42790ed90ea21ca3b1c87f0ec543ae1f490e987020cc2873c53b093143961b290e3876a0fa23afc5b5107221b441847458e8a1d7a870c29d0cfe1aa286fc44b08fd437632683970ad1) (ReplayFast.packedGroup 6 0xbc40ec52c185aa178c0e152bf85860cca95ec61506054a8695080faa577080431d52b98c4607ea8a6c40b229a18c295bc025047a46d295ac5f703b14ace2db917aa56316dc0eb474f8102120a095c12b01d9026e2f681d6807f1dc441d8630800700fc3a787570006026a957c0490c1e2072956c04104d2180c8e852ab8bca46d48a9840ca55317e40ec52a7876e0fa4952c38b04bd4a8e2fc81d6a5431d543ba44898f5a0c5a241c4830aa212227f5c60f009209ac2458feaa53f09f430e916a944709f4511526989ee49a294ec36107d11d461278647252910a61e883ea8087010c214826d0ea14a6e16182f8a53308d42e852978b8219ba94ac05d046d4a4e1ea83ee8fa3177402c8027048201c43e8840aa52318442f38634a51f160c391431f863e052a946c58108fd4a1e08180eca4eb1784206526b8bd6106292fc5590b6148f6134809ca45f0f540bc522b80be021a913c61324bd27264e4834b13b13fa67f4820b1fe137e62cd817a89ff13fc3054df79bee37e42b4521f808209a430181e2a42b176431851d58c3645927f5cfeb23d5468e2f88418a33f44fc8d45195a28249e28a4c59b21e53fce89f863290b718448b8409d813a216c0f14feb8fbe1e140f14a579fe608247f54a238c3a07ea508ca571446061c50851218bde489a88dd11524e94436020921ea2171c148cf50dd8c06475243fc5d524d521d630c922a90df0ec490a486d8e1a4372432c3b1221921761fe928690ab057c91748478d2648f219bc049066d20de0d7919488c71c1423148358e12468a38cc7050e3107160d781c4837f06bc0df41c3835e070a0b7c16302dd103e1fa840e905b0cf4890417582ca05d20f3c1b103cd078e0d881e290570f6c88d481f8e0a442a3e5c70522911c563828714885b0fdc21647178e0a1c5a3d9c7cb0f651d863e587608ff720b441547f1905a1fea3dec82d0fe11e863de87a08fdf21543f747e790aa1f9a3a9c8550ea51f9643287e48f4b21943d247b990ea1ee239cc8750e711fae43a87ea8f7721fc3dd47ab90fe1eaa40dc84710b91d2e437874a800b21b400245b5906e16d240cc8350b69152e40f854a8f7720642a547b99036152a1bec7b906f91ede3dd837c8e731edc1be40058e720012912c71b0bde4892945c5c90ce14a2630d842e8853010c214523b809248ea181c3ff060507fe0da81fea41f06cc90741c18bbe07028edc40323b547ae02491ea8eb310043ac41178e12045a8cdc3fd233544de1e991368863014c218518d836646328ccc3fd23314606029918081db05a407646bb8e161aea11bc1b7046d07ee0da81fa83f306d40fc444f8802113a0edc1b303b507660d981d883ab06cc0ea41d78366075a0fbc1b503ed105e1fe8416883b0ff420e464d8e1a1932392c7090e491c8e3848722859b06e416644e1880613820e9c1b303a505ee0b3817a8303059c0c0417982ce05e2394c7090e5144061d9910088330ff420c441587fa10528cbc051232d458602a9160a30b0ff48c251278b12449a943c47508314a161c8838b06614a0e0b6899a8d0300842e281fa8b67049c01042638b661a0212ec25d0706098a8d8c0c12361475610591d4a503186c8bd527f8c8619ba928c5f124a144261eb91088f0b1ef43c2526b842a49aa93ec44d090949ee18e839ca4f3186437451d5836209ac34b91d4a3a7474c318527780c602c2926c1b52499486630f9218900b21d44025275a34a15a407484e0a4e701548b1527181ca15a2915d22b0dd110361fa840c83cb06c40f25229806e008240ec1b124512046283854b1022219440e526f809e4592936c5d90bfe1a5c318524d8c424932935c69d0c61496e029925aa4d313cc2b4483d90de20f23a7c86d0e9d48f612085dd08b219923bdc77b056d47460d891d090971a043c287bd1095048e2f5923c8007000c091523d89f648f23dac87f0f6a0df2933c21b0c7549962f3924e901b0b5c27280fa8853181c24984288fb706d4406441b87fa106a3a8c09d0ea21f6a931c6130c6947460f182bb0ef747443bd526187060a0292fc6390b761ba292ec3d1065e0e041f4475790da1d5a928c3fd24a10bbe17a84fd0db10b9e17782e7073919963208664a4b718548c052598b8a171c01047dd863e0e7219bc3f706220cdc91d87838f061f72928c03324a1495e23d846d0ad1495630b8638a4a71ad41ce525188fa1062419c86f106616d20fec1b503f9212630a85eb0c7120863ee868110422122927c6430ce5493619581fca44f489c38d822d223a19e2925c06701b548f61fe923ca493185c923c21b0c69488e911866ea48b179c3195243846a0e72920c1b10c1a0c440f2523f8d621ba291ec037083548ee0d8860f03c9465e30b9196a47317a491bc6170c6548d61fe85eb083548ce00380170bea13e420d523189f6043a917c4fd05ea044a3c1c8210f0548b62ac847ea457172434645178a2e144c2b4522984d6078a913c71b244b19c4911c5c90da543ee02a916c8c170ff487d442b862210ca19bc60b0a0a10aa19ac33507120cda092c03f02e60492910c5e90c7110ce0d88432a43f06c413481e30136216e3bf875190b61d4290ec00b000e051290dc007028d10ce301804503c910be1ff842e8607013c21942ff86060e0417f480d80aa203290cc519085d05362f586328293)) (q (ReplayFast.packedGroup 6 0xf4494e538b86be0fa29c4c6ff270f168c9c2c7fb10d14e0e31586aaa703071c16282f89227244c98cd31919f54df603e937c86930d2415783e2a6ff071c17c537d80ee00829bdc1c7043d4de62ac8484a6ef12049bac5f108354dce88f8714a6e31d1c405536f8d8e4d529b6c65726d70f8c8828716a6d3292c22d53678102036a9b2c44908b54d8e3158700a6ab0eb49aa4767879a165409086df02ea0c5c3d78766a6c318740fc535f89b603b29acc1f326af029414047618ec2202a98cc18715f948e63e4886a86270c4c0b9827092274cd49ab8d4326b234f457e891306ce32d4361836b17ca0cec8918d4110ee18ac98c4913876e2bf489b83e919020e241c583d119be244c9a2934d038e089c91c821ea68b35045f2863b2689244e2be8cb505820d04489852b1a6d4d7612c85f303b14d5e9ab935b9a7a4d660c48afca6af1cac9a583f119020dac6a0863b17ca18ac14c905aa6ab0b7c3d288770e294d4e31582b10d551c468778710a6a3071c9a6934f8e36096a9a6c1c705f54d2e1db932ea693077c18a4d7b8afa35ea9a3c0810992036a9a2c62b05320d148185343889212629a0c10905f94cfe31586fca67b01340104f898b763e2299dc6c10d8632ba133c26706294cd699a8a60a67321ec99bc7fb0b454cd60c18afca667020412f53278aea1f2a989c2f50cf14c462cd90fea61b0ee4997530987b64c4297ec61f085d45ce8d286d89af70b04489c3ad0d8e03e416f87a70f4a1d1443b816f0e32019c327825e902316bc40883b71226132424e932f25260fbc1e18d57164e350467b8d65193a2e5c22480991af635f42948e5f830629fa6bdc597024210848b981749ac703e47eb4d3f8b8218ca67ac2c1075a1b0c3e580f322860b7a674d0ed0f9531960c18b96987b019c0b7481189921274408872b1b0e30f46ab4c518aea1b0438a4c3d8af2319c23188790fde359432f857908924c3257dc6c12201204672f83b5099220442bf88351aae361c26488110afe397c1da88350cea149448986ed1afa319c67b865f0dbe3d82408c5ab102129c6538818317092b7e32f8b24902313246ab849d1226132472f9327261231942bc87050cea20441d8865f15be2bec6748d690dbe1bb47b04811984e30f46258c5918a22aec22485930dbe108426a816310212bee2bc86c10e3221e43f7846108be11242038d3095bf4bf4037844915f62b7c58d8b13080e164c36f842109aa116c28387f90fd131966b18d3f19ea31946b88d7b0892101c2b985930dbe108426a8507266a203a984c49d0992244c72f93271b0e35cc24e84c90a524c4c360930926654cd63f5845d00de2c92993c3b50e4a455c36586cf0d7a193c33984150b821bac9938529266735046b28d571ae629fc2248573080e116c3f6880709da03d45935327885e350467b8d651aae35cc6be84070dbe10848464e5f922633dc2648913264e160c39583b90e4a455c2f786730b9219142e087090db21bac2928d651a8235f421786df1cbd4cc621090a6a65f0f4c1f74e5f8842397c2d2932aa65b0f4c143532b89e215a2993c4c91aae4c9c6c35329823e0c5a993cd6518ce334c1d8865f0af2112424e86c30e3221e43f7930da61a1182992c2c10f694c8e1d4857300de4c8607c816ea623029c8a44b7386d60fc252fc0a7050d1ff630b81f88f331e643fe4a338dfa1d0443b491389920f449888cb1122645242d783ef07e20edc1dc836106be28cc33a932116e6297c583818316f1297e52f90c8a6432aec98fc1831685297e32f8b9503062c92525c7bd10f528ce33a8a4b14ca28cc53e8a5f14721b0c0de865f218e402498ec5f703a94c6e43b93198e821c0a5b9ca5f16e618bc555818316692dce57d818316e54c5e2278568a61721e43f7846092274c4426480d1262616bc489530384b208c433750e3806e468a7c4c5c90cdd32c61e8835921c5244e1e883ef07e20e7c1da83b707720cec1b0835f0cea244c57d8aab15762c94317865f1ea5244e2bd8f8912262f846588c3d1a7e1b0c07981bd00de05bc3ae82e29f1328e453e8a5f1f11244e489930300de3a4432f862f1809244e7478f5303064c2c037816d08b2028c2cd817d013e244c48a8eb91e5a04dc9145315806a074a989c4c91aad4c46982930f8b5e0fc2986c06f164d4c2e5a1806f152d4c2632f8c66a60f07a4140530586be18ea981cba70c5e30f2980c65f1f154bfe2f681d4a5fb312c6a4806f16193e26037865f1f114bee029917c9d8f0f441b083ec808f4bec02480471d8d4bee77c80451d9d4be62f292b6a5ef083c95b52f58bda46a287ac04b21e94bce30781e2a53f013494f477989fa1de2978c59d02f94bbe94f827d028202da976c2750f2a1eda975c04f25014ba601880daa4eb139493a49f58d1227d40f14a23809a288a973c5c90db14b963da878704914b8e2f591a8837f0b4c0df52cd8bf24b32970c8150a154b1601a92c4a5bf167487952dd800e076235ac6b50599000e0b98002a5b7014419481fc94d729ac2508a76a5b3203c28352d78066105a96ac5db256d10762fc803908394b4e1e89130a5a31e7c15b52cf8b9216e436c52cd8072106a28ac5150a1e15a2950d2a103854b2e27d919aa59317e442e44ff806e13fa42ec03310b94b1e230854b8fde152a40ec60910394b1610e85ed2587) (ReplayFast.packedGroup 6 0x5ac92c4843850602da420c169071a0e4c0b38147029e0574198400d9b4200346de47d182ce16a222bc21924a90af63cf82bc8847016405e8070801b0e141cb825f1b1209042b38555001a12146da845701961f42006c385072e097c6c482410ace1554006840508b2121c0b38b3f15660e141c68189030e311461685af07dd00361c2839704be239c0068d890482374c6d480371b22031c0b684231311109610082110c7636e2211d2811b5e06ec12081670b5205b40698dd5156a099413e84250846367470781e30d1607023e8c0db136d1e8622c87d0857321043ea840a801b37441008397071a240414185550aba159c2b1886d11ce00340078393057210146e98211041e36e46d286170bd649342e892210d750ae66c48241070a0e5c12f838d12020a1c6e086930ace15540b58167090e36a4423845910862acc59f87a1015e099405c8187057137461cb838d12020a1c13288e702d6059c6e88dc11bae36226edc7710f39375e3498241056e1e7441e8771108e07046e9cda9007236626e8c0b9015d24064808d99120237441008e0f042207ec30b8db89ba336244808dc10d26376c0b5816703821dcc3cf8907016e3632483c26d017a0ada482c61703f524062aa856702d605a48c58487070a0e5c12f8d89048236a422c8c4691cf36844738dbd04823622473c385072e097c480816b02d206cc01085bd03b64fd41c6816711ce241445e4901a7e60e141cb825f02d20e340b58dd31ba2376c4838901050606d40108dbd1bae377434989149baf11646ef49019bb636f4480816b02ce02dc0b4816b1bae06d401083fd1bcd377e1fe89150d2639326edcddf27e2376a6e8cdd327e60e141cb825f0ace05a41c6855502d6121c1fe8021036a0a0c6ea8dd71202377c6e88dda9bbf08f41208dfe9baf375c13682691c25375e2b3855d0aaa158c6ef826b1bd537560b58167016d374e9f98385072e097c2b38169071a15540b581671c4a375c7148df51ba6090c24383fd004206d41418e09120209bc05b8de29ba737d4121816902d6241c22c8e1b07fa00842df84189ba337546e88dd304d208fc48053f582d205ac0eb81b30b7a0082482d0e5030e24129f9c16902d64fcc01089038b8a240a9f9c5c70b9a1a0a483c16902d6241c48480209bcf059c486890911ce02646f384591ba1383e6cc82031b3937c67078211041637c2707cdfb0406383a481c5cb0d0500fe108803f106d24060b4816b1206240401053f1847e374a41ac587077a20d29eac1a927a94fbe17981d4a7db07a41b18224a7d706840d38970a7d304e409f802083df07bc11153e785ee4c623afc233050d1b2e1fe840108fd197636586cf0ba1195632e86550ebd4f961ec859d028205f29f1c5c30b6e1b629f0c3d9025e05e29efc59d026205ea9eec4970e86204a9edc59d026205f29ecc3d9027a05e29ebc98f0312268a9eac19f03262a2a9e9c4391e354f4621f8f5aa79f15d43638719238e444a3afc75f0c614e6e322844ea6af15e4985939aa2870e0c1bf81eb26ad0b8e8a182e2a63317dc0ed428983d6087a142c28907160a12231c56d2672118a2d4c5a926322dd29c1c2a527054f3626a87baa7831164835528583d24a1414153b98bda076a9d5c6c307621964389887710f21e943c593aaa74f03441434d358d861b1469a538f85821d9a9adc583278116a62d48d40a68b0f4c14153358ade1f2a437c22b052221ba87bc4df01d93ebe1e991329a5f12b44f145a98b5243da489c3b90e563b1a2d4d33516ea244c2d48c3e97c70ed41b383ec954b01340fb45a98b522a949978be31a5d3df6149822b0cb601bc1244d2f96e618ec05a8be50c56432a5f1cbe319012f76115809904e92a969ad872b1a862a9432c8bdd06ce18ec5f293b9196a4ec48a34bdd954a16a48f78bdc987b4e3c43b4be38cfe34ca5eed29d19024d1466f4aa5a6b61cac6a186590b520dac8f7935b0e56350c640822b05260ec457e881f10f216bc3c5924b049116a69ad838106fe0e7c1c183b9154a0dac1f88d4315fa196440f857d10e221e443d87630fde1d142d481610b5e03bc5e4cc3d01b516a608c85a9011e2f240ba83cd079e337c64081e9026a0a0c8ca83309793165c69945a981b2034c24e85a900ce34bc9ca8d32954b2a941da8be5274e32d2552c3b507724d6c19d836107ce2a925dec62b054a451c0e99217006a3df40b68fae954b18ec9e68aa517c62ef45e4857d0d860b049aa80f90a562f729e6c62b054a416a9e5c72d07e14f261d481bd069e0b8a9e3c5f303ad4f1604c879984ea1e6424c53c387a644c2973c72b0e4a455c2f792e70ce54f063959156a77f0f441f453bd8af21c5a9ddc22b25c9451e1529146a77318ec5f282a5276f18ac8295335a66a2dd29dac3b507d944064319100a76702643b347878f6a1e1c12353b18be607523d7c7051a850c4e1e6816506fa1edc3d7879506254ebe8a182dca27b4e6c89e816ea75b1b0c171453f88c214fc2d153ab854a06f4123837905b94ea60f48282a74f0804152862b069e18ec81853a58f1a1d140b753a38ad6168a9d0c1d50bee17cc394539f816a432a9cec22b052609229cdc65f0af21c629ccc57908c54e5e1ba82dca72b112423053938a624e462cc85b08e8f1d1c435538f900e13aa9c6c1f32095244e4898b74a53b))) (q (q (ReplayFast.packedGroup 6 0x2f46c846379b5e18dc32183370d0e18646e441bf9b1a01346ce8da11b72082c0278daf0c1e00f400381e30efe1e7c0df8dbd0fa218de6d7843d0d76239c6da455d9b2a36746d7855d071a0e4c2b18dc90672148c282831118e5109604d8e0f1735001600680051b5e014c6ca8da100aa3674134838d011e0e5c140874c837f090434e82b6800b023c263863f0f4200146da80d51002123410c8db9087a278a002c7a10c7e3684212826d1b821874132841f07ee362402c84c7001a001c1cb83850726001410b82191b7206fc2fc88e7083648cc12f84fb05fa076a0dfc41f1b521aec31b40058c3a00340288d951b12368401e80070ace0e5c1c28555072609646cc823d004a00146c881bf1b4a089c0918da921fa216c6e282fb1b7a121c16a8459182d06fe100816902be086c0878db909c613ec35d92ab1b510016012823d035e080406f80050ede375c0df8db904363692400cd891b42366411e8385072e096404784c71b6a035424689b88f431094006863f00a236540478d891b42131c1cb8385071a059c069817323622614146829502da267c4d18d9104b202f41f44425801a18fc0288d95011e36246d084c7070a0e340b387a103d6034c0b991b1130a10940b68d991b2202f41f48da507c2268a3ffc6bb1b711e86006863f00a236543a6c08f098e059c0698173134118fe20f808f1b4200341cb838d1b3a0a0402b82691b12131c0b380d3131626840b681831b22056c4bb4637a41a1e846de44c79b42031c6c444238b7a16fc01042d3887a10fc71e426381ee4f3a038c4391c8d010e45588d7030623b2006c0711b6a010c2288da1084618dc6dc800d072e05a41c2816b1b1236bc22a8da9231609646cc9265047a370434c848b1895010e0068da1084618dc6dc816902d636241698d99231636a442d8daf0872009c065816b02ce370434c848b0c0e010c2638d8d10021ffc05b87cf108a0994131840a85a736846c486371b5e108c6dc800d072e0e142ae8563037608f412c82d30402083c7078da5232e49346ca85231b9214149488c4909163702169c385072e06ec12c8d891b4208f4006842300e218dc6dc85e705a636448d4863e8d7f0da410f463f9b5e05a40b58dc109163104485890d245246da169c385072e06ec12c8d891b4208f406586371b5e108c0388db9071a05ac0b380ef0e9a370434c848b174226e4169884301a9131e34c848b098d0b4e6c883850726086c6d282f905a6307231bd183147d01c621180711b7102f60b4803505e2057c0864071801a0e5c1c285e700e20964319886d039218ea038c00d017a01c22e6c385071a0fa2249c21d0c75115e22b8493136a0a4c4ee4493851e0a744de44579362271415489c0829b179c69f8672817b179c23986730b820532038c74d1b82362400685e71b420e5c0b4838d02d6115c33886750c7e172c2e685c100421afc0388d9d050618246ea8d8d00b202f40208493247a08041048e0f27de3692249c493230636ba038cda10e9a00342f38d8908ae19d4338863f0b8205ac0b485cd0b96008435f8da900e218dc0b58169001a179c33885cd0b9600842e4821900763734890810b0da901c6228802703f6375410c821b1b1a36646d28059017a08f42f292f7234e01c235fcda91b820e5c1c68bb10d7e3634143826d18151afe22892bd1b5e181c92386bf043237d235fcda51b8a178401383f5070a0e4c6cc82fb035e08f416a92f7183e1dbc3bb873b0faa1afc2074c0b9b8a0e141c981fb0432086c6cc8da505f608f416a8c0a976336a46e285e11b820e5c1c2838d0aaa0e4c2b18d9d050609ac6ea8d8d0082323401a8bb11b22140417e8c6b1b4932366ce8d991c1e4adc608c68b10392ec610e863688af36a46e085e7072e0e342aa85631ba6115c6ce828304d637fc10e93ef258a37146c8850109ca304464682a5176137fe6d28dcd0e36371492286130dea3722635c4e505ae31aa6fac38507264bfc9fa803505f9374e6e092451b3217f430b86151b3a383c6d7826b00924be434581e2947f108c6dc4907806a4f9a445c2650f3e0ad23a6c423001a216c6dc4423801a0e5c0b4838502d61f4448384230e9a462c12c8dd28e9b4a0435dcdaf087636a2211c00d120e190c3e88da1072e05a41c283930ac605ac6f183fd0be2462c12c8d891b3236d411e802504224b5421e80cb0ee636bc3a6861b25d647546c680d50a32108c44584510ba2105433b86c90d75241e3e8816902d628fc483918b1bc736d421f8da8920f28fc6d0816b02ce36246e08d991b6a1a5c11e821125aa032c3b9879f120e0adc6c6826501b602b2636cde3153d28fe1c28397147e09643e88da1001a0e4c6c48dc11b321a5c11e821125aa1dcc3cf89071b1a37ac6d7843b1b5217c44738473006e10546c884f91b8a0c0416c8c1c947f1f446d0839702d20e340b5918b1b8236a434b843b1b5e37ac6c6828704da28fc100820b2572367251fc16b02d206cc1ff8021006a36445da8ac3039a31b407c80f3191a28fc293917c9bd70e5c1c6816b02ce02dc8bb83029bcf02dc0694dd38be2374a6f1d16d0445377e27c84149bbb012486e404380b202f424980429baf084496a4dd388e6493a6e8c64323b92ad619586ea936f1704339498982d2059c28d81469203073c12c48e78be211cc20c486d82d2) (ReplayFast.packedGroup 6 0x1da636f84d50242142a3b2c6210dd50c1e3b287690e721e5418353dd87aa44c290cc1df24314f3e77a8edb04263bf29dec73522ad4eae9d58f0ea71b04cc9c642eb87220bac12d52ef87760b9497753ab9dba081c779537981ea444a9adc3d507d94d361048ef6a67b3d6c1088ef0a60f4b6c7298178a5f310ec79c52f79e0a3c5c1058f5aa5e70b0c19752ef849a0e7296ac17d009643ca378c6f102f14b466d18da7042a36ea807c1df068a403a962c39104b14aae9558f04a57313842b452b78cfe358290cc34524314ab61e990e4a20f0f6c88352ab9de2081c7ad52a3874e1c52950c3a507462ae294cc10905fd4a463148702a503193c38d824703760bea93ac34319e51ff63fe9030a4b3041417c524782ba05f291ec6290d5506e60dc9120a46315349bc52298e1a08c41ce45b3825a16ca911c12726bd48860e38220a43f05a41629106a31702ac8c552199f2a2a94807520fa6921ecc43e51f7a1e6016c71e51ed80d61fbc70451d9878e0f245a651d3a7d205f28dbc44d1c7946c61c88383072e40e28d3c39107060bea8c5c0a9004145de07f8020a2db05f488c814aa2c70bec17e803503ad458642987c4988b19646225121858a008286ec2831ca60a1a225c44b089a08da81cd12f25320e72731c0310135395e018920a9ca701340fe4e4d858e0e72723c5bb0b6e1bba720c83f0ee5384e1dd8e129c7b05f48798e29809602c2712c0190295386e5cd91069c27096c707c2e50739382625293949bff0f641ce464d846219326fac353207112f632b84bd21de378a6f5c55f08fd378e32b93bc9bbf1ef43c64ddb845a096a636c58918d90276020809c9baf014497748378b1a4442169c5e3106d01c6169807084c70eb41314dd5814a03626e9c1a927d537261a793aa9b8b0eec9a64dc1805a4aaa18fc0e7063d36be02492f29313014c4c44da58bee4fba6ccc02b24e936561ff92189b1b0f548a4482b82ce20aa23cc5f308f1362601c92a29a7f0ee49ad4c8d8072483a636c70908e611948ec915698d70f549ed4c49a30a494412c4c41877a042436882fc984f07a482546558cb61952606c38b06fe096a605c29d23752ec61eb9306974304bc1ec832e97370e441c081c704b528fe141828700b64cf2510c4d10901045e3368116860f0c1c1384479806209540ed431b88d611e42b4431986360dd418c4a1b83fe05f24fac59309aa4f7428449b99d363a741058ea2936b05a40b589b49367146437649798bde488a485c5af0e5920de16c81c290030b3c33c47d1800e45ea3abd1d303c51aee239866e824b012c05b40f1830e340a011cdbd0d76008c4dc8db88047242c3e880051b7a49446d48da10d760ffc4d9816b1bc611dc0688d8d004620040458d9d0472095490f8d990efa00b43b888368047242c0028dbd24a21f446f180d11b1a36a42ec86270172368435d89b3072e0e340038023005e00c49408d911b323704143869704da31b44bc81c301e603c44fa92ad057636743cd862322c61d5c8c08503024a36524fac167030e2d3a4bcc1670ede1dcc344879f243e0aec6ce83e10332061c8b0830b1b4a0d8c50d490b8fa200146de92511b421aec4d989b91b72378c23b890b0112001c011803104724a046f58d99106e37046c687730d2e09b406092d08d7736f40b38979000a494435d85a885a70b4c729843b1c8125e66dc8dbd0bce48dc6de85e7235236844bc8007007a26cc6de816b000a37046ce9251103a36a44fa877d08ee1dc4045823904aa3664500c02d0bca46d24bcc9b31b7a36840069251140225e44fa4a019b7a179c436863293eb36bc6da8dc11b52367421c8fea93c7005c8f649c58342065450049bd831228224bcc007001a179c23b92450b8219cc03e8477099925c64b8897901ea26324b8c0f901ee25c24dcc615248926d60d980310041102e2ec840a936736f495d8201000a36846dc8973042236624b9c03112e526c67078da092ef36944bb8db8856f00dc15b49a38d2a34c24cfc99f1b71268631785a8933f36741038d9892ef084c6cc407180e2398a4b9c5f304aa075a485c47723ed01c60388e5691db47ec4b98970884705a40b5842290b7178c16c92a0908b17d46ef4843872e0e140b58087011200c412d480182d205ac0da805500411e86017808a891f159c2aa816b01120214019847e813b09bc304848f01391dee294842e8e9b1d345b3818314a51d360cc818714411a1e00380b68c7f06245b2455d809a02da263cbd71552061c59944258afa0ecc38b430b80aa4ae215bc169246107066eb80bd9bb60ada002c00d000a36340268d9d0096365405e8687038208746d2830b1b1236842ae8dbd04820e141cb825f07260e3419784c7136602946068c27053a0fa461141c1801a001c6d080051b1a013405e8385072e157412f863f007a131c6de8d89048210940278daf1b3a183c6cc81c113ea1dba343c63b017918fe100809b1c1d10966ce8da1072e0e346e0828304d61a4c21282010c6d157605e800d000a3634027804d1b3a012c6d08397071a179c31f8dc1050609ac3a4855c8c7f216c05e463784d61dec40e41bf814a1a1a05ec00d000a36340268d9d1b42131c6c481bf04d637041328db90416012c6ca804f000e0e5c1c2863704be36f4120869d1b3a36846dc820b174e2aec111822502da)) (q (ReplayFast.packedGroup 6 0x7e40fb85b725b950de1b09436a1d70d7c87547698b2a1da2a1ec3632879488e080922285a700a416952e7872e008c327838504bd28fe2c192e6836f06dc51f535187764d42a67c21104064092a66d4cd116e066c44b54cd8312063c44a54cb9536066c51354c7a98e285c0cd8a82a9930f1c1e28c74a98f06240c78a02a98b08541078ee6a9870dfc19954c18022001c0454681836a1a02095c0ff0255017602e839c9c8317ac72054bf91aa1b0446f534da69a3c62a5ec4fb27d552ee27c82fca97301447cb54b787ba0e72a5ac05322c952ce0088007010952c631185d0a95f3c6421d8f1aa95b3c3c784843b1e1552ae1de8728a9530a4461c42a785360a9c60a54a787120dfc17d54a581ca043aa51c2031df54a1e26d9286a927066c4424dff82ce37fa9a4d3492925474613591d09c8300cc20d46639c82198a095c4df0255466e8c28415233617d417f54a18bd217b417d51d18c124742a4fc3650e6152762b8856d0ad62c02a4dc7410e010bae1dd82eaa9330ef432e8728a8fb51f406480cd1d0d4f3e72686d2a6934d2410582151de94d2677e82091e3d4ae61628395058e4ae2995c07f00414a1e162928682570b140954fe9829203b227ac4f526552ce61b48b39043e06cc7f44a1f943e06540d08a82a2ef15bc2b8856b16293ff61c480ec943f287c5984fe9805e45da31fcfe90c7e2b927f4c19503422a3250fc1891545271614a93aa937b27144de89c5143e066c54549c5834e27124dec18f1379383e2f884149ba70e241bf830096570b141804a5796564d22515c00d0ad10bb61768e0e931f28ac1a18a2c841b263c1068fe9040e4f3a106c98f041a4f3a4c7c98f1e3e08149e7498f94ae3ff24bdc5a11ba60fcc4c7819b12f5525e2fa86d2a92b2e6c1b48dc4a9273bcc787820d1e0d52468b285c309c14bce16292f2a7af1b0488052f381fe03b2897c04b009a4bca4c2d3d527ae06840ca8984a24344bc890839ca4430da4910548f8b8616dc36946bf838e1afa9a4cb3116920a3459e4b3986d2089492d8160965b0f2c9a44b2b96722cb41478b2a96730a541508b388a0f16342834e25802238929abc65f07624d5a139c28d04e5503ea0787ca84e708ac139548da8364162a45cd892762485c241548986c20fc27fdc1bd054a3feaa43cb41030628daa42ca7b29072e4c0c18b22a6ab1b0c9aa54818cf202b4833431d873a0c74140547b8bce45126b6c5f70da902b60568d6d199902b6361947a802b005405685d0a8ff17cc0ed547d9d1a031c786543f9e3a032474453ff80124ffa4f1c009000e02ba056c9e3003a02b2907c369039a087a8afd20f164606140ce8b931a460f548af520fa41e50be691819d1645483e6c28b23030a065c5c98a7b07aa31ac5f18ccf28fa0edc9a58b731d8e0fb464d8c0319e650fc19d82c1285e506c907547d9646065c53d818517260f545f18ccf18c60fc46c18d8506d637246015321875615dc9904f8782c6059454a44cf899e3e1aa1ec12928795046a08819d03222a52a08caed030a2daa882d10523754ed61b293b4a3a716748e944bd8c5612f298ad315282151ee3608cc28e271964389547984de406216fc3a105bd51de08c882ca8eb0e9c38b54738bc646d28e1c4df01da0e542b451b78c3e470a6c0c559236d354e11583a90e711c4e36187128e330eb438c4d51a1da378a62fd13f24fd31166228d5318c2196c6c04c4598be195c6224c5f9aa2317a08bc3bf022d51c61df839c974307a41b18ba084cf099c3da546f8b0a1344242546d8bea1b62a35c2590c86006e2f9866e802b006c00a80aca8d31b7c37f546789b20e72a32c4110075150613a87990f26150439c54638b0a15a423685009adb1b146b6532587964c92a30c3bf0cda508c893545f85820b72a2ec1e907ae20c2a2dd3db0dd9516600c800b010d515e396934aa7170f449c55455875a378aa29c1c9044d5106a208c9a8ebb03e43ae54518392020c12e513387aa44caa27c2c9066551361ea83b707dd512e1e28cf2a893193c35e8728a88f1bb431243eb87a20d7c1f5544581f21b1416f54438c2a1742a20d2b71b051ac635893e30dd550fe9f38c9aa87b0b2461344d989b61364166543b86be0fc2a1cc28307060fa2875c1e907aa43aaa1bc12f24b950d60f98280a3db47b443c543385920e72a18c5ed03b150be8918ccea85b17b412e536f8afa03e49b7542b8b6e1b52a14c1270599509e07382cca55300e495454258bd21b523aec75d05bd4d562be9354a847097c12d942180624ad2a0fc031005e0be2a0eccf328371b7c6bc541987460922a0bc007021d458e1de91630e5149660e69258a82b0ef436894138b0e1ca2a08c585090e157c2804c518c563144360931a9aa3197c6a8540f8a72142aa06c5ed0bd20bfa9f9c65927e5502e3d9886a836f06dc0da82829ef340cc7f882431ef150260f68284a4871c3492154078f1e2162a02c5c10ce104f609e81370041500ea008051050139363858e4ca8030a1c140861d03f946262c29188a7ff001c05853fd99e6300c0ef8c9aa6531b7c99453fb89ae494428053f989be15a29fbc87118a14fd6029814aa7e70ec412492130e3137fe1618dfea2c70bec2f99162a5cb0924972878d0a921ef423053f18cb61ca42c48d54a7df012c0a253eb8b0a11fa9f3c3cb19e5) (q (ReplayFast.packedGroup 6 0x188c8ee8db31b860a1c21592b280a7006c71b85fd00aa189ca2186110c2e014c15c442b891a122c6f642b99b66368c6e18d9f0c82122c135882123d5014e34f86911c46184471640278d22199200dc7d900a61f646d98027093a266415c801b1b7d0ae615c83ff0e1a1c2c0d98dbb1b86186c2e885f71b8e102e37994ba8573368c0138dab08a636ec348867b093a26642198399071e21fc6418be705720a0c968804f249a0c2e6b68bad1b950ae65f3867b07320e3c143830b190609b44d140278fb2009c6dd8053a88636ca013c0270e1a10ac8f48dc2804f368c6d589a70856009c2ea805508660ae46ec8d8b23ce371c02987cf107649b420586f3156a372a029c055086636646c980532585376631394fe90ff0994135830b1b3d10ae3ec8db2804f1f646d994431b761c348f4802721f6368c205c20b1b3d009e01387d90366392c2f98e331c7d009e1ff80550e1a15941cd855b0aa606cc013840b1c2e49b42f98e35236e21fc73f8d6d1cf5102e4858e30804f0154219883b0f9e10ac71389731bb2009c2058451003510ae41c868907fe1c342b2839b0ab6154c0d98de11cee17cc71a91b71c2a39fc21584311bdd378602a84330d2e2f824d3c7d91caa510c7328de10fb23954a218e6507fe1c342b2839b0ab6154c0d985f7236e35b44d34de19cd61bcc35dc6bb1cd91f663ec95011b6d31fe38691f08fb31c343ec91f10fb236ac63f84532a02266400d8a231ce131fea80899900aa006c63f8e711c461a7c6964c7f8fb2288e511870d07320e3c34180b50c3a0a02511c4331446367ca58820b1b45268e6f48de5041637823ecc7d92a0236ac4cc801b1cee114c71688478d3e355a3ecd501133236ac3ec848b00aa211c00d89a31ce1006e386870900351f66245870d0e1606cc2f687d912aa17423ecc5ed09161c3438486170cde211c1cc838f05061f62423c4530d2235223ecce111c4e1a641358c888dc309ac63f46538fb21a241fb81b12476211c370873b1812194c5f54ab58e16188455a55019216373aa7fd2d1296301542198be4a58700d496152c99a6619fc6a04055886618ec02a4999886615942a9848112e611fa02ac0551b7526066d9843b1b550fce1f9897b1302276c0cc8998a39b47346db405580aa4734a58843b259236aaa58c0551b654ace1368c889c9f1a64135848b19112ed61358bb49c671bdc3798e331ada393a73dc6f31cf501560d980551b5617e42ad83ff0aa61c342b2839b236e372ca2192b31b754b261378db6a5674b3427c8bad8de6371a137c43311ce362202ad4b10366015471a8d9f0e161c341ff85d10c36156c2a98565073646dc6e58433071e0e542188d9706720c440f3cdc31b3e0e641c782831b46082c5d64055a962014e2fb85f30b6e17641fa8303256600f402980551b2e367c6df8dc71b1e180c9648dc30c8209bc0f394bb8d76372a0f3c1b10d5e0c442da878503cd52c66dd9443836617b4a214bad84d62eb2a4fc26f18e938d6386870b07fe52c2219c433042e2a546e749b3a59a13eca5d484f8d421a5471644338866367a35dc70b2a1110ce35d88390d1238d46d194ff040235b46e386f31b96213c182832d0866365a427c70b1366213c6d992af1b851aee71a8da329fe180c100870d0aca0e6c2ad85530e1206cca828dab07fa17e435d8d6d1b8e175c37986311b96373c8db91cd1b6e16bca4f95008d771c3438486a10d3a36dc35d8dbeaa0b38d46d194ff2a0a371c38586f31b96373ca83843b1b66542630f85190dd1541e100870b0e1249b46e1872f06be213aa82cd6d1c69540e3798f60aa033234473c03907320e1c4734d6d8e161c241798d6ca9ff38d410e8dbaa5931c341cc838f0c3646be97591ae9c771a4c31b48e7a592239c12f4e35a9fe38ec6dd85ed0c66367c6d18399071e0e5430986110662372c1418e351b85510e386870b07fe510a728c0e102b6052a71fc70d0aca0e6c2ad85531ca238fc1ff91b69c772a5471d490b8e12242aa7fc627044938d6186826b18e92bb61868924952b0e1c1c7870914230fa439749a79cda1bdc71a4985930a50444d389db030e26624dec9bd14222a540c6818315d92a565b581991529390e721843d087e38fa721ce550876390aa7ed2eb050553ee2db86e89c6f1c3438581b307fa17e42e8487f8e1a21fc719926d23d238da43fc3ff0e1a1594385839b0ab6154c0d9887f236e174430d94fb0dee3942a7dd26d0dee39fa70bce7724da392a43fc5f30bee21fc30186f91c2d21fe43f86f91cf153e63458a00a9cf0ee4a734757841601243ab54f7847e46d2a7ac011089d53ce020820b04d21d5aa78c5ab0a2953be1948a1aa9db184430e82228eaf180c3ab54218b360f540be51bd8bca46f20e2c0290bc607128f3c2f32841211e30791e68573116401382b9108d53ae16c8fb4a9d306f41a68ff093d353a44f284b313d153a626084bb1a5946f68de840e93c312fc26289e0a82f004ca0b52c1810209728a9c02d2582454c20743ed876a529c1f64ba98cb62ea28e9c3d523a5539e3958724a9cb0ee439583eea9c718ac1a28702a9c30d9c9e5534185860d749a052a390c64a8aa6fc3b7253953764298828a9b70aa41f154d98ae2266aa6bc33d07c5535630a842ea9a719a43668728a9a3168439a8116987b4c9c3638c3ca5bb) (ReplayFast.packedGroup 6 0x23d24b1c9631302434437a907e93031bcc37c908692c7421486d86f7219d258621d8f5a92b3172c2de86710b0216ac44e90ba924f227c26548e591720624472488f924e223c45b49578a523b1c3764947924a1b7c4b049438036096a4a0c3ff07fa4244850843b216924ae47593d11e6d24a64c08dba910f006c1cc838704b522164438885032622da443c189110d22060cf888092230694a4948ef874e378a46dc8ef0312236a443c19f110d243e4f484b913c123ae1fe88eb1e8e10ec79548eb87fe0ff484492f9213123a621084948feb1fd42d148d78b4633a441248d58b0a1402462c4a308924c2a461c5770d8a444a460c10d0a0122fea578f1e84cf0b0413348bd89464e52458c62b20f122ae1b283f091473b3c76684391da110a61ac84288e430ed4390489f88020ff4336808122a122661d39372912f0eb488f93268d1b2e6c6e2455597de1554346472185860d6417e45558afe161c2c285530aaa10049348720865f0b0c1ac83d1065d1c862e585bd001e007444b88a30e4205b444f808b0cee3e2c455819b1132197c45848ab92c6197c488472191ae237c39088bd134e2344454c4a108c5228e44b85cb0b7a228c46f87210cee22f432f8fce9147225c007801d113e23ac045819b1a0a3dd244bc943119a066c45147218086227ca2688951a76235a346cbef07fe007c00783fd021e22fc7de8fbb0e4234ac44f85ab0b023f0c21c868d0b51223e49388e90332225a346cfc3111e227c1ff8fbd0b961714a269309114a122c3468fd4911f0ff47dd800f003a021c7ba84550192223a44fc043113e22ac0cc944d1255227e0d0819b289a227a390c8bf003e003c08788a911aa2254460804311ae069c46283d5297e1c841f748a9803e003c087801d1152230448788990d8222c42c488c31145243e0cd88eb0b121b044b148eb9222003c00e89431187022c0378f7491830ff47dd85cb0b7a16ac2c185811f8619dc7e784530d82251a454c3fd1f76172c2de88a90336255c2d585830b023f0c33b894108a63f3a45fc5cb0b7a003c00e88eb117e05b446084e51152243c0cd89570b06160433b89591282022c98048c1917e05b400783fd003a3e1404585810b12320c0cd8929115122fe2e585bd07fa235444a88bd09ca055c07b906b118222fc46281a711ae160c2c088df0cee233432f9094917f171400b83fd076a4cbc1b28359117e22e40fe88c303be407a475c8eb1a572254695804311ae513469dc1a7118934ae2c194be91d723ac07a8d3b113e068469588aa9a7751340218d2b8b0624a636088b091d723544548199030624a4a2688ea9a0b01bc44c4c8392ae03d445547218b1216f4007801d231a0efc39083bd117a022c46080f71f5a3f3c1218f7497df373c6e6911485f70c040af82fa97cf20942d14927924e227c0c188c4924f06340c388949097160c38484010806212a452c92703322292425c1671095245647a8091123d22764b7889d128a197c48a489d8cae1964484489b9136227445888a9112a2f7e160936e976b0f5496f4bad87160962511c3d32395287ea6f916a8bbf177ca7b49b7847e2802425c59b0ad1198e1ed93da8c0f181c42542bd8ee6066415e4043a99a010a029c5dd005a08fc3318052936700b48de49a78b1e23424d1c3db21e51b2e2c086ca9333122c4aa49738b4e16b42b4484b809209ac425881c91cf17142de863290ff0b0c1dd937e909f15f49b484249073214c351482187b605f23ecc29922491d5e2d685a722291b861da83ee8ca71b044a046318c6224f425c894e8c63128425689448c474d34784462189ca103a2fccb0716f2061c6824323864649ea2ebc6430c8e0a1a2eac5b7136d131e07b80f3154d12365df8aa101ea28a2219c6d1268110ae1d886590ade1c5a206d31128b5102e0c38199142d0e6e317862916690cde25c84ad1a550c368c280811b110c2e25984bf094e352215cca1f098d09be1f883e907721cb20f3c1e717fe18a45ef41e78c5618bc69d40cb805a103202ac58329cd014e11f820f2369006e219801b25520e1c1ca89b300a6006c71b843325520bcc02a86210196473c137801a8197006c71b80550c2e014c2198d8911ce399202ac053003610cc6c488e700aa18ec7324055861610cc00d92a905e6006c71b86190c26187c02984331b1201544738e1f1caa39ac7068e651cd2175c6ee40538866006c95480cb05e6014c6d98dc72886102c6dd40cb80a6006c71b85f907fa10cc38685650736156c1c78553072a06cc6d98da7288638d48db861b1b76367c1988dcb061a079a029c49d0e1a006c1fe870b0bf20ae48ee8e370c2e014c2198dbf1b4636ec6e18973109e122c6c580cb01b627ba15cc01b1c6e015415c8399071e368c6cf8dbb0c220a0c6e1848b0dc10ae602a8a231b46367c6e1820b1fd5014e00d8e370bf210cc0d980531b761a6c19b82b91b650cde6d18dbb07320e3c71a861b1b3e370c141820b17690ae6219801b1b12193c1cc838704be01541fe85f91c6e014c6dd869b0baa10ac02d8da30bfa1c2420f848d1b3e0ae410587570c3218c41328dcb10720cdc3298d97010238a2246c0531b761a6c219801b1b12193c1cc838704be38dc2fc83fd0e1a1c2c8ee86211b86372c2458bef25a2479c5d6442b9b4636ec38683990e160e3c6c794f31b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x84421f85fb113e485441d87cf0ee2032c0e184e31001227e30086031ec22ad470845fb801e39c400d870d0e1617ec73c889f0bfa180c2e881b51c21227e00d8e010bca00b490a883b0f9e1dc406588938d8a070a145d26700361c341cc8387071e224c30a88a5257a18cc14585e704b6368c00d8d9f1b36370c44f8dbe914b18548d7489f847e09ac3498c12913708fc2298c469127373c4858db307320e3c63f82831b6e367c6d18e4f1b85223e6af8c950cfe35f2446d2c9190122265dc83431775221669a933b19652206007825f04b6016c8ba484b801e0f5c11682c32212487c0b592e7283e008489794348eaf0ecc037913c8dd70e441c182f88383084411e81c08ca7003c03c932a8c7f3ac40a98eca898f131c516834b1451131e1a8835517751236263848c8c63285c51681871405173e00785f31ba1171600789b500190cde005921a86170c2c19b8d2c8967114425984a1066e34c2078c63f16ee03c4582434986922a140cd8a18869306240c78a04802f0e841a4400f8b8a259c007852b0a52005c471895d030e23d4988884b124a251c4b7834327ad17165cd80168b7b029c9f040bb900e1fb2021c0a707b6459a00fc3db14bd00762ce89a2801f24e43298967001e0074425888e803b17142de86330ca6259c021801f0a62166400e4043801e1cba00ecbef0b0216ac4a0801d0952010a00fc65312ce003c397801f0b36223a021c49f1289007e2bf8bee803b003c45288d0802f24c4007c00f0176259c6418016801f003c00f80bb1206480420080a7110a010a00bc0bb12ce222431888db110a247c00f83b7253a22044818017003a02dc44d8f9b053223941b585c50b9e1bac4818f911f4e2bb47d04631803e003c3ab80bb12ce5134396889f0c62223441185a2911b003c05d8967003e5134396889f0c62247c440915d12d6252c4aa867f2685222605d865312cd220605d8967123e22040b881891119220604788f5003e003c05d944d0e5a249c06c4757801e007c05d89670ade15c42b688cd113e237a007c00f11251a060ae83f0801f02ec4b3800f1101172e1e88888802b0d648c8400f803e240c00788850801003e00785c5002e00540fd86810dba31ac3ab8946802b003c00f83b706d644cc48f85c50b96173c2de8015122a17144b5829f1f2a1bd437b8f9d21fa3e62007c885001d22763159058910b007c1db89030b8a22141e9822d1f5e341486e4885803e171400b8a1e801f02ec4b3800f110a17142e78c6b0dd1226e33f89548cdf3e7ca3c906488030f4c418400f8176259c337801f076e02ec4b389030b8a16f400783e9226220c41b581d90c6a100444d891b056223e2200d0171ff24164103840091370a7c14b88fa912b0edc7d7488d916e026446848819222220444a401f91c602ec4b3819b003e22d2444c359257d11561098ef0880322240cf88b8803f115400f84008eaf0d8409783348d0302ec44289668cdf0f54442440385561aaa200c0bb09a1007e200801f08062dca200c01f06d617142de801707723ebc94e916b0c66089200fc01f07e20d9c2de800f03ae23fc48c896b1ff6248200fc5c50b7a18d405d89671272238c00f898087ff0a949d543fd8ade08de99c842a803f003c2de81d70802172c1ff801f002e173c1fe801d02ce0f543379131046e1a04a1b82cd073a0f9ca56820d11f623dc14988f88d970ed467482fa8cdf0f5448185c5014e0a1c917828507064b6c1f44653916a066c47144559272239c47580bb12ce129c25f894e880702ec39644018ab6154c200890b17dd100638485cb0b7a154c1fe8401080619c423f44038176259c2e587090b7a19dc48183ff08aa194c33789090d96100c11f8e1d091638b2201c01b0ab6154c48183ff0802100c701848b1bed1b2e00d8ee5047e387a337c4a11b6d194e4a8893d0cbe243222ac6311ccd02ee48185cb0b7a0ffc05d872b0b5a169c2d784550ce21b2c44e8dbd222a396c73b89991ccd115622a83b712060ffc05d85af0b4e16b439585c50b7a007c00b83fd003a194c3278023222a0e3c54a833b0cde50849238e3d1062492419492db02960d94292889b12522234464466f8b8a16f41ff83fd0c6624a42d446539ada1b2c4218555222911561db80bb0b4e16b439585cb0b7a35b4040866f0aaa1d5c0b3838d08aa0fa22aac3991285115605d83e50e56172c2de85ad0b4e35b4040866f0b5e240c1ff83fd08aa221c4188757249201c42d44455817616bc00b801d1a5502ee00b801d125616ac05d84552696513469544559256160c2bf85bd0b9e1b4c48183ff0b02172c00783fd003a19dc045889d12b242947c590d3212a435424584550ca6254205dc92b0b02007400780870b0615fc2de85cf0da616ac2a680bb1b1e155205dc017003a4d2c05880ba8aab172c2de8677113a155486a4d93887a3ca2446c1971119363e2e285cf0a521ba42e585bd0ce21b2c44e8f612912251a495c5c50b7a18cc5f785a50b3624ac2d44d8b9dca528c786492b87fa24aa6c4c20304223bf205dc0bb112535b600b800d222a0e1c1cc8d498036096269dd07507c24142695c0b701b134161b0913699d30e248984c838b1e2552214c3b508512e6e0d088e292c33cdc4b08f4493d30edc89949e18bb200b4108914c9347029c4d149a787060ca414049818312) (ReplayFast.packedGroup 6 0x1ee44b447e187f60fdc65747b992a623843dc81990a5222ca3dcc93711c212a41fd83f707f2257c2c98ce90fc245743fc84970a12023c08c8df90f711eee1fd83f919d2164c3dd87e099d30fd41fb862909521102668c0330c1532ee01f85688f73061c479445b8f724b62221c3f507ee110a05dc45b0176139a65cc629088128b6516841699670a741d384a30cfe442a657c7b9101e1422644c57d07ea0fec36084e6990715f41fa83fb15f61b048e44c7f832e22ca2a5c54b08b930f63dd93f69877195c2124c1f8d8215d42734c1d8d7a01525a7cb4f012a02445c04b4f9912024c5a74181916a06023dcc3f907f61ee260bc3d72509304e1a18347068229125f7c5830e5104f62cd813d02f92f862398e0e97730e8ca6d4af987ae0d7c9424a5d825e4f840b0809f01461aea523c9031119282e0538284907320e443c41f383e6291c50580f914b9291e07980f715f107ce5648a4701ea32ba0d9c1b303e518c60d9863091d706cc47548fb836623ea46fc1b311bd23d60d988f491f306cc47c484b8366212a440c1b31101194e0d98652801f06cc00748cd83662332464c1b3119104f60d9813c8b6706cc2d948b5836622d2400c1b310011aee0d986ba8cbb06cc32e4677836619da29dc1b30a7517460d985d0804306cc0104045808a49025cdd2530e4900e601c88f696ef08241078eda967315bc2c784a711ad2c162ab850095db3ba47a982071dfd2ae60ef902a956b0ef436c4a958cb212b42b790f0950b15bc99c932691330d2c44c4a6b87b606d20e5c1cb1bb529962c4872894c7073c0dc4a5f85e611e251fc2c921ed02f62ef823f017928b6003917c943f017c234875890c715bc36188630f9528661a886c326361c4a508c5e90bce1c8a502c3610dd927be20c841b08e311c423284ef0ad123de17992b491cf002c003814a8c6305a433b92e688172ab4601819b14690b2e31882cb1506102c59842cb8306063455141f387ae08b414081f30e120efc165867702d250ca165c3bf0e120f5c11692e7059623da126c01b049912ce2c388e6861712cc18547578af61d5a461c0f9118527960b391068c4300ac31049e1887e4be200ac3d1002910ce1de8432936b1624a6941c585b207121ccc38b0731236e23788da860f0f2c1834999840248624c0d2d522d90c761eb831c92df0ee451f48fd87264ae2389c3a90e25227e1a393289037006c97742ed80360bb231cd3d52821171e1b4925887330e6444f45bf877e19b4999426d84da3ea4134902c836b1c24a3841b38c72171c2df81b50366206c47e496b853a259e33f90648c73080431c8967036a06cc9d549678b8e08042df86350366259c101894092cf06cc0da8edb036a36224aecedf04063bd216fc33d05820b7a4acc2f506d925560ae837092a316a431490c890e708ac33f8873103d253e2cd817c929715d436092a2903718cc11146e390361b8a388c6590e2109b633d866f04da09ac7c94947845646fa4a2c4ef24ad250e7bf816d1f6118e62e385bf0c7125061058ee6847b3ffc819823d1f0124f60ab8eaa92733ad475984391d6d24c60b2859708924b1a495c5910b2e3582494c4a32685249e0e4821e924b18549374921898234bc4f244c1898212fc25389ee923f01b40358abc9237168448d8a6b14c9246e25684b914c52466143883b050124563ed8400810f0044003808692230f54a72490d82420d0436f83cd220523ee008800711f5242e2cd88e292130f6c8a4490387b6029c0bc48ff851e46ea47dc59b0b66028c0bd48f9a84223ac6c645cf845a173a47bc22d22ce173e140912d0b9e0962415c59b105523d62cd9149001e05f2129c3bd0e4909361268253073923ae02d802f001d239e36893fb28292396027917c91c7160426485b091bf04a4099865291b71914468c05f089d003e00790f4919b003c8e948c9801e52620dcc00f037122e60078b38916f003c890413d801e04f22d9c00f0b6522d6007918a914b003c81c489f801e46c20dbc00f036d226e00789b49077003c6e84801801e4fa235dc00f22d11976007865c8cef003c9be4603801e47ca300c00f23b914ee007853a8ba3003c2e84021801e00822ffd17b0bf7170422745d9a6ea121420b4565a61216a22aac4d508ff15d461e438f871e11fc60b8657183911fe32f865919710e3e65d8c1f0cb6334201fc7091b9e00fc1c3838f14210d262f3867085170d24a438ab8807f373c485803e8197006c1088d9a807f368c01f80cb0516155423f8dbb239a30fa23fc0cb0e1a1c2423f85d88aab00fc14585550aca176600d8d9b047e36fa2b2cdb71b76006c0658d9b04221a845d390fb04451556065870d0e1211fe2f886708197006c1cc838704b249442aa403f851636ec6db828b007e36ac21f86a10e1a11fc06591d71b85032e00d8d9b042200b42ec870d0e1217fc93689e1107611443e78771019628040e182390cee17bc3628dc68aa7029c2d4447f887e006c111847f1be608445f2447f887e1a841058be0807f36ac14585fb0aa6159423f801b07320e1c12d8801007e180430186bb1136114c61d823f1c0e2ad46f9489b9cda2ad470646bb887e1aec721480180360e641c3825b051637f444d8e64807f00fc21f8db6807f006c6cd869d0bba00b411f803e8bf7006c3848e671c0239c4350802d0bca)) (q (ReplayFast.packedGroup 6 0x1b0c6634a6b87b620c226ec3bf0a9e1374392895f22ad272e1168a6a898312bc26084c51a61265e01891f892ff05a49fc497192e2265c4bf80f313952dfe8c285eb041927c64f884a113d519263248b0380c6113a521ca4316052d2e914844e9607304c5814a439826290a0a1c14302760082521c3550696290a581ca4f06a2328255bcd1719561b046544a95868e2f1a534c2cd0b8607f24fac2c3067125b67a389e11e5506061ed818092d343ec975883092cb006426f931685130da40e3828892bf19ac36c4953859206d2301c38b25aa180a45ac59d07b643cc0be8139116924ce499818912a6266a4adc345165924ce49989a912a7067c499894d83262a6a4a4c56f0b1e19fc2d194dd224924ee33f8a6c8b6b1cf42da4933926624ec49fc1a9033e2bca49dc933126f277c49ac1a1133524ce635892fa406266c491c19b1305247603688d30e56232a48bc6eb269e0bfa489c1c7223a097438d91a691e7236c2b448f18d8a1c0a37ec62b26a6512437e48e18cfe484235bc6b701d21382463c66b0cce174204ac58f012a024e33f892880db27e4036809318ba0aac6be409380da024c4fc88d3076e231c7d78d7d05622ff246ed1410599231e03689f9192a0a7c6be486f90de2e8c1558bfa90df0ac41518c5880db01b46bf44bd8b764a2a036c06d10de2c72036cd7d0126232c4698b1d00da12f446389f8897b166c1e99247226d01b625e89f9016602d4036888f1f3512f658e89f9097a35f4463cc5d1a72207c3148659098643ba25ec0931196234c25e803f262236341ea8b1d076e23744708ccb19de231c5ef8d6a91c34c442cd81670b0238f4031806128ce15a246ec59b0b02363429583b707aa059c71e806300c223f41ce486f91ba27e225ecb1d13f223746be89f910de234c0498b1d076627e44f48d4f097a2ff246ec185171923661d9857d0cae47b46f148d393f2234c68e445d880e1172469c19d1639233e1a18c0a919735e445789f891670f1c45946558caa1992432c81f24262192437cc5d1a9e21bc64a48c799de0d0466545498a924bb2048c62b069e1c0a036c091169602545bf406b918e01b40358ab6918f310c0348b029033195c32c8c428cab20fc40c445b88b6106a1fac3f50ca920661fa881890670fd441945b587ea16d239dc3f50e75024e0498a74917718a438047dd87a60edc11687dd226d024e4fc8197163902460488093190d14de33f80950a6d22ce1e28c72915f067c58e48ad8b1e29a2454c3b11529229e25784bb1a8922862c78d5e91331b0498d8afa91231b0c44c4813954a07dc028922e901f172ca5c801490130f6c484817d024e22d23dcc3d9027a016c8a4445b801613821fdc629095243821fcc5f508290fde1dc929c87eb23841fa81a1125e203c47083f5033e066c2b8816307f60fdc1ea88b311224f6c4af87b912a60fe437689230dbe116c28388091cc2204c73e87e712d24bec6748a4687f30fd440783d511c2066c45993db033e22444a987b90ae24f842de808f123a25a433f83f8901f23841fa818911e51ee63dc83f490130fdc9448e608feb110c87947e59bbe4e723f0c67f079e2f7216fd11705bd1ee62c687b88f77163c45447b98b1e25323abd399051e441224dc4ad0b450fe61fb83f9093612b43fa45098fd62f9a221c0a3013e0082220c0a327b1100e0ef831887eb259447084410eae16541fa8403023a22ca201ccaf0eae16541fa812112460f4408c84030aee058c22183611d8e244c1c0896d0f720cca1fac4030aee058c65783f507f60fdc28487e1101e1c14402896d183a139a3abc8f30f7632bc20183f707f23634a10808f023227d44a944438f7632bc3958403126e25b4470896915f61d5c22147bb926e254c25489688f731c1436e845a8eaf43b43f144038f7224bc4ad88e10a5622cc201896d1222060c479440382c624dc201895f0e0a15f44b487bb12a5116e1fd83f708b511064af84038a4a256c65788a10fca513420188090a52110445380f512da245c3608756914314944ad84030a52110445388a1190623c2453cc83115d110622088090b32160c456849d0b6122860c184029013202463f48838e56045a404c5990fca238c4a447e58a4a256c220c403195e1cac641896c8807100c46388d90952233a201c403195e14941fa83f90882234c4638883115a15cc46e88090fce1fbc221845d1022492a221c3f507ee32e2220c44310121f9c1fa83f7118e110431488d88887100c65785250b32232c46988dd11061cac47144038a4a100c45388a1117624fc22187e3100a307c3f288ca9177228445385251176110c3f187eb11a60fd41fc806b0af6117245dc8a7115a22ec40488dd19121f9246ecc1f11b922ee45088a70fce110a450c5291142065c46348ad8ae632bc1fa83fb07f234fc02a864f0d7a02ea453c403114e24d449948a7880612dc255893a88071494201852911a6065c45344038806320c20187e510121f9c2018529032e0fd41fb88a1115a130c65c47e58aee32bc29483f507f613a427380f50d7a01544574403995e231c69684430fc61f944028851183e23743958d3f11b2045c3278629080622ea60fc3f507f6307a696c8c70956233a695cbe1108a1c8a49ac4a5126931fe63f8891030a238263fc7b9125e23cc635889118fe2382657c92f0f73) (ReplayFast.packedGroup 6 0xedc5338a7f142a29b42bd8a271b462a0432b8c3b10e221dc43c915d0f561d043f788bd00ce16a431488e90f7a24ec52682ed1481368e5138a7514fe38fca728a41016a0f4449d814914a21bb409086df1fcd1ef6361890d0e06294419d93be8b2b399453d859514ce24449848a7f147a29b450a8a411502128c1d9893b1b4516567328a7b14ce16542bc870f14fe285451e8a6d147630ec03788c48b2b29fc5138a75147a2a0453685951c7e128c3de8a40987b135461e4e7b92c216a2734c67701b5399652d8e651cd139de37690629ccb29fc53d8e771cc939e636f90629cef4c245209309016a0a7449d8f109ce320144614e6d8b264f32735c4b50c521a8a734d1ff1305399e1a18bb888bb15cc224849f08b939965138e6194b6061c50a4e5b869623fa72ace4f14d923a62c98449093e23a26d5c59d1b55393e25185970f79295652a842e9c870b0c1804e3f8e564c32714c3bf0e525054a11441d883a0982175c2eb2845380e1df866b0bd21ca266cd4a50ad12c061df8b00996f0c0c06c4b018cd6072a52ac8e50db5254e11683d712a5291649d8a409413282452a80f914891b6e30d90fb0509131e263834f0db5218e36f8862959732dc56580f7160132de07980f5196d025e04b8e02846f12b411b4cd799b2108466b4457869a3eaa153c2a708ad387e14e8aba9c030eec6ff4def87960c5a6f5c359253535262508d489abb170486e4d49897235720d3c2331c51025e0d3809693cb0eec1168d4913c9025e04b8e009b671b7c5e74095958a0254587450b823e1b7c2854d999c3e20a22adc3590586458a04bcdeb1c7e36642c681710ada1d0c2d083d503362c9c25c85a3104620a48ae87ab10a6156c571811f012e109e0538e1c812f2c3c2248b2701722b1405a8db30cfe2af44948495076e025c21383e906762b8c37686df0fb2418c88683188ab712e458783d502ce37bc2ad8ac49bdf36cc33f8abd076e0fa41af87d91559156e4d189030ab61f7455e8def0cb60ee41f4835f27062ab271fc7431c7d20ee05383d5076e08b489b92011446390c8a0913f1076085c6ed4e4b8886034a721c0a72806240a71fc19b163938de36f8b629c6b047c08e8b62914316344504e33895a2bfa123c1bd048d38c68b38677077e45042e747438e8624ca692c65b1a49389e3248e27089d38b62c78d108e8737b42ce89a30e8537b66f58dec96872d0c32f8b949c530f5c8f141ed83ea07b41b74e27846a0a0a711c0a1014a008270fc8532705387626580d89c2f12e42314e1599622b5a454c67f052622a2709d31b0f9538461e588728a7f0ebc037865b0a7d381ea6e87d88f1b01bc22484a10d864d5a29fc4b90a7e1e349ce4273879609ca3a1c74314ce380e0cd8b0a84e7077c13947438e86366e7018a408f7b0a4c11583cf089219fc9e2453f8ada1fec3de853e8e87366c7088e1314fe29b433f858f176a023c4948743105212e47034e139bda38460cd818f15362ed40478b0f164e163c33f89290e8620a45878e0d8942163c703c56d0b45380e0cd8ac49c03066c6fec1a5133537de0c78a9a9be706245134def96522c3c3dd8abc9bdb289c0c48a149bd7063c0cd8a9a95bf196c56f4de98cbe361a6f2c193133527c625084b9161912ee25d89f09bc315c45854c29839228fa51dc6570cb628ea5a2c6570cb62d12517c6570cb630a2514ca03145e03e45144ddf94c2101c539491f923e266c03789be85230a4414f8c669bbb24a433f8a409bb316841374db3894636ca534c00714d1137626b84dc98ff05a48e1480d80562032490c69f18fd130626089209ba30eec9c0413d87b204f260fc3a1183d18861168bb08bc3178431042eda26e08b41e992e7076e0bb2439c29310e5266613289989b9f221c709485b8052216a246c1510919212e1dd884a9b9701f406d465d877a19743924dc795de12b45734dc38cae51d26ddc58f170536de1178231089d36ce33f8d96995303d46544d978cb6365a6d5c80102f923fe1d188fe9b37366c6d3c1a7034228523abc3a70ead368e149910a9b3f19dc88e4d51876635443fb4d9b94b636660cd8af29b2f0a4c3534d8f98ce195c63442a7854e52a463e48438046210c97342099e4e082478b4d319a623b926b6c9c7053227f26a2c3b7271531261a0907298874614624825a8197032c6d1466f84da19ba372c6e50dce310a22ac4551eb534c6a678d309a6b183c2164d31a022081c823468b8d16177a697c2d529d534b61b5822494d3002c0e48a68932f08b41db89968e3b1c7433393169087193c4214b878d8a2e1a176c2ed04b1310e1908c429a2f179ca164ce98a9a48b251fc3d518d64f941b783e8827704ec51f4cb9844a4bd410f4caf8ae215ac58b4997a29e265c12d4cab87aa16740b3817d119a018c28b4ca1845a0edc9ae914e991315342ac8486990f16dc94b4915a5d62452641d04918fe42b434b90b698ff1a4c34e90ae81c705a40714941a6060972065c0cb1b7523769d58d8912823b6a300c3d3076e480451188dd228244fc921860091bb0f4c11694012402004c46e4c739e1a3bec1058f46841308247824c43a452174260fc3ad07562bc238cd3af0e3130761dd910e8a9f153c6f54c13a43a468214dc2b305363272464c58911912f7e181852297bb15bc2b88af0978f15c42b58ae89747))) (q (q (ReplayFast.packedGroup 6 0x20433683bf225a377c53d8d831a46326c05a8ef5253a4a9c96087f706d64b7460193fd05324052114c59504520c1c6d18e77051227a46358c0319e6360c64d941b0532282a114ce770b2a0c1c1448d8304524f0c1b3913119360fc450b87a284530c1c5c9822900ce2c8c67983bf199e0b041a0875d1ade161c18987291ac21eb464d93b305b51eb61168faf28450c4e5918ccf0682019c160875d1ade35542bd8d830c9e358445e87eb0f5a243416dc5271af108a61838d83164633cc1df87f7199e0b6c1d582c106824a9c8a7825d04be0dac64d92dd0452300c9fe82991c160c4a3fbc2ed06ce326c1f889130f47300c14c87fc85b70c1c97383bf05b608b41e98faf194209640da800b14d20b348a0840085b733cc667834105820c1c64d8b23199e0eac3278d550af6360c11c8d6112563bd42248099094612643fb915d0f461fac42687f3117a4d9473587d902da370416d4ecb8fe623c63a388f09cef0c1c2ca8ddf077e4a74691412ba7be04ac2214ddf9bbe0f7c1444ddf860e045c1ef87349bbb4f84097844106ba377a659c3bd25012ece36d917a82030b24080935e8e731ce43d6895a92ff25fc32948c9851e326a44fc2a1051e2eca213c65311910c1e6c18c63113e0a946ee83070772109c7d793c3199e18ac659863b1f0a414c98e93f099674ec4599c63b228d2aa690b80d2913f377418383b9084e3ebc601430798c6326c1838ddd084e227c1b392d305261ff66018cf30c56403c1a287fc913f318c44f8c9a941731ac05a8ef51ced227e6678ddd060e109c44f836118060ee405a8ef51ee24c749d88a651f0122c6315834f1d95227e6318ccf060e300c0de862b069e02d477a907925fe4002183c4271bba0ee41b5938b22660fa41e18f8718c62e4c64d8cf316460a4c11583af016a3bd46b0892b206a38ac04c92ed060e0c240ba44279bba0ee4213948507aa439444f91ef003a240c65888b118061bb46318cf3054a18aca4648b1a272465c505489f9bba109ca4283d521ca0ee405a8ef5113e0fa46318c0327fa0a94315901520aa185c983489f9bba521421383d521ca0ee41ac889f1dea02d453d88b1180528c65548a3091630d5c458489f86b20b0ca50863524aa184c00a4427a90a109c00e8532884f318c6ee8427290a02d46678ef514f60ea46798c9b16460b04149822b27ce058c7158d5325da1eb4047889f176a35e2213cddd084e16241dc938b274202d46678ef51936300c1498cb2884f3dfc213948495532ccc0c18aa89f0b333c8a38c029eff3dfc6314f81852608ac9f38e2b199e33cc5918d551ac20ea4160857b00de196c25192e49eff3bd405a8c9b05263c427bec3af1ef93dd614993ba9ee30a946594ef5a56e326a765d03125fe3fc26eecd231b06318c7188ddc9d6308d487c4ddd87be0a246ee8967014e240c53d8eab825a049c740c65301a539fe1de93bc9ccf32349d884869bbb37749508a7b24ea02d4a2582a907be39fc3df8791193608ac6798d610cfe09cc6018e6706d21cd48414e678e6a02d45918d61199e33cc0b1867f05823a043da4ddda54229ec4b393e1088204bc04f8e6706ba3772733d3e1011e399c1a58cce9ccf0aa473f8e670f7d39fe8dd8c9a9ccf0aa43c88c9b1ac20f1c470496792ce2e4a732c8c326e21fca464c483090a104422680208cd319a44644e558c5212a43554e3183322c8a2ebc5ef0bae19ca48cc38907220b1c48c4ddf813e377608281608f1f0d8c52e42898f1e355207fc369051203fc6e84cb3837a3fda3c7c78f1a45205642687d88ed31b7c1a281210ed2205420147f3875651123aec3ab26421b143ae4761a6421d84461478f91b21e3c3f98cb312ce2e4c6d1c903014e367e093812d0cee034a493c1e9287a18841b18926996736146c18c9b196635823f9c78f0cea31146c1873318c60aa482f478f9b0623643c787f312ce2e4c48183db014e049c0968e3092cf061c5914927814a028449380208fe7326c14e87351ac202d44b34289845a0a223f2c5970132024a3c7cd8311b235843f28b2318c615ec25184490552196c0378461030e1fcc3e4878f28320ddc5c985bd1cce33ca6a8c7c917730d2c5dc47e58946112464d8c630746196c591857b00de1f942304c0b8696302a082c0ff020a0082144c2891b3d28ee157829d1765285e1c5838906d24d4246cca7b1cca165446c4a038c7625824bad34b0ce923665338a7f12ea260c5408a1511b229b24bac911109d23a64ba8a03030a285a427d19d13051fbe2c1872b0b611ef631490ca8b2b165405c8e6507be29ec3de8171035a1db43b88a7f14ce24446c6809f2842200498487ef047229b450a8a41016a2a0422484a31276195c1d9884f22160a6451a8a0103923baa3f7c911261219d451d8a3d148202d449d829320b91ef647483b7142a299c53f8a2714da15ec6a88a810cae0ecc3de87f71b4644dc116833b1bc621dc43c87a50fde22f4033816d05da096452681bb2759368e2cb8a41013237726a8ca6d0b2e128c2248e3f1a7e29043278525127602646ef84991ee24d92474ca7f14ce35445408a3d14da15e41d88de310f21fbc474806f1429354671f8a27147a395452048e9947622f23ded0ed187516567328a7b0b2a285453a8a7f14ce29b42c987bd1b1a4c24488808f150235446ee47bd94ea) (ReplayFast.packedGroup 6 0x363e6c78c469f3713bc18d445588aa3c9a0d3c2c3271a069c0824dbb8b2236ea0d3c16b034d39fe05380d901a6194c26545d7877a1cd473f85d70e4920362f0915b10192a9e4d7819f155911361578aa683eb07d44fa406584660284226807900c93e6606c80db014a194a334c5b70b7219a27cad0df0d053e2e32b88bc9f0b15c42b68a0c9ccf45e49374e4da67a3c5a2e7c05103f914be28185a10a5d11de06c847701a5010e05383db02ce08b41dd8043010239342e74901845a0eec4804e4f94fe12b45364b7193fa067c5934aaf825637b2489c4b91225172ea47923f0b9506060c0812b171a062458e41819cce2384095818108a21d0c1b385a127962abc0c484510e860d9c1da8b71253a0fc41f48a17164e26665718aad161e0a6404c899896e32abc0c48b2703122af40c48e4f161d2abe5b88451155e1d0a5b8c4510e860d9c1da8b71253a0fc41f48a171f0202d45cb8b63166e0a641a2903496e32a6c5cb853f168d060673388e116e23e140c48b0b155e3e2c0c483671f26060455e4f9383123e461e78591164e2c3c04c884d095a19fc3f84f8b832606244cd4f8596e23dfe0c4818f14292dc673388e102563dfc7b88b7d06ce16849e5836703023e042938dfd0b522e5c6dd8b710c52168c41488530d520a4c5a3473f8e7e10aa454cb97168e22a45c14f81970619fc5cb4f7f8256532a7b8c9a9033e2a6a733ce671cef06240ca8af29cd7016c0104e678256387e5b781a1153537f62b8856b1521377e202915093e327c45834ddd832a2a6a5b8c4ad097e2dc26cdc38921c92abe2d094e091c304ac5a8818915891ef655782a9158504ae3de812b11c231bc9ee8c7c975b18ac1a285a312934e1438048e18256366a426c29311c109ce2e1942a825704ac4a480b5175a31ac6608cd3199619fc1398c21076e27a494e8bc5194a1bb414c8e7884e73304669867f095a163c4548cd5077244cc5e287d9109a215c3c8859504e6023c9f08ca4975b04ac56b819b14992ac636f8ca487fb16345588ad315aa13141fe42cd8d720b324a4c12b0f7a32b23f8c5950f2d171e1a293628ab70d9417e42718f32151c976412b8f7a156c3f893dd1bba336c2d08d1102561bb468e86df0e6a349c05a8dde825734441e58af302564f6c9ef838906fe023c67d85c717b6077c1388bad187109c62b8822b051a09c43cb87fb1c511fc62ad87bd27ba1fc2428c6df13a91fc64ef819f27ba2bca2cac7fb0fe2439c2d1455b8f7a387c6fe8a1515e60f5487285a1012e2c3c5568357164e19fc25682990c561f644a4884d10a22ca43c887410b1216543818abd0d7a09cc2ad8ae29bfb387c6fe4e338dbe3392718c67f1a2137f66fe8a149c3f15c43de8e1f0336296c1ea90e5146a29fc14c862b127612b435488570ff638a45304595a24e19b42ca92c09c53163c25385a29c3f066c5364923833e248a3dec1a10f7a2b5a4a5c34312951ef63de891783422b123dec7bd122d382e4f88e328f7b0f7c2d08da71bba1cd40d08b2715c61ef458e86ed0dbe02d45878ddf8cfe43623decb2702564f6c05a8b0f07120dfc33f85c715fa18ec3de4dc598ba1b7c6154dc39a9e1b7c6704dc18b1e2c3a650c28f1c3d22b62c688ac992f025c50a4bad877604ac9ed807d039e2eb261ecd670cfe361a4e5c0971481252e36f894a895f12bc587492b8e6a20d248bc1a91269244e99c8dc28cab190432a47fd8dae1e8e01780d285bb0b740dd82270c4e1c0a244c2c10796354c24446ff8d861bfc42f88610ff243b4a0746d1921a502ca34468791be0404329461da42e399a171d3270d8e03e4171459d8252513a259c5751879081e1038eec87833cfc7aa843b1e61053e0058007029d0c1e2db81d485d70f041ce42079eae081c78142e78096463c09242c7806e1062118c0090d0d08a6056908482170c1c1df810b0cda449c3d192c10b7e0e2c11482f307d108a6183810b0f4616fc1178231077e0204336912d016a4b04893822902a21ff495380d301460b1c29d82e7147e14ca173c35f28a2087410b88cd22fa511a0c0c5bf07160efc1f440e181c2477a085c307077e1c242ce87fd02ce042c116801f014e0f6c4e58e4d0b9e0a0490f807d0cee18740f58051118e0604175854d2955042e3fe81670b3a08a418383bf0f460f541f4810b058e1b44a0a881b06020e4412c84b312550b1e0a8853482170c1c1df87a30ffa0f541f4859d196208a40a8944d058e059c38482e705e2244ca0a81030216093c7254913a88202d40a8941703ee244c9fe8fed1806084431d90289227510405a93fd20290b1e1df81c706ca244c48b807d14760b141634a3b86ca4d441c590e4858f043ca0a86d11226371433b82c7118e07c49bd4a0b941628ec64b829517fd282e63c8d1f05322f5a2cec3070b3a1ff41168167003e029c4e58903228206cca13459d999e08a450583070f460efc384948302ce0f54a26859d176a28fc0be92d5013e04e4400867703920974289871c941708a450580b50dda05446c18b2319e635e477a80f32836047c7e98fe714d3239c36b4a0b84521ff49f2892b82a214ca3fed48304511fde003810c85b7193c16d441d9c1e10723d6cdb70ad11e8e6918e3104511d7609981290ced1656179826e862716dc89f90dc85b71af4a0942898b0e38a2114c229060e)) (q (ReplayFast.packedGroup 6 0x436225cc381244512be035854d122e12bc25c852718ed12ee63e84b998d63252257c54d122e11fe2c6812b158a322c63e8c75193a15c41dc84ad0dbe0d0489985a3176e209c315949a8867068457143f78d8a24aa19ec3c7158909c6257899a846f0d3c99f406b867a366419e8237293a01ac0cf893718d627e42c684d504e204ac07c847f08660fdc4f584bb0fe110ce0cf893718d627e409584330b1a1fc425083e313a510ce1f189d084e30cf4035819f126e14bc21983f704e110ce19e806b033e24dc63589f909aa14bc4e780f908fe1bf411b949d067a01ac506893680d70cf4035893718d62c72035c06b067a08dca4e852f0b1a24dc26283f7128d01ae11b833d01121684331843313f2229c48e806b099d10ce19e893713e20cf433188a10a5e251c11b949d067a10cc49b433d867a1d6c0d084b90f7734646358d6a89731d6c0d0833d046e52742c68d4d1a3231546ad87bb1aea0ee48998d7309722fe23adcb17067b08dca4e833d0342296441b8a8518d6228462e8d4f1abe1d6c9914a8598d614bc6654837906e31ac4508e71104a0c2c2d1483798d622840958903014e16f408c80d9093a168c41187f9106e14bc5584a598a5e341c61c8cad264638b4688875b8eb612845f3433d846e527419e858b9b822c2c55e8b0f0f762ca41dc9133164e12e4556445d8dbe2b8a19ec237293a117419e90ff0b1614bc56b8a5396162af45798b0f158a12842d1882f0f92396a19ec237293a11746e0852f067a2b5a2b5c58d067b2c2c55e8ae315e62c3c562833d094215ac47f445d846e029c6e0949d01b2034c24e80670b4620943f58b0b161e117457e4237995e08da49fc9f918d624da138cc6b13f213544e780f908fe27fa11bc93f033e09c44fb8271127e294c49b819f18d627e40cf858d046d294e138893707724a74138893f126e13045294a0d833e2832529c19f18d627e42c685a3104a201450688c302552836635843313f124fe49f8b16928f266c56b8b29095e2a1249fc93f18d62c7449f894713e30f542d089a386c209ba4a3c93f18d609c44a38c411651251e49f827108661316095858d133631645b884c50d8a0d0436f938888670ee47d784331ced24fe138893692570d04a3448638682218a3f8c5a31ce22092138c2710b4231ac2964555961e2c9c5568ae30cfe09d60de81df1fd909c62a68271025609d40d08c7d0fe234649f281a101f234a42aa8d1c8fe304ac60f81a11a32058c6948cdb18721c1499386a787960b044a34495851e2242138c54d04ea068413843e385820d047324271825609c487f93e127ca15640478c7d1c5a344468c8d271872347425680f90cfe0a4c26a85a30b2a209442b875b100a1a9c99084e90c9e019c6ef427182560eac0b18c7d07c64f7c9ed808f078638b46888cdb1a4e30e425682c10cfe0a4c115827087c731f46938c39052638b41d581631a22346466d8d271872347407c83cb058212b433f822b09aa168c4118825105245743da880510a6151c27486a9092a10ec67d42758a9a0f8c9f0808f15e637045878abd164e2b1411584ad05520f1c33f87f104e90f8e2a683e28f8f0a3c14a8a9c87c70f8c57947bd99421ef21f1c12b074253246e08b0f157a2c9c57184ad05520cf41f1856ba66e1f1a297c52f0ae215b42b5893f125637b249fc097141924ae2b5892f059e15ac557893f0a5e15c42b78b29014e11dca0a456b8a5e15c4167856b29b2064c495812b153524ae49f93c30a5e15aca6c81a9125515ae297856b12f715b46f0456b859e15ac0958bac92571684495493f995e14ba2b5c52f278615342b585710ade168449f8195178e24ae4958bdc927f2a644958a908a9b240c0538eaa8a5f0604297854d12f514be167854d155e16840c089bd003a2284297892b1b4e24fc4d185a28a5f369c2978d1c934720948768c3915e2066c52d493f9b8e066c52c84ad14a5175e70589f08a9b2eb449f82cf0256240c093812d014e3a041678bad025624fc1ed93db1346153445080a7030216842eb8f9f1efe385c68381a116153dfe61c81a11efe2aca7cfcd2903422ca270bc7bb1c2e35927bfc1a112262aea5d8c64f27052eb65d881811c3d24fe0c08937927e24da0c0c2cf03022abc7bf8bad1f3b00747c9c5a10a6508de4f989bf13fa08dc4ff4f7f830224ba6cdc097144d2eb60c08bb1299506061da82cf06ce2eb40c04c419cee2dc4387806d085621ec3fd8c409b3327dc0cf8b16988316347bf48a98e5a2dca0c0cbb103020b3c9e188a911c12eb68f7812a8dfb067c4ff4181a7ba0602219cb710b1a10cc553819f098a168c414882710a61d042628c5916162ab436f83450b121bf2553c58d13aa26bc26086df175910ce2c684b9154d06065d88d9917322ec45cb8f93059e4f0c4708bb118822ec40c08433171106060c08b7c988314fc54d4181859e4f0c0c088e10cd20d9c5c48f9d1b3631027c9c2cf2786138c7c981809f3b140c3768b3716c618ac1a281df0dbe41f492a901a9f27140c2d0852c9b330b3c6cc93c302553dfe26085a29cef2af40cf89be9b332d1c5d8ce771efe2ec416793c31f26238225cc65b097236642d14bb183122af2578caf108562bba119c369058607a4a1e938d241e008405082331761316e3278023063531664ea819f15c5206662c881918b5) (q (ReplayFast.packedGroup 6 0x1af45be872908ee023c4268b82862b017409781070b0e0ee40ca852f062910ae0838587025e0ee40ca805d0a5e3ebc18ad3a1172e2ccc59b4107862a06240838abc862b041c18a433f9f022d42083c52f00ba0cfc2d0872d020e19e47b686c30d8a35d2083d17719aa334c215887b0ff60784083433f892a0cfc0c48b26867f12540c48495093604bc1dc833f094e2b8a19fcb170d8a0cfc5568faf09410cfe19f874729c5126e24a852f0935125602e812f077214bc5ae84c527162a6c5c48b3716ea03e424a44c58a5e01746fe8b5d17122d8c1a082c115362e5c3f987a70ff607845c144af869e06f4315900325fe41ea253c36123de12867c88ac48937062456b44958d8a0d3c31788f12791118e36283410da1118632f8d24867f0ea40de833e888308447a342df85be0f161e294d687fb19646ac433f867e517a1fac6c7264e471c276427582ca048413a433d8c5a1cfa080c12902010c5e56b81bd15590c5602e8b46832b01740ca41e18b1e126a0cac52f16b904be02e812f15e606245b7412f832a387a08ac11502d249c2083cb5503122b32055c12f2851017602e8107015631ac457410783c224fc02ec107033e01740f0890f0b1a2af45938b0f161615b448f8314820f01740f094d9121e16344f689f313fa26fc08383158892196c2848460820f247c4f6405d81560f542d089a300ba078462c40ab83c224da02ec1e100ba15c40cf893707aa0c146ec836b154e2dc2042c3410dbe22ea035cd6d135d017602e81e100d6218c594406b8a5e0ff44c6405d83c20c1403581670a5e168438480ab126e0f541dc80851b020fbc38d946f29661bc409381070d6a01742d9410787aa002420881071c79021629781e10a060c14055893707720f5403586cd0d921c2437681670b423ebc18a922f02fa02a42ac831700160214a37871b25250c5e35a839d114a09e413b88e50c76189218ac1e1126e0f542d0828c820f0ee40ae84d126b61c6c67440ab8a06078418286ed00d614bc2d080ab02560c5c49b83d5077248bc18a8d81020e26d490581db067a161427d8a20867b168426884c11f823b9416c90c2862f02ac09583050a061bb449b83d5077226d408381db062a056c2d084d1098205747728d2f21850c56182845c820f1614004810708222c1471e40ab8b0a16841ed831502fa05e42ab80ab01521aec28084d10822482ca3e899a862b168449b83db051b0574137427587960b042c683410dbe122418b854525c109162ca886883c301ac293824503c2129c1fa81e1848a078413a806b0a5e118c095833d0b1a15bc24a8441051a0c54688449599c20a34683433d83420784231812b0ade13145628abd067a1252231c24503c209d429785bd088316342b78ca519ca338418ac4a111ad091612281e104ea01ac293852f163a110462e8d4f0f1a357a122c1e1048a218c0954245814e078413a852f01b21274122831510c6308218ac58d08c509164318cbc83c301ac29381e1048a0c54253ccef051a347218ac06b0a4e133c122c1e104ea01ac2d083150a9a09141468ce1185631d429f8cf6851b0d8452e4245862a168403581e1094e153409583ab0ae2163413a8cdb1872341c63e878f00de08ac6888bdb09420a340de85a322aa0912253c1a1062b16340f082750a5e2c2c56b8ae3098a15b42de83df14a507860f0827500d6149c2d08315094e31746a7854d111e35f46a484bb1b2e501c7be44a783c20fd637e806a862b149c58e41e1894e14bc2d084c503c230846348c390756153418a41e1894e13142aa856b00de04ac16083af0ae2058c18285030dda16340f08315193e359c1e5822b09420d0436f85a3095e208a18ac12b094e13142b88163060a140c376806b0a5e161c1dc9133016a11fc40993a10e710786160858d125a344463e83410dbe128422483cb0456168c4118825104e1eac3fc87b50fd61d0459683150a8a1c1c230870103c2141c21083f48ad704ac25384c50ae2058c18285030dda09d46ac8d07190a0ee46e191331aae02d46a588130eb515562d0854d9206049c0968e7e898b09d45858af30ada162a253c1a107be163418282750a5e2c2c56b856d0dbe15ac2b6890302322c3c41684a1266e1ec2220c12b003a332a13ac06b0a5e1534095843304ea149c2208c95075a1c1458e8cef18ba4cd40b186a6888301ac297854d025610cc13a8527114215bc4318ce511ae129c66f44338b0a43fc9f08441025e1e3c2ac809f0d0e040430e80210d76519213ac06b04ea10cc2938d7e8867153413a8c9f0256140c3768b2918d2359c67c81630ae20eac11582c107960d0436f81a11a5210cc257c7ab0f6a256c71c836b181110ce4118e291a8509d6257852f00d615340958433098a153405a855518d60ee44478cef18ba26d48998bfd1026075413a45558a4e3472262c5030dda1634219852f00d6153405a812b0b4213141dc89b52266204c0ea855502c615c41d5873919ca33dc5e784ad0cfe381c2d1473985820f2c36f87f10eb6319c39c8c068fe30f2c1608c4d17e61ce611581bd1c0a1ce23adc3cb05821634256867f0b4639f4815882503be354c5d545558aaa2af2262c5030dda1cd46938d11098a336a219c06b0a9a10cc37ec527099f068458e4433816a140c37685a107be1cd421981a1164e2c3c262c67f0dbe) (ReplayFast.packedGroup 6 0x15b6040914e8227039408941078ade041a2b5d123264a21c22aac36f07e1152630b83348a8f117458e45459f4a3e3c2828fa28a830b041e587990a8e15242a0452f87aa4bc222bc18717110c5e0888a15162e2ab418b80f708ad14261c094c2898b28242508ca8897f1b7c66d4179a2fa4bec0278178897716cc0bd44a181e603dc574449ba2fa122602780d2862f0c5c55e447f8cda1d3a021c097008614ba205c0810cda0efc89643e58002140c7c94181812e00042d089bd151206041be430b8ade4cd443d87fb161e38a457e418183020204176419586fa06540c48a0682e329b459c8a60812f025c0008189192d025e00080971b36029c2d08e1c812f00046cd8001012e05c40ca41a1a3fa29d20b8c1710002025c26281a1012e13141ea87430b420ee4137833b13960c2c53a809712761d0c45685a114ce29b470687fb1046215c3d8915d0fb224a4205808f271648bc52891fd02320b046f7430b812e29fa16ec163091106862508743012e22b404b88d7150106561be812b143905c6000809702e2068452d41718002325a08bc0190329024e3158092820f163446b400180ba00042a2800100ba041c1db94df0b52337c6408c6b226602d444686ed1a72204c5f286df1571041e28480018002017408b8da3020e537c9e18189172e2d8c16e8b5c822f041c00085710b42045c0b8872d16e60fc41b38189093505c60838117000205c41858629097e06241f242dd831218a42b8834105820b747658b8d0a4e2e221f2c05d29be2d8c00085710b4202d46dd833f0b4620a442987d90d462cdc327836b226a2dcc9538a1701022d742658c48861700040c48b9682e306245a8411780ba041ca6f83b707be00042b885a118d60f54a26913307ca02d445086ed04de1cb4409863b01460cec8be811702e212fc31485a3104e1d0438186bd224e132c8e290af04d640920b8cd6519ee35f460384210c5e077c810411788fe12ea083c117000201740d081891c3e34a40838b391a21045e02e85a10e6a045c18585a10e6a00042b8805d0342062470f8d27020e18a40b88cdb06820b0416e8ecb1a3a149c3dd417182e2132c31d90b48a8b368c2d445098002068467d43e59b3e48ba0cac369020a37420b8d3e50f1e14b206bc35d109500e645f83e12959000659381710072017400094df01ae05c401c80010b421cb45b98b290d864cd443b8aad0e82538a0b8c0390002168439683f106ce2b5a06bcadb15c22ce456c40938dbe25247064039964e06540b880d700ba00041f280390bae02d42c894df0b422b145718b0f068219fc04c809306d6132c83943e580ba000401c8b0a832b05c4470805d0002035ca6f8ad722620d9c1c48509133100e604091270cda4b0401c82f3254d05c600080d7032a017411685bf076e3ebc0b894df0b42175c1f2822d0b7e0f4c1db8faf26964f0ca6f82890c9e008c0da8601067a028419385270b3d0f962c88b1715c62ab436293a3270a538a0cad3c315ad035e593805d00020654167854500722c2c54d805d00020b3c01c85d71b8216844f48ac5161e024c047922f01ae04b40938676812719fc049915d102a2ab201cc081224e16243368117258216fc95383e5045e0dac95a803901a6001c24380b70ab2491a2a2d4df10762a6a29fc69320a106560838a9a82cb0e9c9b6400180022bca06bc4cb01ad00066ee8af3164e370400081650a7e2c2a0b2c0010bae06542b68dc10b4601746e08da3020e208c0b2915d27c2023c5878093158900065798ddd08a200021fac57507e9069e1ae81a68a7f15e448944278b0a109a171c3ab05c5107696b841c8a1328ec4554507a98e28c21e2c3a1078913b62bb9378899f0e8460544c592362362253c07d1201128604b8f84878705a44a9437d859e2aba19ec0eb0599025e0a88096864f1c2438e4315864e1b920d5ccab176901d60b4896480e71c2c5cd400180ba368c0b88081032a1c3c05c823902a2168439980b5062a2bbc0d58ae7157e1db433f874b1f1a01d40008072862b2c9c0ca870f0b421ccc02e8da3016a2b144b58b0e84eb2b1433f8b0e832b09d40d08d0703420654694427596162ca40cad4d100b9059641787c915e60e845628ae3053a0f12083cda302550176083805d02ca06245a34165820e2af2097c067093a036a083c1950312041c6f28194820f04bc2d0833d11520cf4097836b032a041c02e852f0b420ee4137938b23de0f0c1be81bb062a149c0c4816515a633dc58d8275158505960b28ad707522c2c5628ae30cb608ac1498341058238643c3433d832a062457e8aad094e041c29785a1067a32340e992ff03aa001c2db852722ca1cb44b0433d8a5e129c19e863b09410cf65698ad515422b2415284bf0679129e0978195020e14bc1dc85872742062456b863b155a12868a38b2689372d745cc8b370d861f2c24ac62f08570d3c98d4195832a01747b842dd897e16349c38084832b065402e8b96832b0b7409785a111520b740ca805d085511de6468da52762485c98a442b9732372459b42dd80ba0b745cb437d844e087c30b916b009a034c31989b529810c561dc89b503b6002400380311bcd0b7621581070b0e04bc1dc8195075201742d08a9b16a2058c1158293062a0dac9c5826f16c60f0c1a082c11c320df43db87a50e821e2c3ca82dd1efa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40600080850216005c3988457032a04042de81710dda3dba080c0010696115c085837b020208a416d8363113d0dee00081710dda2324834410180020d2c08582390866361464d87571aa90216080930926220dec1d0852b01090e86988852b0a150dee08093110dda4c2447d8cd322fa0dea0cdc6c30afa1c42080c0170a5e066c1a58101030e14ac5c488c31cca202c1ba8d5082030aa41a58a9b07922ee43df87c50f861e443d588530e8224345718101162e1b149488afc8203040458787e1158a0e842648f9887432c2c251865b247a2bf2117c04f23a9066e2318ad6802f000400b8d79002e08bc6bf819b0742005c2059309262222cc1f1857d11220a7464a43e395820a741a588970a562c4200bc001045e005c6c28017033608bc2579311165214ac1f144af802e08bc2578017045e2ca200bc0010742066c00b845704ce448c43e87c9099e318c6d18c9a88af00044b3426780022c8a00bc7050336005c0b1912310e221dc43e88070f92230c0c382670a562e2200bc017262214ac22b4017957a0e840cd852b15360f241a58b17002e225c14e8ac4874335f41d0822f1b0d0f8e67c83e31ae912be0c38b98874300040cd8d83164e448c43b8807118621f43e4887102c61c142978267a6224c2429587ab06960e846478ceb299246ec36f826688af2c5c4a58ae2833708bc66a8ccb0002333c56b8463262214ac0cd422f8002042c257822f15ae115c231c18716b9115e6698ccb11f64c446d1917d0dda0dee6528c6f016a32d466086df0cfe4cc2117c22f000214ac085422f845e14bc1bd840b963a061c5c6437b88ae14e41bd801795362c5c1e486c508c62b8c4938aad002e48e4048437b88160d2c0c3816317122e0c5be88c30aee3994224880306f639b229ccac5030e2d4222bc4cf0f821f14402885308ae2c3c1fd8afc88af230c22b452f972e061c593422f8002042c9888da30a5608ba16fc3fb22c2133a117c3a10a1602146b58b1d19de325407c86c5053a0b7a042c08515c62b1458b829d045d021604284cf18ea0f8c64740858f821f0c4028741118633ac0428d368a1735f467b8d7307c62c9a260cb85030e2c4a257cc210002042c25793110a56317455e8c2b07c63152257cb47030e2af2256c001183631849938c4e88eb11d45ab86c116b511d63618b8688bb0d0465343f78cb62d921f2c47525ad08a6000867904510f160008d3c87570eac5fb86c3177d0eae36086c517850df60608ea686170004a17809485b70004a4042898002457a138c59b101109166b98bf9095e3152117c3f724720f120f0c0011b0906a60008c02834b00045c9419f8002318a0cdccc7129632920cac001199d064e0008cf2831f0a7c6934189800250ba0c0c08f109905c6000941c825708ac9f941078cb2195c61640978002326a04ac00113f5024e6b289f3098634ca035c0011ac101760008d2280873434000c0011b4e010a000c0430352000449a40438086066c02e809500d6060402e8093008501ae02e8043033606540b8806a812b24bc02ec09700ba02549e18d050086067c000893313f201ac08389ce812f025c095809500ba0edc94e8043033e000449989f900d6041e43189d4812f041c021406b808601ac491819b012e024c0c0c01d07ca29d204bc04300d6248c0498181012e010c035892303360f940ca83ab148229fc5368a751c9e28f449d858f27ca2ed4115829314a2023c2a0409783360f941be80970b4202041db944d240e097c1178a75076e28fca2888cc8303010c0cd806b14b5024e0cd8df280d7010c02e806b0302025444a9137269634149e180928303067c0008189025626a2035c04300ba0b3c0358095112a44dc9a58d0501270cec02e822d0b421cb4a30819f000224cc4fc8b71135e27544f6809313e501ae021809500ba041c4f483b70002067c4ff8b71135e01ac260862b033e000449989f90b1a15c42d188251052209c40288530e82230c355809105b627da083c19f000206244d44095800224da021c043012a06044978f9d020d060650a818f125e0c2c0958180820f37dc50a409580862bcc04a93c300021c3c499806d0b1a15bc0d28ad6812b2bcc02e804303260edc000870f126601b40958095253a1bb422e8107019a3c520d2c8d7000209c20c9c94d012b00044cd40439652010c0c981a5017224dc5b88a1504e22a6c02e89e9155a0ac431580950cda449c35e8b0f048a2b8ca71886710d2214c3fd86a903c219fc6578ac5045a0a22122cc6b163a163402e89e9155a34149f08ac50256023c33f82450121025605c8937034a28540c98a9b18d62c742c6805d13d22ab44bd8b0b0b46208c413915d0e820254571845d0b8d02560d28a1500ba02e449b8d050129010e2c38ae30086266c594800115e6285458e8b27031e532c00e8bb50a5e2b14047809f0796200458784ad0cfe370404b85950f2e215c42687d9157a2ab433694508087266c000858d0b0e2b8c50a8b27031e532c587804315ae162c0f085390a161fe442f858880870004021837c8b172c9c56b88270e8216260428afc8b0f16242c383e529b116264cd8001142a2c740c793e52995161e4cd8b29012e00045798a15164e0ee49c58aad06ae18ac58784ad03c220a441388530e821c0c35e912714ca2ec455e4585845a0eec4f28a6304b1) (ReplayFast.packedGroup 6 0x325464f8c810952108431490990c764394637863d0d86427224cc803122236340479309193e322c64a8c810b2612a42108ac5190a30ec224916e82b31ffc9848a410932056498480f5158912669848c8e82b34c246459309158a1ffc9848a41100a4c2457d86c102b221dc40384ed111e4f9463a8c81068e18a444c4159900a15d44018d8d011e508408c87ff15f61b04438887722ba148440384eb0a8614f424c84a910120d1c0ac48098a624c249f28c70900b200c4889309193d200e3ff93091482200c98481991589200e9848c7c8fff14a4984880311f61ffc6408c8b190a32542719311080e10848be8c9518ea1bb431486df2146466484647ffa612325464588fb22fa320425484210ffd200e984852b191d1ffe9848c95262231d426486ed237116f62d0810b0b791fee2e385bf1b921872124c3af274a09223f9c59f0cb212ba3f8c62b0fd743bc21247e18c5228623ecc5b728091f0649e863e8b8b45c47ca43fd9b1e171432d83fc8b8b37a46ab430795661964584420b968a2cfc32c8b7a83a32d0c5bc407195762b7c5834005800a01c40b4838502ce388c052800d271600bc32993ef235a1d2a002c07102d20e140b383d3000a388c052800d07d200bc329874b235a051c6c893ef06b20ca4183848d02ce14942834005870a0f4c1f480230c9e01c41cb8169070a0f4c002884325ce096c04191e70b8a06dc025804d0f82074417891c1041646b40b388e88f834b9c04180230c9e0e5c1c2825b02d2158c954810d060e23546c887bb891a28a2002c16b02ce02bca5980048f6f19644d6430793621edc00385c480e31eec1b58361072e059c1e980710506437402687db10da185c00680330ffe16a2038c3850046193c03887bb06d60d841b3839702ce4a7c97585a90c76079c3ff8e21255237c412d8dfb047e163a038c39702ce0f4c2d4807129fa059c2d483070f760dac31d83670ffe1f040528007070a14a4295923326ea2fbc1d5806d1cba10845f947c18f760dac31d81670b521ffc0b4816b004200cc00640718f760dac1c2863b06c205a40b583d3009a1f6c010800d07de00cc2d78070860f1eec1b5863b06c205a40b58307009a1f6c010800d00661ffa183c7bb06d618ec1b083670a52267c3e08915009e0c1c8b247c1933e4aa43ff448f801a17141cb83850046193c12d848e8f770f4c1c283e88f6f26c4a18820b9b7236741058da08f633a440648f4885130a2404a47a79e42055c75d479982161cb23cbc5d706aa01723c7c10b0e6d162e2c5858f055215da325c3bb073a22dc531807d0c951c7625786a3030e1c723c6c92119061a6435090c48f0f362477346e78cee008412e8be10075192e1c092c4874f00041d3936a8b931c241de8dff07b2166c0b38583058617242e086470c961ba4a5594150ad2446c270833313ea004c1ad81fa83eb0f5c37381f4817715cc05d44278992109a000c00123b11db600094408eb7000477a47578002282a085c00102151d2e00088d883cf00040f340ad800202b23a3c0011f0d1d0e0008c448e7f000451b473980022d3239ac00119311c760008b208e2300044ed470d8002351a385c00119451c1e0008cdc8dfb000467846f1800229ba372c00119cd1b460008d6e8d9b000462b46c9800235e20d6c00103591b1e0008b5e8d6b00045ac46a980022daa353c001171d1a8e0008d208d0f0004681466d8002347a310c001183518760008a488c03000466145f9800233322ebc00114f5171e0008a768b7f000453c45bd800226ea2d1c001184916860008c608b3f00045a0459d800230d22cac001189d16460008bc08b1f00045d2458d80022f322c5c00117ad16260008c008b0f0004568457780022ffa2b8c00119c515be0008c788aa7000458f4541800232fa257c0011721118e0008d8287e700046aa4251a91e43f209dc25128ba04ec3088d170c6504ee128945d08160e1c973822d223a0fcc310945d0c9207a426584cd124e088c0e491851c4604ec2d285ab09b613d4934850087e70944a2e840b076e18842a081c907e6118c975918512d90fce2a983810ade0fcc25780a9027915be5d085a888c70004128945d08160edc1c0862103d20f5c23188d906c6412c1988539a28204d493c446382a2118c05385388a830944a2e8c5f04b914e629785390bf2127c5864539896a12a457f452f800223640cc81830e9a2d942518b6c894b2bbc0c68a9688c7118c0cc819713ba12d44eb4463894a26442318992894b129457a84ab15fd129625b84a515ed142e579818d151904ee088813b0a610b268fd82c8899f26a454d819d16dd12be00088d90592000446c81a31ef50b264ef818d13510946a2e82c904a207a411194ed1fe5118e25b849f132910ce694818d03322a62164d45d0c4207a411683d708660294318867705920e7489f927f110d10ce043945923f222040e4927f0bce088a205c22d28d644b21f1c009000e129c05b43c9884212a484d43a18e161c342e8429585320a544ee437d86fe4a921bdc37d1e250b7e4f482db84ce06140d2423d847a08fc1208f768453005c02e4039807216a2080c59d1f31005e0008017020208a40858cc9163235dc1a5912310e221f43d587c9030e23fc5c58c910b7a240c676817128ed08a608082292612332c64a8d7d1a720b7c6af42298816)) (q (ReplayFast.packedGroup 6 0x132406c420f99620f5c8f78381066209f41db81e915520ee433a882f106e44e41074837a3de0ee41db83fc8cbf197c41b8ba917d120de32c8657173d197e6ab8ba70cbe3012417c3d7066207a460383d7066207a45d583d7066207a410acaad17d630240378bf2841f20bc1078ff5042a4022107c213041e414a417d03320ee08447ff482d87ae4d62414c9c10332262a262cec302a63b62250c4c509422b1a208ccd301e61042413cf630d1f1a3c7b4482586ca0be2411c823104a42cc21c9092904b10f421d908e9047427c846843f2145205e2d5851680e71c948ab807312bd1c4600e81890e2108a63b680b5045116761ad887e8793042c0f0406f8afa01bc2ce40a7814e0f24481481590721092409c29320c9091e15282468e6704441b98fb68b670cfc5f98099176d14be61e8c9e894b14bc252880b0cfe2a1c0c68abe8a5f1ccc0c181990e9a19fc5a4450b8b662a340cc8b64894714bc252880b0946142a405ca8f031a2b9a296c52d1a4d1d6e19f818d0a5a1d6a1aac355152920261b983bb1c85038627d80e0900b149420d48038b06380a3f0c9a1059515362a6896d13c2364a3e4c98923591ece0c6819915351eb67598eb7087e3ae23afcdb317f91d6e3998aee8e6b1294399c19903062db2389c515292116ce0c685b28e1b0dc417c45b383062b922cec657118a30ea2aac0851ad115460428d7c8a9b25b479684391e75150e3b6939e8a5b38c463e450d888637e226ac3970f5912fe9ba84170c16299225cc55124bd100e00b8ab68633160447192310ab24dda042cb27030e35cc6a08b9708c612e498893090a06021425f8119063210846b2431989aa33dc64e83430dbe143440b87f90f921ecc42f88ff0632100c3808c6703ba301c3139220897f4c4428186ed0b364c2447d817b22fa35942108cf7193a0d0c36f906d06d22a9460381df204512e653f8199164d104666980f71625094e2c1825287830a942ce401d878200740cd853287f7240c05383d502160f26396826f134e0fba1e0c10b0e5a0f2216ec7d924890a36351829d0e6908a6832819f05260aa42b7419b833608a42a680b4845308a49ee82dc8453066c14682dd016a198c11442dd83360b743ad83db014e240c3af80d901a616cc03f84ca85bb066c08587331ed10a360cd808d051a132c16e80d9014e1d6c05a8f4a851b066c085828d00fe01e42d983c1245d0a360cd810b01a60a341e0c44318d60f54396852d09720fba146c08d0336034c05380b50eb631ac1ea8179051a1044296428d87aa042c146817d19120f0492287d9240e51321e4c75b074b02d47b4429985320a4c2c742dd895212d4386419b8a524c44046819b02b223ec98480b522fa0b7429486ed053a0f246778d5f07f621643e48b1d074a233a1e4ce7919ca10841e485af21510b7633f888f03e60d0c36f88bb10d61f2446783a5161d07ce33f8ce4833714a4988813902b24c2471880b50dda3d9c098c4bf1a3902360cd83c515fa0e940f98cdf02b2023409c88cf0f7e1eac098819914c104c666f834302324c2409880171a721bb405a888d0dbe4204201836917c907ce1e2819b262229840cc8afc83370f1409c8cfa811b0f1409c815903360f142cd8a47011a3c420cdc29d19f504e60ac8d8d1222023c2a1819b05ba18a409c89e90aa904e698482dd0c52066c1ea854321ca2444a10813914d21c4c33c80b5111a22140f94713a8423634051819b0272052c07382dd0c520f5404f808f122205642cd81670afe00fc2aa8981076e4d1c5a5455595fa34cc6a18c3f1c22337a09cd309016a0b7431483d50a8643944888159027214944428679022215540f9c1f31fa10b760cd83d50a8643946c6808f122205643f082dd194a330466a8e1115ad0b760ac87e105264c2405a819b05ba339433f8f1085bb1f841d4815904560a4c98480b505ba3634047891107960b043898b29187a058c71592ec8e270ea40ac822b05260f542a190e512221c1436187130a4a21c433c8e2f26491f8616e87e103360f542a190e512222af46158c2118d214941a0889918a90b763f0819b07aa150c872891105ba2af46158c2118d237141a086c31466448a16ec1591222508408c83d50a8643940cd87e105ba363404788031afe2c747088cee9007150c984819b016a0564488942102320f5487287e105ba19fc1498d8d20aa249482086ed20c610843ffc6df19bd0b766af8ce51ace2c3c6608c4d0dbe0d0438282dc8fc3066c1ea85431b1a028ca10859b02ce0edc4f483e902720c7c3f0857f007e0e744c093471b6d1f862a1813913d214c2373d0630d3e42fa09cc9e907aa43946c6809f0146508409c88cd0a4a19dc0e481110dce036a0cdc54306be0fc46c6809f027a066c3138227006212662d780da8337150c9c583b70b3643fc1ea90e51222066c5308d43187e286465a419b82b224441ea854321ca166c87f938b076e0d7c1f8855527ca05e498480b50fc212a424c8ccb18ba35fc58e829303351f865368d67198228646264555987a19fc964893b19821f84626454382b218ec2a185550cfe2fcc14c8f0e8aab4c2405a863b1ea9150e314913a8a7b1b842aa45218066036a276c3d5076e0fa40b3881b185113ae068803b25fe087498744998b5e0f220acc1590a4a200c1ea81792612244424c84c91916) (ReplayFast.packedGroup 6 0x60c36181018d8a2c52048d269022101be2dd94fa803f07b41e98091042a44dc080881103825394984801f196201bc13e828b05c606f43618b25172a060c2958a7c85c709cc91f428b8cf209140decc07069e400c0de8c6684fb204403785250cf20914603834f200640dc108863b20f5091636186c51ae1085600f83d3065608541db88311446465489f8005062908561b0809102024c2410a8abd263e28e210ac1c1075208541b08091020207049848b270afa31941994215812204041e994e51b0d040604883d329ca4c24080824506c22e6410a8a80848b07b4048810103820f4ca728cb1226e1fea11bc1830e9508560c18b28820307040489309003e1b741d686c3020208541af83610e96091411b886121da448c6f18b0a848b2ab40c18b36842b04040e086c301220f4ca72801f0dba32c489b83e90cea0ff41c191ab10ee1d0411b8215275244fc9048f5e842b024489b83d329ca08545d5410183821b0c04883d329ca4c2400f8cb1099207b4080913700de09148ca834c848b132436185290a4a19e408883170c76091407c83f50b523f1c21f8fbe820307b404884c90b02070436183ad07a6539400f8cb106760cac19082e3000a0c74200827d051614940808b1718a22ab21a6c28b04fb184c13987d904f90c761e98619232a44fc8a0939107420f9c45242e385023ac4142428ba47e1ba42dd84bd0c6a09f63c68c8320ae1a5483041ed87a607a41af938b070632e49d441c19c2a32c40e08091261207b419d83d329ca2d6c00f86dd06be2cbc190832b19a609f41f3828b167620c4511913f2282186400283a111490a2e315881f293621da13eccb107a64d2c1f7838306ee0a0a0e0c1ed06c207020f6c09107a6539400f8cb1226e0fa41c0838303da09f46108cd30aa6335213ecc270a724ea20f6ccb101224c245ae81c19962060c526409181220b8c1e44091812206a41fd83c91962042c396948908c60a2c0ca40a7869a1882048c7992875007e00f810b014e078200fc01f01220f4ca72836103da070459441ed87a6539454041c18306024498483d329ca2e62048c01f06c232c40488477030607040f6881101b107b60e080d9038232c400f835f06c202441e994e52612127426485a9073609f40f6831d240219d4283431d893a19ec8b88815063a082a13eca23050a082c33d8814838332c400f835f06c202440e0847707a65394984833b014a10ac33d827d0b0e12548a0913f0daa171c24e84c9063a16a4105839b1029171e2928b5d0afa0ecc07986c30f964d5443d82bf0e8a0ce40b78f9700ce3efc4a1869f1f99161e9848b96885732c400f835f0122125428393090afa0ecc31d85a9073610ac3c68c830adb414c34890548857334c2158b348a0f007c1af83d329ca4c242648811063a18ec10585af12a1125624a8cb126122d7404883b30afa193c38b887b0e8a32c400f836108ee03cc5e4449587a6539426485af12e90c76443914f076e08b412d80d1105a226c18e4477949a15f41d9833386760cca215c6c3092a1c52199c6c30e2a29fc43b874125222982123c5830215029e00f809103821c3c1eb80a719620d841af870f0e5a0b8c2838333048d0e7e7828f1704063bc21bbd139227e07549554333830615dc14586a685c71c3ca2b428b9b920a2a123c74b0c3a171c39f84771ff50706048870f003e0d8465881110cf2070412382e3015a0ccc1bb8600866732c438780ad0cf20d8408880f51fad0b8e12381c119621c3c00f867901220d84088930905c60ccc1bbc0f31fad0cce38786791fae03d40c18b5685c74c24123809119621c3c0c18474848f0704658801f01220d843a58247099216049c942478e1e19e408880ad0c3a358c37841c1803e07041b08534841f001406c41c1803e02442d78101a61232c4387867906c204442be833b04ca02e40808cd30d861f2c43d874514e20b8c07c93211f62070444c4101a61232c4387867906c204441af833b020229cc0c18b8882031b0457d88770e82040451a862b0e050406360889901ea3efc3508fb0812332c456b801f06be2c9c55686c31b92024455e886121da51548d5864f0ada2c2a037d21701b5007e658820f15f247bc89b83b9003e2af40378b2715ae3724556406f95aa1fec592401fa3de0ee40378d8700de161c10791ef07064cb404783d707020ccc08c801f073e44dc57c8d65180e319c5cb81bd069e165c361912310e221dc3b187a5272e05d2037ccb1041e2be489b91ef0772161c3fd806f17e63724626406f9962083c57c913723de0e7c1dc83d707020ccc1c1801f265a161c08c808f0ff61ff42cb882f0856196440f806f10e221e43b1878b02ea060c1bb824717d628d4264810088572eac891862b0d8610aa417d137033e32c41078af9226e47bc1cf83b907ae0e041998383003e4cb42c38119011e1fec3fe85970cb2207c43888790ec61e2c0ba8377048e06a23fecb371b922d1a3fdcc69181206f415288b08b0f47bc1dc8cb119aa32c489b8c211962334c1078af90aa7196440f887910a62f1466082a51caa32d211ec23d1ef10d362fc865919a5083e1eb8cb123de0e041dc83b706620ccc0f4827d1552083c41788370ffa141c1fd828b0ff615dc0de834d29d23eac15280f30aa515de35a81830b0d141e2bb801d0a0d20de46f80d2905f))) (q (q (ReplayFast.packedGroup 6 0x18ec0ca889c8257350404689e7078a508408c89111a861ebc9888cdf15fa34e461f865900d20aac0958c811a66164c1248cb51a86337c69c819506821bfa124c08d13ce34cc2588afd255a1fc45f2412b8cb215f41d98163079608ac0958f7504921af416882bf01de32d41da836705f90a0e57e8cfb04fb16a40ce827993ce02346a042458c7e05543e042358a0a4262110cb6903062baa107c525082d06563ff8d388327065404a82df03520edc94e820f03260654635809505be025411087070ae218bc25586ed02e218ec26890b28443025448e86ed09a21b7c10acf15019a3d3a107c19503c30b6c04a419582161cb40c9c20f012a0edc9978097076e3b1c0c983b707de0fc41b3833b289a0e2c0858267034a065403581e1058235ec04c87670da2149c364420fa89a0b6a0f6c3b51bd506de1228cd2821b15e47c58a4b11dd040e318864a81d7042c04a40e38e2219b2002c3d329ca0edc116913701c6001412c8217268e102c1414005807e0f4c00f83b701c64ab4002864f004608b41ce833d0c9e008c0a285a70b5a23ca002d13701c6020403e822d076e05141e9825b110e085c14182810c920014711839d01d625ca071c145007e038c9e183d3003e08b41db8103000a0e7419e80a1045a16bc2d385ad01b615a404086491aba113a081c5af01b1038e1e9801f045a0c4c89b806529ca0dbc90f84a705da043c7118081036e500c3a5927f235a373a032c145003e0f4c0329137007e14ac2d780e306de487c253810c81c714940a285a70b5e159401f8065226e08b41db857f003e0f4c9568dd501b218c40508e67073a4d1c26c8c430ad2153410d8e2680cb4c242d480e30a4a007c984852b02920f4c032838307d208d41c880d901b6023c13c8a550206153427d803326be388a081c52502920cec1e994e50c760d24956821d062e0c7429283170dda040c1458cd3042a07b2071c5af028901960a285af0a56038c03280190016022c06d40658a4a007c98480e300ca083c1e994e5028a15fc11092ad04fa0f9c06c8e671c46036c019803f062a18f41ce82cd0a0109f698481490e9619d43d3863f06a20e3a110c0db0a4a007c98480e307a65304a008e671c4600cc31d831481c7007c292930901c64f0c0a492871f31043671180d881c714ac7cc8525003e4c240a4814500ca0f4ca72816926be136c1ca80d91cce169c071946301b5040e29285470342060c5ae80f304f9038e27c863d0629019608684c90a4a0f4c98480d901b60294733802f0ca6040c27d806503b617b418a4065821a132406d81450b4e0364002803f24d211bc052865307a6038c1f384fb0206019435d802f0a4a399c00f86ed08a203bca72930904ca02e41ef83150c76080411082870ba60c5c190828b0a8e060c5ae835104f90c863768cd30642151c10ac18304290c867b08f151ece0aec3ce883d0cca08fc77743178dda06841458a131cbe2892145cf610dce1a4c348904e850f089c91b821e821b043424c8144842b2d841a0821484434a7c89f91a903b60882086c3d3003e00bca60808b00320284a0092ad0a5604320a2c3f107a60fbc1c08145050e0e0c1b5801f0c7614a42958a550aca25841898414850f13244718f990aae05740af80ec828b0f4c1f783812612007c145853d22860a1c0a285810992238c9c884b90aae052424080ed0ca505161e983ef0706007c29e9143062e0cac9a58287070e0e141f893090642052490e81450032022c0698e7b0436389c40b432187a60c5c00f853d05160fbc1c1838107e216ac2d2833304360c8414182811c4619249af8c7f0a610cce1e983ef0706007c29e914306560a1c9848e7a865745e48bd4321850e007c1e9853d05160fbc1c186e107e24d2c10d84eb05010c5e3a5828707a60fbc00f853d22860a2c1c186e107e24d2c98480d90142036c045921d00620c5c10d9183050649942d48939063b054c1838ed51d9208fc762431781b60364050808b00624c2411190fb062b15342d44307957a03cc0c18b3a850f0f4c1f7801f0a7a450c145838126120c1c14380650b02132447180212722155c7f44287860e007c1e9828b07de0e0c1c093090832105c292814926be388c89f8286860f007c1e9853d07de0e1c1c283f126965394004803301b6034c26488110cea16ac2d2830709de15a43248e2704360b8a183c01f07a614f401980db09924d2ca7286751022034c3708c8d2332088c94f82e3904e3d6a145c3d30dc20444292857f07de0e0c1f8934b29ca4c2400f853d05160c1c2d884fb14aa0c54669913f228a33a4171874b03062d7218ac2830436153465a4307803e0f4c29e86e10222149498483ef070e0e141c183f10992295418380a1062a0a0c10d84fb1cf50c563ac8314860f0c1c18ac5a501210a2e00f83d30a7a1b8408885250afe0fbc1c3838507060fc4984828b11c602442d88a5525960c1c0508e27043639ea183c287143e034a145c28b0b4a0362171c6ed0a8e2af47b082dd95be0c1a145c3d30dc2044429283ef0706399c0508559003e1bb49a594e52612169427d828b0a8e16a441182dd01b633a43d0428b87a61b84088852507de0e0c733801f261203bc1f8833b269653942d4827d03061d2c9f582dd0a9909f65b1821585824d545cc41ed952e2c6c9c78cf6838338dc5c641bd88ea) (ReplayFast.packedGroup 6 0x42c0078247077e00642d78724820709d45934073806a0e543d14019827a042c007808d0992091c1df87090b5e169442291570c9e199c335802300ae13d48d280190db20bbc463822d05e6096406886db00e60da4501405791b6113c03180d28033091c1df800f021616bc8ab864f004613242d2813d0e1202d402b838b1b6e13543a884f5234a476c069817d003213842948f69094a1d2a02bc247077e003c08585af22ae193c011866b0cce132442285a5027a1c24081852900ea06d403e80d111b6095433b88550ad2469440b94f100ae1374463832303e20ba438641b5848e0efc007810b0b5e455c32780230cce1694264870904b2034c17984dd160615a2081c08d0206096424d849312c1040e327802301a2236c081817b0ad206ce27a91a523b5040e327802300ee236c2b484f5234a14c427086d900260d741ee8102827b042c00784c9048e0efc69f805507365394335838b071a310c09e807d11b609540d983670b4a14ac8b941b3a9ca0e341c480550e56023438485a50ad213d48d294a50a621b64a788825140504f61df800f021601541cd94e507160f4469f8667000a02d4395891104b2034c179801904624ad41b5821d042e4fbc2d2813d0a4a13749f186b117bd04f6376849b0a62189429d41178c52023208acb270332349a050d3e322f5027e49280d8801f003c06c40738cd60efc0d989190e1a53b4a04400f872211fc085824701720efc11c8709013e099400280a1014a18c409e8073001e372c0108115078614a406d86ed011a23941a682791c0618cc31d85fd0b86170430b8201022e1b6422780170e520bb42b4813104aa03a478a8047056a1e743cd87710d1207140f18fee822b003c04f80a50142042c00282bf072211fc01083c3022a0db452183c90292146c0bbc2cd0119045604f80a501420084039813d0c620efc116839108fe091c38488b7037209fc08a80750a61045604f83c3027a028411682bf072211fc08583bf0b7217043338bef04b619341d481c7029218d41a9400f80e604f404f80a50c62028411682bf072211fc0858247077e1c2408a811107c606e4010800f294a15a4227864517de0ea412d411580e604f404f80a501420e4423f810b048e1c24294810501b6239403e8279022a380c2fd863280e704f404f80a50c62042c1df80a1000a08b415f8391048e155c2cc85a722ae1c9406d866b00fa19dc12a83c300e606d413d817701da082416288e5062908264ac821f04120b2a162c105064d05de0a4815d11ca087c1a44073877e0e241628072827b027c05280a10216001415f839108fe091c1df852b0a4a295413c8e030c6618ec2e08611089e51740a4813d0b4e1c9441a84fd074104f63188391048e1c2427a9269069e39a204fc39108fe042c1238709027a14ac29288e504f2380c31985c1060a012c173859b013e05dc06d844f223219da182c10b027a02341c8847f0a561d2c182805509fa24e40a988a2860b091c1c882791c06042c09e86330b8211fc38483550c620c142cd809f02fa036c22783890cee49a49af43058a560c121aac391021604f423f852b01460c120f2c33f023a223a09ec39108fe042c12383bf0e1204f400c81e506aa0e7c02a87290e4a193c33385a70046113c06d8569049e06d435c84e10a520c121cfc247072204f40f28355016e013c13c8e030aba042c23f94e5073e0c9a1d0c36d07910e7e13c863b0d7e0c120f2c1e506ab01dc06d41e5827a006411883910216091c09280b70aba00f4027827903ca1cac1aa8b730c750d56395939283cb0f740f2839104f20d541cf86bf0c750e7e087859d0c750d56123839104f2380c193d3e30c650c163a580b506a90796123839104f2380c1c6838908fe042c1df823900aa1ca439285a707ba036c1938255060a0e7ca52830103c90c1610f9263066907961ee830504f20e7c3a58373040207921aac4a30eb63d2a0f2c279011a18cc49c85fd06aa2b2c25a81e4873f0d8c31d40198032004c05b413d872211fc0858247077e1c240b389110b36027c05180db0b6219dc03e813d073e0e841c48177078a1ca43338255064e01d4072830107920db400b819b069a2bbc66980f91a290f260b0874b148618fa1e2c247077e1c2438d825b0bee0ea42b491a501ca1b640e382f302c21d2c168863e8753157c22780ed05ee4b3a1d0c167021606d4073894e873f0e2c6db91188737042c39583f0872b01f41ca43918722036a1cad18704610e461c883bf048e494439443918bea036c040807d08310e3e25a808c84130e7c47b8208870f154409843778aaa34521aaccd301e62c9a0f2cee51df60794a7c8f2a86a7146c13c434f89b614021a6c08d0f5a10d449c43498c7609e20f0c10b03c10d16123858303c10cf6a56808c86671084046432185560ac42c7431d87ae50e218bc15109410c4e07980f518310c363608ba285fb21444fc42ed9e823ccc21c8f4c85bf151c0ce813085a30b441ab8353068a293a168c355131d0b3678e93d31e310afe9848283803a118a13ec30d1cc609e62a6808c83c3025490281e127ba0c2a124c407011b09240468cfa825713bc2a7408d825616a4635808c849309f457e41959fae3f643798fca811b0234095ca610b522bf40cb8278811b0a0c2d483c52622350404689e7025627a45f282b10dda)) (q (ReplayFast.packedGroup 6 0x489454087d90d820e5408b9245216101ee2eb891100f5020e2eb8d3f150201a451e8a6d0e96020c4c184c900ca29fc5398659072a1b0408b90b904a242b2041c5d71a7e467403dca8100d228f45368a15057e29fc4c184b10cb20aac08b87ea80d3175c3a58259053e453c03d808304be289ca10880100d1097e12f829f8e96175c9a38061109d09663a585d711062a043278a7f04b229145368a15072a045c40a425984b2097c5134259845a0edc3a58069116a020c276825884bf175c50a8005030a260a0f8c22b05262192067c185142901a6030825f00d2175c03083d50b364b54a108167226e0c7c01f81f080d3175c4888a81142a109443c875314fe04e44c18d8d14da12c40478a3d00d20aac067425f8bae24445408a7f07aa166c96a942102ce193c32c8a3d226e221c18f81f080c3175c53f8139130628544888a81076615f41ea859b25aa3634520829f14da29148fb80b1096214dc8788061147a193c1db825e86fb0dfc930431d86be07a418e432195d2092457242f9819a3c72175c94524690ac61be8830821344c41da8389294e0be40848250845f0dac11341cfa27e106a00cc019039302a416d4019819a02a400c863b031e3d1c2d78f5a831f0a5418a8117030a2aaa00cc0cd01820064294852b01720dac1f885af0e5651f475081c91e92063c0e682511e9a06dc36594951cad07361b581cf1a5907261b59251039a072469641cd8bce18cc14382550fb1063e3498f4b197202d40f4929e803302a405c8019039a14a446980cd05620bac1908f4904161a4c7a5822f031d082e105819108ed0c86a3e805b24a20c8413c9273009e22e423c8222864302e44698925031f063c79c42eb839a14a415885af015202e446980e311ca0ace1998f44856303340608ea10b5e3aa214dcf3506463d0a14bc05f087d0a467a083231e9909ee723874884e308940e7c22724e609ea0e6c0a90c7107269398278831f0ccc071c3ad0322061457340ab88963422054c0a901560a6c0c78c7c815702a40558291193a0aac60a40ab815227a40558bb705623272055c297053e301a054c0a908c60aac15980e3032631ac9ee8abd0642073c3108faf07020ee45d085a10b461b7c3618341220102a61ed93db0172073405489e904e207242cd817d26220334295924702b6514c143940d0bce2c0405594510e5e133469d42ad836e0acc55b42a38dbe33da0e6c2ad003102ae33c86ed02622adc7b540a99056198c2cd80a922fa16041ed817d04e2242498880cd018e073c156801902ba39440e68287044e02ac72385e90b5e0a8a0e6c1cd00623a2c744833307c2117466b40ab807e0f6c0b3821f050e089c13b85bb1422503405582ea855b198c415859b22fa0f6c0be8271019a0ab431d815d07e216bca3e803304f10ab61ed94e52262198c988836b16e61bb429585af0cf20a8e10a8f1d0dea3d320e7c0b911a624745b9886e815302e404484cd28f9006615680b90032033406380c10786038c41589090cc602a413888d3088a11fc5ec8aef1a1e0a8c2c98c37045a16141dd81cf0106096c6ab864f0af611242348e0888ff02e433188d304e22424054882b019a031c06082ab05622f4c5518b9d0b2608b42c283bb039e020c12d8bd10c9e15ec45e844908d31fa48ae8333092d11161e1846905622a8c5dd80b90032198c46980e3018e1112234c0b900320f0c33188d301c6031c6698aef088b1d842958444855b0acc156819d15550f0e1e18469056611de0ce8a9688d30f0c10582b11661112e1248cfc888b111415982ad17e9111668a82b117a910fe234844e842f085c4d2443d8b32462221dc0b30162012ca1044398f32134221ac007083510ae47280d888430e847aa440b86ae18ec18a8f1e8813112c94a8484880f065c39343fb8e5622aa1fac63b072a0ccc08b909887630ecc1d88abc87cf14a400b43e38a4a0eaa1eec11713f90f2e541898703222a8a1e4c185030e26aa1e2c117164e0f140c38294878b0c5408b8bd8878706440c2820b05622a8a1dfc191030a2bca1d6cb67033a2a3a14ac315022e2cd200cc3ad003226ac14a89c08033006414f8bae875b2f6400c89fc8407407481d820320090ea60c9862122462af2046c44501190e86316808c873f12dc0464395895202321c8c49f01190d56261808c86a710fc046434f881202321a2c43d01190c9e21d808c864710e404643158c5e02320f0c5c903c1005e1ef8016852b0a5c14a407382a201ca070c15b01c10c161a2865c85db147c35b413982720072129c25303c105660ac801c85d338fc08542cd868a52aa165c3ad0e310b1600987f684ff0cdc36b427ba59a09e213accd30d1a30da123d1e11e8d09168ab8ab50e4508c64cd818713bd085e4ec81871329082e577818516d908263a5852b233107c611683b707a60e720f1c52d0346015e02b89fc83a312ac04641c5841607420dcc9fd036b1e34641856d19061a5434d905c827b09543394019855a0062039c1670591015e4f9867f138d0066158829718f5003e03980190216003c2648247077e1c242d785a522ae1c9432786670046015c2b484f5234a476c27080e502c209143a540738032042c00784c9048e0efc38485990b5e14a429291570e4a1d2c3278667004601d402b8817048a1de4087807d00e609641c5894e8033) (q (ReplayFast.packedGroup 6 0xd3c1d682c31e910eb62f380270776072c7b990c10a7e3d221a7c13906ca17a42f382cd0e5d0b0e32d865708a216dc2dd8c53145e149416186ef0dbe3d3a146c5e71ec508de09c8365007e17a42f382cd0186114401385ed0e6e132c22890bb1cde414432b8743051a303470d41398bce009c061813b0272007408584511e92195c2578267030e1a8c1b58236827317b4013813b1dca04e406182490bd6179c2f48525069e3d240e286570cb610241d6852902211026662800f18310eb616c8eb6869f04ec0f2c5b7196d04ee2f385e9035a030c22881390276196c32b82490bda179c265852518a6303468b807d00ee2c546d58b8903061d2c1b581871a5104ee2f381e5099504e6061821b004e179c2f482010272042c947813b0b5e3d2209dc5b70b761ba432d865102763d3c2f485e7035b042c2d7928e827717a42f3810b251e17b42f5813b0d2606b41a785af1dc90d3e306810b0b6e174c0d78a010ede1a24022873b0d5e16bc7f094b5038906b689f8f0082773b740d78a010ede3bcc2e9860d0e761abc78941398186086c2f685e70bd216dc2dd85d3040204e439786e91ec6196c328813b1dba419c8349019035e2804357860d0b6904ee32b8d290e5e1a4c14e8c9f035a35fc32d865708a21b7c634813b19f106b6313919f035907962d78f6282730dac299836b018604e41af814908a21d2c10d80270bda17ac2f385e9040253540f280650a6107962dd85b70dde16e42e9868503ca0d3c0e241e5875a3b540f28f5c875b195c29783918b5e3da21a7cee5051606bc3578f490cb61944500876f0e76183430290268187009c2f585e908c6030c1a7881100aa0d940e281b70a4a0e421a7c3ad069d0fde3618e12875b0d8c1d1c11500c10d3e23180b9069e086c01385ed0bce189c2db85bb04020eb4377829f1e9e3d8489f85af07450f0e1b48016875b118c12485251ae50e8e14f81ad20d24034817826b01790e46231881106be1bb414f8f4e819b06dc0e240c388c609242db9183085e496c292800708c6004c2868b85018614a403040c383062c4a013c5eb0bce16dc24e83a3004e355c1cf89fd0186114c1e140c3874617b42f585e70bd2030c066839100c208841d6836919a63b8416c815f1d650e462f485e70bd60e8c0138d57073e27f406180cd007e12742f685bb07ee086c110831301b205446ab839f0722118c1008da91dc23ca47848ef7047e012431b8f310b5a169c32485690812149426d92691d66054c16c8ecd19a6012c1ad814a88133ca4024860f0a62476c28185111d9a10b414d87df0f0a01121fbc5e90bce17ac1d180c3019a17b411083ad9dc23c241d68f18879f17b410f4275847e09d21e3c23f18950eb61f0823f05aa09d41e08cd2819b12740e240c38b6e0e8c0138d57073e27f424e8cb6804f17ac0618f090746009c06689fc81870e8c01389fd019a0c8c1d1802713fa16dc785830301863a72013c3a3093a11442f685b7040202e41d68cb7078e0c8c01342bd847e26dc15e8abc804f174c7858ee3047e00b44db80bd0ee6099441f8f73004e3cfa1e3c5eb0bda0e8c2f3849d25820eb42db8cb708c6160424e85b71e123b84794823f1896122c2e28f30875b179c2f585b7078d0e8e1d183ac878f12741e1ccb704410f06a5390e4875b0e5404943a3893a17ac2f385b7227e32dc1a5c2210d3e1a4478842219e7a0c8c797418d844206340cc8a92855f142c32d8abd0332060c15743439d720d1475a432f9e3a3c641a98f1e835b432c86c806f0e91000e0b980030ed606b2189cf4506463cda174c3531e990b9e1a98f488243048436f8ed685bb30cc6188c23167a2e743b48c0e8587196c40c410182022b52157cb3d07ee2db2148cee5005a3caa0e2c2911e6501c603881c4810b02145fd4071830e01c20f3c59b04f2466c0f392468547021405a852d1a1e0ccc853429f854635f212fc593096501c603882dd1579041e694810704be30da147cebb02a63b5212fc65908c2355a079cb1501e6096666280f515a907d61898abc83cf461420a92cb0bea374a0f0cb890306063457440b783ea02da0d0c74d1015060696b80da81ff0cbc21b801481af10a40c084630c76079c83f905b0f2e1d5c06b858b01fe0f020c0c35906ba26f207fc4630e6e0ae41578df48087042c3518c3b10e245743f28042819f03fc00b40998992020e17380d880f7052471283d50272166c71e406180d2260c03091ff14b501a604c8a7f00d2289c15f8a4100f628f4115806114b60a3c1d185d70e96242c26485810676033c04187930f2a1e243e2872f119e0d2c3848a51149a4f940f083bd058632cc2048dfe819f175c0348a270b36018452d90f307b20d0c528409994fe045c04c408394fe01ec51e806114b601a451382bf14820f1c041409980c201a451385d70e96242c3978a5b00f628f41d182bf14820a3c8dd87bf0f2202643e187410f8a214c53f87030e021af40d0852514e61b1452682cd0c9e2914352409994fe01ec51e806114b601a451382bf14820f1c2eb859b07b243cc041c18114d901ee2eb93470e9501a673080618bae01a451e807b14820184540872b14fe02d4522881280c329fc03d8a4114da01845138099079e01a451e8873142901ee0348a6d0bae1d2c0418a7f00f6289c06789830992051403282e914e6) (ReplayFast.packedGroup 6 0x5c60348094827b0074141809480d70c8c767401d85b6062413381970bae072405c8c6b07aa232c00e86ed02e204f4035420b9db205547934135871e01244fe410b841627f2056c529003a02b416a82d307a209ba056c529026a035c29380ac81af0a3431d40ad88c6045c185810b007e4f941198543219e4fb406b80ac861714a4a44830a85ab0d8413a42d38f1e2612146c363004e09942a4863285130d541ca89c884eb1cc4085830a84cb18ec0138748846714a411982650216149c33c92d30e61099613a852704c909d600e8cb1130909961198679259e4f8c38d846309a243f434181b4846714a400e85270512042c33c803f01ae08cc3b683a484830c4c7a84237830626a2110c35107ed086e290923483ff090474241dda0fe41ac193906e839715bc0c3873882f34114193903e82e708b44b48280803b05cc231801d061505ce231801d012a099c0cb806106c20f64137413d82f20ccc82140ffa4e603fa063c2211e91030e1b9832e818317cc09e40a98b0249f2046c63b004e18ca043c47b12fd01261aa839f1aad01063498f0c804f010401385ed0bd6179c2f480491dca023404390fb1e1a07147a48f1d05aa467c7a5869319a60b34a5390e50e5d02360138f510093012402085ed0bd6179c2e98201011a0254265810b08a203047b180a90186138c7908ee922a63cba061c7370a6a042405640c18092023404a85e70bda132c96080410bd617a40608f191e66042c02085ed0bd617a406185a1018e0b5411f80a71e2e0f0439b40c78e5a401a061c463008217b42f486590d861b042ca862125321e5c39683ec818308042f68041011a012423182ad018102c636185bc811b012402085ed0bd608042d7808d01623cdc060cf170d263c9c7788f6907c208fc4db8f7311161dca058c5af051902a62f385e91ebd02362d785e71ec616bc02083f10bd2179c2f68f171eda3c9c77883e105aa09d2024c04902e63c5c0608ea8809302e426885af011a3c1405c84d10bce17ac2668581018616dc2dc804d22960124058859b03fe07a401f8f170152286c0638e95052e205c4c04173817216bc26841398b0210ec061c06300b6121a016c02d081d023602085ed03ba087a043c041079d01268fa917f090d010602085e7010e086c77f4041840217a42f385ed00920104043925b069e174c7748ed51ebe00b46ca8f61008a1df43e787711126103a043c04924b604e40e580c1010e17b42f3808d1de23b142d784cb02e6118c04a92c1021600743f9408d8c4e012420f8027011a1f9c43387e321da496c09c8041010e0cec10089b70ede1a2406185af06fa3b6402287008187010409c8201136e1ddc3ea823f005a072c06085ed0bce174c04a810b0186103c271853506d20fcc96084ac8397010402492bd0272086c2f685e70bd216dc1008e9b1d323a9475389b70ede1ddc34487d522f60d3c01e85e1103a3a5c11b82d28083012495e8139043617b42f585e70b7208047708ef71e5e3a7c11f8041018238ec8f48f308093072c04385af0272179c2f580491e5e118c349919f1e61072e02485eb1e6d01262f680491dc604e410085e71e7a26dc3bb87d5005a072c043815f04ca16bc7a24265810e174c1ad40498396021c09c821b0bda179c2e9820104ca012476d8eff02be00b44db87770faa0d6c1bec21b010e16bc782435b8a6a138c26880c3081d09963e6876f0396021c09c85ed0bce174c100834f04ca00b40e1840f059e138c0af811084cb3ba4132919f1dd5099634984630b5e3bc2024c2010bda04e402481cb0d1236bc40e82651ee63bac169c02d010e04e42f385d304023dcc7ae815f136e1ddc3ea834f081e138c1c88534839704e410d85ed0bce17a410082d30056072c7768f411e063d7c2ef91e50ede1a246d7881d04ca3dcc7b242d39d6a3abc7568ebb009200b42ef876f0d1236bc40e82651ee63af20e5c2d309ca021c09c85ed0bce3b8c79e82d9047e072c4d942d389ca00ac09c821b0bda174c100834f081e1f343eb86890e7a0b4c76d80491b5e20741328f731dd50d3e04381cb88a2030c26640fd809234d2043c1390436009c2f685eb0bce08047728291069e009c2f58f2b24b6072c2f680270bd60a4477281390bce17a41008f491e9a3adc76885df047e0b6427280df0eea26cc42d87550186021c07e81970129072e10d81cb0bce17ac2f6802705223b9409c8201069f3d243458f391df604ec6d782651ee5072e013834f02be17b401385eb05223b9409c85b70402072c22894d522f60d6c0af85b70ba6118c29a84e306fa0aac65b809486fb46d43bb87d5081e3caa1adc525282d072e01f81cb004e36d21a7c15f09ee14d42d68f508273009c09c8f0c85874a3c0d684d0855b16bc21c4237a57a086c8cf8284827304e411b424384863a1a11bc4d10f323c5a09cc5af1e2d021e06184510436009c2f685e70402133477281390472221c4218a010ede1a240438f0d0396467c09d41cb8b7216dca6a917b29ea1452043c027018604e44018451099a15fc7868451018613342f485eb0b6e345c043917b038a08042f680271dca08e4500876f0d12086c2f3813b1ee6072c1dd837d139a265c156413b9e723bec9578f4a8273114426685e71e92116422884cd01123a32061c249004e179c2f480c302720b341ad82370276))))) (q (q (q (ReplayFast.packedGroup 6 0x6644cd433b85be07c410b42e9885609e20f1ced11d9a0d4c76940479eae0ba479940118022072c0b882ad007e0cec02481e3074a179c3a4919f029a023431d86170472321c10080470e361c7c1d38f4f1e963bec0e286f51e3a08747868c1107530a44a398ee4874f46148d19251230e4ffa1d2c3a504f21d2c0d48e0e83c70cec0248011055a078c3a581a50352247470782790bce1d248cf808d0c76185c06b85451e9e3d2ca048efb0dbe527a0f1c33b00920ab41d3919f011a18eca048c870326078c7a543a7839600440b882ad007e0e9613c92cb1c1e468c8d684ef00120d8a19dc011055a0e0c1be827881eb060c19f8b89052a03d47e24011855a0cec0e58171007e0e9c008842f074a321a008c03f02e2072c1d381bb034a1d2c1d4801127361454a0b91ac875306948bd8c8703260b221d3c16703be05f402788e507b649dc28a43a58326085a1cfc6950d4240f21cac1b708223efa085c117021504fe0978303085e45ec09f81de87231f8408b81ea871f20a40cb81a3157d0e0e29091a286fb04bc04642c9859223b216fc2df05f908c60c2833e842f0df411840e381c6085a1bec3bf099d0de65a789fc831f063c1ee41d1872a07444fe4375827a05ac8954363a73615a2118c231099d01c6038810686b7130468a434194ae061c1a082a115790d3e1f093c11f050d060c387c7153d0cee0978cb6815334541248d56800302a4000413982720002195d15900010c66947800083cf079c000430f87ce0002185c43d000101ee03d800081330264000430987c60002170c3fb00010826104800085b74a340004005800a0002107c20f000101960328000828b051400042d592220002169d39100010b2e286800085830c6400042b989720002152c42700010a763f7800085331ee4000429397de0002146c8f500010a0e47c800084ef242c000427592ae0002139c40d000109bea10800080ab01540004267a9e20002125d4e5000108ee6c6800084671dec000422f9a7e0002115d149000108a64b7800083e34c4400041eb902200020efcdf9000105fe0bf800083bb166400041cb8b4e00020dfc5a5000106ee2928000835314ac00041a58a5200020cfc57f000106762cd800083271cac0004189899200020bac5b1000105c62d6800082df16ac00041658b06000209ec581000104d6313833c825f17540078c86810f00042cc84c901b601fc06c8279100a11f423685b70b7206d40df808682273e6c9ba40f9804236ac4008ffc81e33cd47a783531eb103ae1a28f4e8163148413c40a787962f6c1e4819d1339025e2b492690225025652181dc8093012409a89ec811f186c00ec48922f5000613381a5003a05c400e80eb03125384133813d0312007404a819301d6025c00f80010b42167c2d1862107520b041a0887126de1eac2ca890d0a4e1b32000c189012e0f4c00e8095003e099c0c9800108c603ac05885f9014e207c43c8853011e1644152862b27061a94829849d0cf61f649d880d921ba09dc1ff408f803a025400f870b027a1ad407585f904ce118c40f887110f21e2c43b87410ec61c141e68193014e0ebc1e9874700020dac0978faf03d6089c1c181bb191a15042cb808f0f6a045c231881f10f2214c000801d012a0cac1ca82790d56205411d867b274e3a3a047c01d012a0f3423183790496019c069808f022e05d4184830f0e0102c613383af0312025c00e8095003e04f40c9800108c603ac05886c70dfa15f440f86591b921b0c438887710f616343b187a50e8a0dac11381bb0ae2165c078816f05c2019c1ba80d3011e045c0ba811902c2241c7ab40f1803a00041b5822701d61bf4361819308c604f407780f902c21b94293814f022e4c64a3f90c68163099c0c4800108c60b041a080b10afa196436182cb037608bc2318dc9035102c60c4801d04ce064c000846301d602c45de8588816306241a0800106d63c7c08b8462812f099c0c4801d01d60594454801d01d6025c0c9800108c60a6407885a30b1e18840ef862b0162404c82b827303f103c600e80eb012e064c2318299000208ac0cf862b01e22ef42fc419f803a03ac2c8858d046616220b2c18906c20a0a097cd2d0003000402ec6170119010e1e890e92539000631d800125760a340cf804306be0d94133805d067609bc0c9806080bb0074075812e8087099c04b8627003a03ac02e804301e204be2c4813d003a03ac257836b030616fa078c463003a025432c81f1025e1faa021c13d0086163a02ec463027a0a64149804386d6167c0c1873e8003067c2318275045204f400e80eb0e3a0a340cf833b25760004327826700ba15f4231813d074e0a740e54001867604f400e809500024b0410e82b88003099c231813d0086000407881cb053a0592021c26708c604f400e80950ade1aa40218686833f0a34169863b043a067c6ed83b70311067e09e801d01d6067c38e813d003a03ac0cf84af0c760a341b585bf0306099a0cfc19f05a6118c32c8f63003a03ac39642d38bce007407582d328f619c4323934503110b4e00e80eb28ae0622146c1890507007407593ca840b0a0c76e82051e0d0a0e5bb895c840b0814779426f84ce15f409e81830aee33d436342338766058c382856a834b060c0d241c98c2a32da0d2c13d0349062602e813d08ad05962bc816508c5) (ReplayFast.packedGroup 6 0xe03b800301a202343088617050a0ab47b18f1704da3da43498c9c80ef0ab403b80610006022c2b1856100f6099c28b80bb1ec501ee156807700c2000c04580d100fa03a4054872300f6030408682bf045602d41ec814b00a204543378158821b062407ac50b0e6a195c219407b81a206241f8814503d608ec03d8325028e0fbc1db94c08153158c2b080a881830ab40018f6280fb01f4156807700c2000c04580bb051e13cc29840bb81860cf406881df012a02ae0f58734812b1a747ad407d855a01dc030808b0ac61584218842f22fa170c00984e124d2131203bc08b01860ab403b85c3046600e203bc1a503520ab406184e1002645f401ccf451eb60c9c79b4003811603440c480b9002204bc03b803907be0fc40a281eb0476483404a8675076e0fbc1e8807d02a206940ae82751ed2223c19f811702423a8c76981f3000501f60c480110cea01f40a281eb00c2004433a83b707de0f442b18561015606ec934807b098902ae7c4801123b602aa04ac08b0312004403b8039025e051490680d1047607ac1f88563001e092c02a83d109e246942f782ef14be08a41b382e1298201840fb80f507222af47518f5507fe16ca03bc18906f900e60c480110116158c2b080c301a200e4007825704aa01f403b8f89017605ec115813f074e12ec8ed838909ea49a4180836d012902ee01c800f0312193c04584d300ce127405d80c1035201840d084330a161cd40c6810d08921c142bc859312624b1c0b18a8a818306240078f8904aa095c008864f09a613840728979001e019c59580c108063db2060c00f0312127403081a1086607842858735031a0434382857504c624c45a940bb807201f40c480110116158c2b081a50376145c03080aba94a131201cc1890022022c06886750072158c2b0817f02f606cc39240a989e2446a01cc1892982004404585630ac200e40dd81a924d2136c0308147098900e604585610c9e06240088675025e53048bd80c30ac6134c0688067093a02ec0d280c1007202ac08e80a8807300e418783c306ba23f41de830503fa190c3238285296d0476008864f0642047412482b31a0104765c48cff1a2615ec19981171cb224c2060c0c3031203040a1811f06b6053408e8d08829b2e240c380390786113208ec35b15d215ec08e41439aae311c1548d0119fa0ccc08b908a823f019c24e845f0ae61fb440384e70d7a094c00b811f023a04d65938d1b0ec2334a08fcd0b15ce230c653411d81860344033849d0892045c7248ea321163914248854a818304d481d40bb8186019c0c4849d00c214c40d081e10a161cd428b8573049222f422487ed0176201c35e84e904a60c1c18b815305523f6a045ccbb0046193c65d8023070a0e340b38189055a0fbc8ab808b00fa01c2045ccbb070a0e5c0b581890116096c08f81a9023a071c31d80c0823b0ab408f81a9197605a41c291570186047431e80c0823f32ec1c2839702d60624045825b02d20ab48ab838d07de047c030810f235a0304249814d0a62050c5218f26829b071c31d411f870a0e3415683ef034a047c0e3863b1cea0e141c683ef02ce0f1208fc4030cf23a0a060ccbb070a0e3415683ef02ce01846dc80c10e6904760d488c08187062442e92d7230a00cc92885b9033e0a5c0df84ef1976020e1c283970106108a060cf170d3a008c65d40b183d60452041c25b298101a608f811b152501360dd81a9016201840268b8d03062c72026c1bb035202c40608b83037606a40348061023a03040588083028a0fc406183d106be0fbc1c08bf3062a3f949138339120a013406c40c383761bb471981bb035202c403480831dad030619981bb08563d12034c1bb029a01a40dd80c1018501a60d48068829b03040d480b116dd030e0c18af2818306a403481a901621eca041c145010502c60ce8175033e14c2044c4c7018501ce03981bb01b6036402d800f011653048be80b080e7036c06c805b030209e402780c100e606948be40738a6201cc04440c180b6003c3d0408982ca1c2402785ff0a2901ce3e4874a80830d2c7a580c70696010201dc4db0a6100d631d91350e5d00461568011006a468c01d812f06fa460413c403b802210c401a804923460ab413c919f029a023431d86171e9608e42e08c8704023bec38d81c51e1a09ac09d877d0efe1dc43cf83a901820874a3e8f1d07c20ad201ac011055a00d40c98675190e0edc046918104f246142f89251128100d600882ad006a06940d48e0f0076012403982790bce1d2419d8f4e80e706a470781a524b610dc19d80f080770044156803a806b00441568035007704bc1be9181016100d63a58011055a012401d90e3006a00bc77281af086209e42f38749233e0534046863b1e9e3d2c11c85fd190e080438d871f038a461c2f186af07520e3c3b7873b0cfa27f48d98b2680771d2c0038011039605c4156803f075e00ec0398279065e146c0ab834c80e700fc0b881cb0e9601cc0048e0f09de0d8a01dc74b00e6002c16480890076001c005918504f2460428d93f50baa0c7c1ec824c807700ec70785f109f213bc0dd856911ce1914194867304462022044d2510112093c12a82792302146c9fa81ef1c020dca1d7c0490e960ab48cf814d011a185c7a582c91df63c341358a6b071d0eb60ab8eb6874f0f6409b87f4874b)) (q (ReplayFast.packedGroup 6 0x153c03f803d02ba036408f812b25e60d9c1b4835d1f32110c13e834101160b7201ec003080a00ac07d82db088e120c03f80790e9e037c0d281a9020e0c8c00e8279023e04ac78d919f0d3e0b3c1f08f3f0c8200f4029822f021100f63208f1b07c21774202800304f202e4047809b0402086477c81b10c1209ac8e882bb007a1e74082883d1066037433086ad038a1c3c36940539b6236b4771808b1366014c6198c2f0762097a07dc0df00560694083801d080a211c08f40df8056114c00e402b80060694215800301b604fc2288323080a05440a181c5028e3ad401585e109ca1f4c3aa80dd02ba3b3c06f80fb059e0b6423c8ee281bb3ad400180d901b611440a881611e36012c40680dd0ca5051e001840502860714191815f1e36101400182790bce1d2437a829a82871014001813f01b602040d49225062504fe0088353080a06940018f5b013e0c4a095c003034a017417441219e320c8c78d405d8006036495e80030436467c00e80c7023e04841918f310c82122c31d919f1e620804303805d1ded0486001821b1e52467c00e85dd08a63cfc001821b01b60074132808d1aae0a6c2fe861727c61d3c03f8ef9038a4ee40d886af0116195208fcf0906463c2a08ec01d0d361a7c78740c78006031c0da80d925d609e400180c7036a14840e740c78006467c04686150436010205fcaab17ea1d845fd40a18cf206dc75f4025875a3c7200ec0bf004a00740638dbd1b7e0284072804d04350436019926b246a04ac92b40e58396086c06d852109de495c93540a1804a007406380bf1e7a3d240918dbf1b7a039408e8f6303964b8c7ae848b021a3aec0508e90823b03947b18025003a36fc05f80c71b7a072c3d8810d80660baa072c025003a031c05f812324d600cc7488ebb0f624a0a05fc01d004a3cf47a483451ea502860b68994813b00fc0b781bf259600dc27d846513de32ec2dd809d01ca0694270409d806e5292012c01d00be00941738f5280b3000c2664025804a3cbc7a985eb0c2a01643e8841880b318542f58dbf1b7a53548c190fb0606001c77f8ea508360c2c232846d1e923a4405f92e3109201647ae820101390096797811d0a360094965828f0219009608e81bb259a3ba42ed851b1daa14647b0850f03ba36fc3138dbd24ae3a4487d80251dfe2bb4022877d0ee2070c16786f31ebe48cc050411d821e13e47af8d952a05043e8be810f085d04560d281a9046645f4087c5b7086904363a581a9034a28b2083c003085504061b984c70e663ed41a28fb281d70d0c75b40e99eb2030c06840d39e860c9c79a40d181d63d0a061c2ad1edd02ee0e5804c8157000c1d181a5085602ac12040b185363d3a055c00307460694215804d0a4206049ba841b058201f62db808d00060134047913f00f9025685580eb219901f6001804d04f206040408f4500fa3d42047d2cd0bda09e2045cf0b1e7a08fc771407d85c60d1403e90c920b60f1c805407d868a122c8654069941e01a456e407786e627d41b8407584462fec68d89c5192501c60cf813d25ad004e18681008007004c03882ad000601d478b40038312000c046812f003b0ab47b140038006030c00e400380e2004c00185eb0be20ab4171400380e2000c069801303121064004807716064e6c2e082ad011a0b8a03bc00303121064003800d003a067c0df84ef197501c600180d3003a062432481a900c201f48c2913f058e022c20c825d000e003405d80b5057e019419b828f055a13e41618070803b00748cf8077031204bc046801c80ef0ab478b80131ec601d63498f68803b007403a8013055a01dc04a8f5280ef0ab403a905a803b0624097801d031201dc20a8011007101d60c48077082a004c03a8011025e022c00e81790d2e023a045c18924fe003c927407581160ab403a80388117004c05582ad011502ae00982ad21a61a5c82f4077802644fc1568077011616dc05590c917c2007401c40ab802644fc1568077011616dc055869720be2f8400e81788157004c89f82ad00ee022c2db90d317c20074047d097064e42a2045c68f21961a4c82d40778b6e0232009c189011e004c03b8f730162105203bc08f00ee022c030408f802601f61568075233e00e203dd0fb02e501d6001808e8027062403d918500ea01f40f5807700c2004c05582bf1a4e066406881fb1556271456140ab80ee02aa068c19d0446089ca77916a802701dc03081eb00061cd400380131c9501de00181890352069420a84170b7616e400584e100ed01ee03a807d01820076001801c80eb07ac0c480030b8205bc0df803f00f610c424d81a50a1e01d4030807705961cd203dc16f03120ab400181bf00f601f401c40b1835202c403040c3800606ec24d80c1855a00e2055c0ab00c102ee0ee819f09ae32ea045c2bf015501f60c4808d0b82000c0698b0303d605bc0df807b055a04bc30b8d5700fa32ec0458f691e2e3d8c05d834f092609741fe40bb8006062429682b1020d022e156816f031204bc2db85c3048a13c40d6407d800606240b3838500464b9c8ab807080ef06fc0b7807680f717042db8415083213bc03bc009000e00fc2278a2a800706fc0b7800280bf185404640038312000c14b805f0b820ab403b84310bfe10bc1198013000e06ec030810f098901de00182ad052e1704061808d0071) (ReplayFast.packedGroup 6 0x58e1e8833107023b1a0afc3ab06f626ba0acc475139a06140094103831e3d5a02bc1030462015a0a7c88f0dbe0a7c0f98c748077137c01d414d80060132064c0c91d25051e0e2923502873d5c7a083451e9903260648f4e81a7034c7ac413f833a085a084c1a5022a042209ac18b170104ce075815300a104ae9d58d891dc60d14773410788823c3204ec2b70139040600182c881e73ad4070c3231d6503460aa832e80a30144767406b80d63b42066c411019a19640fa40cd84b20b3c07b80f2815f374c1b740a78376033204ac475037a060c56786c115a9014676983451da1002608380010a36020c00480e101d605040d2811f259a014405381ed0f75014628d80e101d605040d292cd00a2018404a897103da0b2204ac141034a4b341aa91fb03da1042028cf471dca34c4109832901bd0006004811f020e020c218803703e204cc028891d012a00044f18416812b02544fe83f513e500064f191f5015e4dd40004051886203ea01bc0830a610026028851b01f604ac08f8107010600249ba8037083502560c78246806f44fc068400982e2014428d81a503ba00fc095811f020e020c9668009243a059c28b8143003a00dc4aa829d047651f412e81b913fa26fc6eb83ff0f6d00de01b81dd012a040414e8135027d050e2358e0e827f19e44e683dd1ead04d6075943f02ae0182080c2d1020250fc4b8409582ce00dc966919b05fe1bac209846b183a04fc168943f047a26fa028c12b023e041c041809500a20ae4298811528fa04d209fc29d07aa0ed49e74135923a1bb4428808a81a351f40dc4095820e020c0b2813d145a105c20a83f9000e239c0a785bb0b6e05740f386ef03fa2dfc04a4051807e04ac083808301a2014447385d881a3182c0a78167033a446a028c107007e0574028815b023e020c96682ff026a0154376875f014e059c0ce812d024e15a4a488f2501a2222486682d71f9104d60ae8083020e4b340ad82ff007e014409a85b71c8e460404a4135807e106c0058007029e059c0ce856905da524404a405181064b344bb820d00a207f42e185b723b6106c2b4819d029d04ae08f810701064b34038803324a24b5c668846d083616ec2db91db230200fc09a812b24ae06740e58e4702920c640ae815b05fe02542e7820c812b0eac3af80948257020c20d92cd02ce0e4c1c28423029212fc17d805102ba08341d5812a826b020c20d92cd034a145c0b38393070a0adc21184bf060201441b7820d061204ae0c78e72823f041c04180db00fb00cc20d85bb23b64b5c08f80d9007e012c2119257039601f2090c65325ad01f6928807c823f146ca5a85b70055041e218827881e31d7c37680f080d701ac76640838352041c0414109a9aa4bf407840838352020c03040c1818209e2041c109010606ec4d78315133606640c189df13520b544ff857d0c76047c3768f58821306a403080830212266c0cc89df010604240dd811d05aa27e44d7885113fe15f408fc31508160d6411089ce823b08dc4cd41098352041e083831500c2065c084863b164e0d547a34109855a18ec7ad410780c2065c556410589de067c2b48945245503ee7a88f5b068a3d1206fcf1d1e360d1478f40dd800602fe08f8f0c8107000c06c8083000606a405f81690ace008c32794bd054a012c8d68060817f020c001803f013e18ec06d803d0006251413c4083800606ec21580828177000c06c408380060d24001804d002214840429185007e067c01e84ef083216e404188d10ad1027e001808f837610aa042c00301b500f600180ba802f000c0d28085013e06a410d8017007a09ec046811f02420a6c1f086f5038a0c4ca4781cb053a04c2042c003034a0ba40d281a9007a005c03c800301b6019c06c92cd0a42182c9ba802b023a16dc7299349017e021466986cb17b101e600182708057000c290841a802f00f400180170c76035c013813302520a1c06d80d9006239aa00bc03d0056005c047929d0352069400181810a42106c037850911be036a00bc03d0352000c06e92cd03021484305937501b6036408e806700f2237c00b8161294e44bc08240dd807a00ac047c1a50006036c06c827924e6013c311822522ca187c19a88df0eba01cc097865f003900f60d481a50006057401e8181011e035c174409b818e005a047c1a9000600f40c081a505d2023c0d48003007a06040d2809f04f6023414d812f018e0e1a047c03d06d60d84029c1a90006060406c81a50c7609e40279165025e187c063829f01e100f600180db00ce03640d481a5010201fc01e836b06ce0d840e9805308fa48d4668841b045e031c2db8e53036e334c10380be80a700f41b5800301b601fc040836703a6069450283610056000c31d827901e249cc3af829f0742080a01ec00301b601fc04081a9007a4b3402993c706d211e201ec00301b605740d2808f24a20ba400180db24a2027c31d80d704f60f0c01e408f8006036c03f80670352014c91a811d011e005e0d28017035204d41bb408f8006036c03f81a9083616dc91a808101b206941b4835d1c8e394c087808f02621d7c9d582a11b89023e001808b81a23d62029c00301b601fc04080d902ba06a40d2854f085609e408f805d06d20d749798f9908860d04913803d82620a6a015c1a9034a000c20283230056041c07d84830e9e))) (q (q (ReplayFast.packedGroup 6 0xdc402981410591014e03a805f009208041b982f105e60dc40dd90fb1b2a01dc02983d9020202cc4dc83151e5a3bf47ab8eb918e63c3c13484e5018a270a03dc0bb00f30c0c02780b680eb017c87d88dc80cf0f4c87d86db050a0a0489f839880a702b41eb8076806f002c01b40498402212487d88dd0402020c966400d82d20034329848e80871cbc726402f805e531476e82131e1d00be76f8f1f04223c1a00fc001040a08041b7930511b9006608880178756123475f400b800206940d4801702ba002c00180db01b201f402d804b003218ec132802700be0a1c05880dd02ee00c41f08021025204c200cc003005d002e00b81a50002010c00c82ad0676002c0f886ed0862022a00cc01f02ca00640ba819d00150066021801f002e06a40d2804900ce014c00c4067837e05945f08c6d08ca02a418c4053834a005c0f886ed0862010c00081a50676034a024c043002e007c0b2800103520694695801903e210c416f86ed01a5010e021801f011a170c0b2863b004e06a402482450c9e005c8ed84cd00460012021c63b004e005c0ae81a900864b3414340498002069419d81cb002e06a404685c323b6000401f82ad008646640d2861704ca48d400388410636017c720801f0c4e234c0ae811901923c944fe80490d7a0b344e482890666427a024c6fb10be1fe44fb91110b2627ca021c05f04ca00040d2833b0161007e000872f003d00be03c8008803f005c0ae81a9008601249668227035201249668043005e00040d2800311a6007c00b815d1e8a115400c833303e22f2c5f88bed12962f4a024c043003e00e2021c02f00020694001826506763dba017c01f03520004017813d02ea067407d82410436085a017c01f035200bc8cc8240805f03ec00fc431002f000400b801f02ce085a00fc001034a005c19d801f04ca030c00081a5002e0cec00f808d0b86017c31d802704ca467c01f81a902a202c41048e4108b603244fe828b1ede072c18d4017803e017c31d802704ca467c06b81a9034a0004001801700563c340588f4b053e04c40a782a9019e371200fc001034a007c00181bf003207c40ef882102fa0cec37688e506fe0e2c06982ad000606a400092cd17c20f9413082a720d1007e0d481a50002007c0178279259a010c06d802b01b2019c9288049078a01e41b4809a809316dc0d481a5000207c415f80a30336391c8b58387054601d2021c02f003e0694000810b03e20cec376808a805f069447281df0856002a00fcf47002e06940178001034a3d1c00b833b003d00be0b6800a80330ab400081a511a6038c159800102164bf419d90d08017085c000c019000206a40d2800b03e209bc11d83d5025a049c1398053055a05c401f802f009202d49ff88e5082e02c40a78f4a805f06740b38d810ad2476c38985bb0b8602349ff841b04f1002e063804300f600bc00c80010352024c046919f1962185ca47815902c60ab400580572179024e04982ad01e1024e0638093005e0064000800b016a015c85786f720e503c602181a9003201ec21481590cf2000405a805721ad031e021807b005e006400081a9034a21d4132806f0f52002c02b80c7055a10a40ac90d6818f42bc83986f92179010e00c81a50086069437680938032000400580b500ae42fc15690d880f7064c029c02f07e1010e17e8547030a0702017c02f02de0d9c00c81a900860154117824b259e4f8c2f7838d0ba21acc00284cc8087006401782ad035200041b3836b06c2057413780430c7602cc97b867902bd010e31d81f927c6015401a402f82ba09bc1b58361003200040d2816b005e010c17e829f26c20d5402b8f4a80870dac31d83610032069401782fd053e1d7c1aa8c72805f0dac31d801f8212022a00cc001034a000c00b801906ce0dac1b080530c7603649b3948b154a2814698875f01e204540454019800600fc00b8001035206941f885cd0032073406c80e5124a023413280b51e9602c430b8043029d006600c80030c76047c0b04019800600040d481a502b6036c06c826f00b6006431d855d00064d2492e875f01e21bb4087808a8033000c06d802f01b20e6c2e683f1007e06a40d281cd01ca24941328251028e05dc37a80b080030f4c1258000800b06fc2338cba800300041568b7307a62f8c0028019003e09bc0d480358cf20564081401f80020ab4340400180020014005c1d10125000600c800b27da002c00c81a9034a000400f85cb0cf1007e00581f1007e001400c81a9003e0ed40d38720803f063c0ac90b08017002c00cc3d3011a18ec8cf861722523eba005c1a5035200d40b9801f0032002c82690b90d3a42c201ac01f034a00141b392ad0c76000413786ed031e42c485986f520e1007e0d286ed000a01b40d48679291e4ab487e8001046609bc0c78fdf046a42ca00cc1a900324f0c33c4019834a1bb400293c3003e430c17e80192099007e01a934b003d00d61e9801f006a002a00fc7d9011a002e0d48005139a00640d286ed2389001603d81a9034a000c00b801f028a4f0c7cc8005007e072c0b4800b14aa05cc06381130fb2023413c41738cf21bb40b9407b8352069403d8003002e007c0a293c3002219e437680c702e70a7c0db90c280f70f4c0d484cd02e60edc44a822d083a01ec1a441738cea0ff400e416d83e21bb20b5c1a51409) (ReplayFast.packedGroup 6 0x65c034400d8dda00040a48ed68013277c001c02300120034005800301b6036402d804f005210ac2188cb721f606ec28785c30b6e088c11292e9004200ac08881db0db203e4007803500c100ae17282f101d900a601180030391008e0058061008a0234011812f005208bc00e8051001a01148cf808d004604bc0018041017e00a4117800f0016018415f8d2703321ef2014c045011a008c097919f001200340018029008200ac3978265016202342e1835f06ca0a7ca1280a680570034022919f011a008c0978003001200a402085c3004e002c030804d01561b4c1b2811100ba0e52014c00b00c20034001802b01b5008e00180db008e011404686170012087c01d8029001a03cc00680470076011401781af04ca000c058919f005a00fc0408451011a170c2fe8009004e002c030820101720bbc0e286af0bc6008c1a5801d047e0af432a8f30804701fc09e803d0016193c237802324d2336201dc045233e00a40168047007e01fc09e808d0c2e170c00480270402003401e800b00063b94143829102763adc177877d038a1dc42f185df0386008c00e82cf08de025a016c00d01b900a600680dd005a011c01f807f010204f4022808d0c2e467c005806100120804006803d000602e406c802f02a600a4035804b10da194c01d856908de0d2c00e82bd017a3bdc1358f30808f0114005806100120034001821d005700ac06c402d81de011400580610012000c016821d004900b600680031e56000c7728451008a023430b919f001208042f28057005a011c3e64057805201140468617233e002c03080090402000c07b81c30ede011e344813a808b000c0068278805f3b8c1918ee0805705dc0aa815700d623ac75a80e11d6d002631d80030012020c006803d0016078c06c827925d60184068815300560a740178f471d723c3c7aa93130d32011c0db8cb105e21f6c3c38c06805f000c004802b04de00f414e800d03c6002c030815301a209e406c92eb01060a5408d80451e1a3d2c75b8697005d0116006800306a60e7c759802f99ee4c4c1ac81b7008d00ae001800d0012078c005806101a200dc13c80db01b2016c044837127ca01e2006c003001a00ac02b8045001a00bc00185210302083c20c806f013e03a202bc00d005e000c2908383083244fc0da4045801a46140178227000614840c08073041e0534397835f053d00ae0418180801b002c030800301b600f401f802b005e1484005800d128a495c03e94a50265003600180d900160adc022800c807b002c0ee803d0a6100ae001808f000607940154045809646b2017c0030436002c0308123000606ec01e84ef005e019401f852124d6021492b8167013246b2017c003005e1484935402f811a00f4277803f00ae13e4001802f06320a4c1c280e4805f023401e84ef007e015c001802f0ace464c3978044805f00f401f84ef06ea023402b8003021a1cbc7a8919f037618ec132800b000609dc7b4800701aa3c5c34c81250292305ca2e8c67043a00ba02bcc5b025d01160058003009a14c416980710482002c001804d0a62146c0034035812a00d40a98fb91f7e0d4c7e340359fc63f741a98fe0800f001c00580350016018403385b70b8617f476c84c500ae3d6c02f82650c76185c7b7820104163d1478282ef0a0a0c440228f6d0f021abc3714057898a019c2db85c30c4e00e4105861f05de015c7b7406780160234033803900c21314217917b0376505a033c007001600d604e84c500c1001e00380351ea20d4c79b862701f6002c03385310a323dbc8bd923300ad019e0dd842e806b001c31380fb0c3e00fc7a88dcd1ede0d4c79b803500af1bcc7b640358b6e170c00584f927c61b4c298841502ca0cac2358514800f3b647a88f5b00ae185c30886150c26001c7828f6906263d147b7848b233214141888083040200d202bc08d1eb5001e7a885c30c2e184430a8613000e3c147b48f451ede0c44245850500690156000806080a7101c08e40518e6a0abc00780f48087002c0304035a4761e0c07e402f803a00bc11f8242805f07fc76e4007800e4aec06092bb0402020c005813d00a211cc15692cd006a00bc02183730cd2091201ac2010106014496682ad00160274239822f006a525c1f880af0a7900d60288473045e002c04e8201006e020c966800325764f940f6803480a34aec10080830016001c01b92cd00120774028802f00a6015c137805500ce1d94291803b00ea036406d8121014a2a9203ac1d100ea0d5409a806080eb25f44e9811b1349019e0838ee480ab080495d8009000e002c04192cd005e032c02b826f006e0d64a36814300aa06dc043815880af00dc041805706e603ec9f2872f0cd200ac164405785a20dc406f40538256362a024c41100c1001e02f90fb000e4d22018c2010815001e029807500be01240188085000e015c4f1843104dd015e87d823b1766015a024c053040201d402f804921f601dc033807b0476288c02bc9b9016a015c210837880f743ec181804f22964bac2db840103b202cc09c83d51035019e100807500ee075c2db85b90606017c10080530476019c8f48057031e3d5203bc00326ce4ac465b4053840201d400d805f009243ec02980030016047c01b81dd0a1e0dd49a4808906e24f9403d405380be014c87d934880a7080401b800b0402)) (q (ReplayFast.packedGroup 5 0x6ec01f83d505aa059c000800f027a008c0258011055a00147ad8ec32696007400380cc8023000c01083d504de144c01f800f0046012c08b806b037600040a88eb7004a3d1c31d919f004e49240038f0d106200a2007c003004209bc28d811700d606ec02c8f471ea2467c8cc8011008100360cf802107aa00240a8855f09ae0132004c02119620024006802106be020a004c00100420fc4156802500d6334c1a880091e0d0036010800305aa08ec0068017002a0fc4156805105320154009800f043e07a402e4015802e008400182d5001a4f941e8804f04de0d7c194832d002a19e40008151255207549d892ff0b6e00640ca8049005203349db848c803345940174017801a008400182d527ca0f44027826f026e08ec0b38151076e35141f48329063e005400d839d0fba017402f40158cf200840a8801f0031003e1ab800e802719e479180450025003e33c8001002d0036658802080030004001400787aa18ec956804a800300840008283055a0142000c02102a2000408882c5000e059c11d826f07aa00fc03481bb00c63944041804b21d6465418e400780020544006827f000d0036000815103760442000c00100420ed401b800b09f60d949ad800f04ca00b4006400f80420ed401b836526b6030407f800e8003000401083b5002a0bd4018935b006a01145414035802a0bd427f82f7037600d43678286806b523c04680390862001a00ac1bb00420ed40a8803d26b600d4132808d0c2e00546098006806b00d44b1403d80420d9431d8f5b0077045c18a804515550036006800103810086022803b15e50006010803d008e01840008af28007000c029402380460dd2036c00300460412004c2f9001101ae1aa800880d3008c0484067842a0022032c02308e1017e011860280bb000c9ff405b800601b202bc02313dd01560018e5680a351f4004404f80464b52026c0231301012e00180231c79011e0c58008808b065c004403d8322002201dc1a3001100860c28009800600241d280428013000c00489df00424f9401e4021800600844ff819307720fac01b4021800627f40008061022e266c2be82211962273a004c003001200044ea8061068e00f411d826f05aa0f5402589ff133600ec17e88e71c4a052c880828d01ce1af436189cf004200da01dc003007a0b544ff800100c227541a381bb007627da01ec0030002014c030403b800627f408b8899133500d628e8006805f0ab413c402d8002203a015c19f0a0100a600181f512e20aac20840238006008c02a819d00a5008e001813e80430ed42ad400b801614c2007c00b0292001a006c00d00aa000471a800313f2) (q (ReplayFast.packedGroup 3 0x1400588e711ca0004060806d00a200fc0b3806500b100060028009000201142a34001811a170c0028037004e09940038003007e002c006802104de00240a888e705aa059c00081571e4a0d9436a806700ae00aa003c00500120004022800704ca151c76040078042000c16a800500b6000411d88e51d6a0ccc0228eb9022e2c32002c021000609bc16a80010376146c00280071d860284156800f01d5001e0028021000609bc28d851d03760f54208800f01d2001c37b803b276a0d9415680de801f008400183d521ca18ea003c021000609bc28d803f1eb60ab40b8802f00a200cc0d54005822e0084001826f0a26) (ReplayFast.packedGroup 0 0x860084001826f0476059c0048151007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31777 : (runProg 6 (evenMask 217) (s31777,get4 s31777 0) p31777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h16 h60 h63 h64 h68 h78 h80 h88 h100 h103 h108 h120 h124 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31777 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,Z7518,(R u1 Z4 1)⟩,⟨Z989,(R Z4904 u78 78),Z989,Z989⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5410,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z6384,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z289,Z3976,Z7728,Z289⟩,⟨(R Z1195 u88 88),(R (R Z5056 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1972,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1972,Z1972⟩,⟨Z2810,(R Z6699 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z489,Z4314,Z489,Z489⟩,⟨Z1358,(R Z5158 u78 78),Z1358,Z1358⟩,⟨Z2187,Z5719,Z2187,Z2187⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z6814 u4 4) u68 68),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z776,Z4746,Z776,Z776⟩,⟨(R u93 Z1485 93),(R (R Z5288 u103 103) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R Z5864 u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3503,Z6987,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z7599,(R u65 Z34 65)⟩,⟨(R Z1037 u88 88),(R Z4929 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1770,(R (R Z5442 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2616 113),(R Z6470 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,(R Z4083 u100 100),(R Z7775 u64 64),Z329⟩,⟨Z1212,(R Z5075 u78 78),Z1212,Z1212⟩,⟨Z2032,Z5587,Z2032,Z2032⟩,⟨Z2859,(R (R Z6740 u4 4) u68 68),Z2859,Z2859⟩⟩,⟨⟨Z531,(R (R Z4468 u63 63) u127 127),Z531,Z531⟩,⟨Z1390,(R Z5185 u78 78),Z1390,Z1390⟩,⟨Z2235,Z5745,Z2235,Z2235⟩,⟨Z3204,(R (R Z6834 u4 4) u68 68),Z3204,Z3204⟩⟩,⟨⟨(R u16 Z793 16),Z4770,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1501 29),(R Z5319 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R (R (R Z5982 u4 4) u68 68) u88 88),Z2435,Z2435⟩,⟨Z3551,Z7124,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R Z7656 u88 88),(R u1 Z100 1)⟩,⟨Z1111,(R (R Z4978 u63 63) u127 127),Z1111,Z1111⟩,⟨(R Z1839 u44 44),(R Z5473 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2682 49),Z6538,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4140 u78 78),(R Z7814 u64 64),(R u16 Z361 16)⟩,⟨(R u29 Z1255 29),(R Z5109 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2048,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2048,Z2048⟩,⟨(R u60 Z2958 60),(R (R Z6762 u4 4) u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z557,Z4596,Z557,Z557⟩,⟨(R u60 Z1417 60),Z5217,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2305 45),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3333,(R (R Z6853 u4 4) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z906,Z4815,Z906,Z906⟩,⟨(R Z1552 u78 78),Z5347,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2511 113),(R (R Z6014 u4 4) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,Z7270,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3859,(R Z7682 u88 88),(R u65 Z232 65)⟩,⟨Z1146,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1146,Z1146⟩,⟨Z1948,Z5501,Z1948,Z1948⟩,⟨Z2755,Z6595,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4187 u63 63) u78 78) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1332,(R Z5136 u78 78),Z1332,Z1332⟩,⟨Z2133,(R (R Z5679 u63 63) u127 127),Z2133,Z2133⟩,⟨Z3015,(R (R Z6796 u4 4) u68 68),Z3015,Z3015⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4692 u63 63) u127 127),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1445,(R Z5254 u120 120),Z1445,Z1445⟩,⟨(R u109 Z2323 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,(R (R Z6876 u4 4) u68 68),Z3458,Z3458⟩⟩,⟨⟨Z954,(R Z4859 u100 100),Z954,Z954⟩,⟨(R u16 Z1623 16),(R (R Z5378 u100 100) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2530 49),Z6120,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3652,Z7374,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,Z7552,(R u65 Z20 65)⟩,⟨Z994,(R Z4910 u78 78),Z994,Z994⟩,⟨Z1725,(R (R Z5417 u63 63) u127 127),Z1725,Z1725⟩,⟨(R u49 Z2588 49),(R Z6402 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3988,Z7733,(R Z297 u78 78)⟩,⟨(R Z1199 u88 88),(R Z5060 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1976,(R (R Z5562 u103 103) u120 120),Z1976,Z1976⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6720 u4 4) u68 68),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z501,Z4336,Z501,Z501⟩,⟨Z1363,(R Z5163 u78 78),Z1363,Z1363⟩,⟨(R Z2211 u44 44),(R Z5725 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z6819 u4 4) u68 68) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4753 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1489 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R (R Z5954 u4 4) u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3528,Z7022,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,Z7619,(R u1 Z43 1)⟩,⟨Z1042,Z4939,Z1042,Z1042⟩,⟨Z1788,Z5452,Z1788,Z1788⟩,⟨(R u60 Z2645 60),(R Z6478 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z340,Z4096,(R Z7793 u64 64),Z340⟩,⟨Z1216,(R Z5083 u78 78),Z1216,Z1216⟩,⟨Z2036,Z5601,Z2036,Z2036⟩,⟨(R Z2865 u64 64),(R (R (R Z6747 u4 4) u64 64) u68 68),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z541,Z4528,Z541,Z541⟩,⟨Z1394,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1394,Z1394⟩,⟨(R u108 Z2275 108),(R (R Z5752 u63 63) u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3209,(R (R Z6839 u4 4) u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4783 u63 63) u127 127),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1505 29),Z5325,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,(R (R Z5990 u4 4) u68 68),Z2469,Z2469⟩,⟨Z3570,(R Z7169 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3824,(R Z7662 u88 88),(R u1 Z104 1)⟩,⟨Z1119,Z4986,Z1119,Z1119⟩,⟨(R u45 Z1873 45),(R Z5482 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z6547,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4152 u78 78) u100 100),(R Z7836 u64 64),(R u16 Z368 16)⟩,⟨(R u93 Z1292 93),(R (R Z5117 u78 78) u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2071,Z5638,Z2071,Z2071⟩,⟨Z2978,(R (R (R Z6767 u4 4) u68 68) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z561,(R (R Z4619 u63 63) u127 127),Z561,Z561⟩,⟨Z1424,Z5224,Z1424,Z1424⟩,⟨(R u45 Z2310 45),(R (R Z5792 u103 103) u120 120),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3341,(R (R Z6858 u4 4) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z921,(R Z4830 u103 103),Z921,Z921⟩,⟨(R u29 Z1556 29),(R Z5353 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R (R Z6022 u4 4) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,Z7281,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z261,Z3863,(R (R Z7687 u64 64) u88 88),Z261⟩,⟨Z1154,(R Z5030 u103 103),Z1154,Z1154⟩,⟨Z1954,(R (R Z5508 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2777,Z6616,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z447 65),Z4212,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,(R Z5141 u78 78),Z1337,Z1337⟩,⟨(R Z2158 u44 44),(R Z5689 u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6801 u4 4) u68 68),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4719 u63 63) u120 120) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1453,Z5262,Z1453,Z1453⟩,⟨(R u109 Z2328 109),(R Z5839 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,(R (R (R Z6880 u4 4) u64 64) u68 68),Z3464,Z3464⟩⟩,⟨⟨Z967,(R Z4872 u120 120),Z967,Z967⟩,⟨(R (R Z1653 u80 80) u88 88),Z5388,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z6148,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3671,Z7490,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z7570 u88 88),(R u65 Z24 65)⟩,⟨Z1002,(R Z4916 u78 78),Z1002,Z1002⟩,⟨Z1756,Z5424,Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z6432,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,(R (R Z4047 u63 63) u127 127),(R Z7747 u64 64),Z308⟩,⟨Z1204,(R Z5066 u78 78),Z1204,Z1204⟩,⟨Z1995,Z5572,Z1995,Z1995⟩,⟨Z2843,(R (R Z6726 u4 4) u68 68),Z2843,Z2843⟩⟩,⟨⟨(R Z508 u78 78),Z4352,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1380,(R Z5172 u78 78),Z1380,Z1380⟩,⟨(R u108 Z2218 108),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3179 u64 64),(R (R (R Z6825 u4 4) u68 68) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4758 u78 78) u100 100),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1493 93),Z5305,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),(R (R Z5962 u4 4) u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3536,Z7103,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R Z7637 u88 88),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4947,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5457,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2651,(R (R Z6492 u64 64) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R Z349 u103 103),Z4116,Z7805,(R Z349 u103 103)⟩,⟨Z1220,(R Z5089 u78 78),Z1220,Z1220⟩,⟨Z2040,(R (R Z5613 u100 100) u120 120),Z2040,Z2040⟩,⟨(R u113 Z2921 113),(R (R Z6753 u4 4) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z545,(R (R Z4552 u63 63) u127 127),Z545,Z545⟩,⟨Z1408,Z5197,Z1408,Z1408⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R (R Z5764 u100 100) u103 103) u120 120),(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6844 u4 4) u68 68),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4799,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),Z5333,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2485 u80 80),(R (R Z5995 u4 4) u68 68),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3578,(R Z7235 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R (R Z7666 u64 64) u88 88),(R u65 Z128 65)⟩,⟨Z1138,(R (R Z5001 u63 63) u127 127),Z1138,Z1138⟩,⟨Z1924,(R Z5490 u120 120),Z1924,Z1924⟩,⟨Z2737,Z6564,Z2737,Z2737⟩⟩,⟨⟨Z383,(R (R Z4160 u78 78) u103 103),(R Z7842 u64 64),Z383⟩,⟨Z1317,(R Z5122 u78 78),Z1317,Z1317⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5648 u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2991,(R (R Z6771 u4 4) u68 68),Z2991,Z2991⟩⟩,⟨⟨Z565,(R Z4644 u103 103),Z565,Z565⟩,⟨(R u60 Z1429 60),(R (R Z5234 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),(R Z5807 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3385,(R (R (R Z6862 u4 4) u64 64) u68 68),Z3385,Z3385⟩⟩,⟨⟨Z927,Z4840,Z927,Z927⟩,⟨(R u93 Z1580 93),Z5364,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z6030,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3635,Z7287,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z270,Z3873,Z7706,Z270⟩,⟨Z1169,(R Z5038 u120 120),Z1169,Z1169⟩,⟨Z1961,(R Z5522 u100 100),Z1961,Z1961⟩,⟨(R Z2782 u120 120),Z6656,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z465,Z4247,Z465,Z465⟩,⟨Z1347,(R Z5146 u78 78),Z1347,Z1347⟩,⟨(R u108 Z2165 108),Z5700,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z6805 u4 4) u64 64) u68 68),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z724,(R Z4733 u78 78),Z724,Z724⟩,⟨(R Z1464 u124 124),(R (R Z5269 u100 100) u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2333 45),(R Z5848 u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3489,(R Z6889 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z972,(R Z4881 u103 103),Z972,Z972⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5395 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),Z6350,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3677,(R Z7501 u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R (R Z7577 u64 64) u88 88),(R u65 Z28 65)⟩,⟨Z1019,Z4922,Z1019,Z1019⟩,⟨(R Z1761 u100 100),Z5436,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2612 113),(R Z6451 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,Z4064,Z7770,Z320⟩,⟨Z1208,(R Z5071 u78 78),Z1208,Z1208⟩,⟨Z2001,Z5579,Z2001,Z2001⟩,⟨Z2850,(R (R Z6734 u4 4) u68 68),Z2850,Z2850⟩⟩,⟨⟨Z512,(R (R Z4368 u63 63) u127 127),Z512,Z512⟩,⟨Z1384,(R Z5178 u78 78),Z1384,Z1384⟩,⟨(R u108 Z2223 108),(R (R Z5737 u63 63) u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3183,(R (R Z6829 u4 4) u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z789 16),(R Z4763 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1497 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),(R (R Z5974 u4 4) u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3543,(R Z7112 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R (R Z7642 u64 64) u88 88),(R u65 Z71 65)⟩,⟨Z1095,(R Z4962 u120 120),Z1095,Z1095⟩,⟨Z1819,(R (R Z5463 u63 63) u127 127),Z1819,Z1819⟩,⟨(R (R Z2678 u100 100) u124 124),Z6527,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z353,(R Z4128 u78 78),Z7809,Z353⟩,⟨Z1225,(R Z5097 u78 78),Z1225,Z1225⟩,⟨Z2044,(R Z5621 u120 120),Z2044,Z2044⟩,⟨(R u113 Z2939 113),(R (R Z6758 u4 4) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z551,(R (R (R Z4588 u63 63) u100 100) u127 127),Z551,Z551⟩,⟨Z1412,Z5208,Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3317,(R (R Z6848 u4 4) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4805 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),Z5340,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),(R (R Z6006 u4 4) u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3593,Z7254,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3832,(R Z7676 u88 88),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),(R Z5008 u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,(R Z5495 u120 120),Z1943,Z1943⟩,⟨Z2749,Z6579,Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R (R Z4175 u78 78) u120 120),(R Z7851 u64 64),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1327,(R (R Z5128 u78 78) u100 100),Z1327,Z1327⟩,⟨(R u109 Z2115 109),(R Z5655 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2996 u124 124),(R (R (R Z6778 u4 4) u64 64) u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4668,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1440,Z5242,Z1440,Z1440⟩,⟨(R u109 Z2319 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,(R (R Z6872 u4 4) u68 68),Z3434,Z3434⟩⟩,⟨⟨Z933,(R Z4851 u103 103),Z933,Z933⟩,⟨(R u93 Z1591 93),(R Z5369 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R Z6056 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3642,(R Z7292 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z277,Z3877,Z7719,Z277⟩,⟨Z1190,Z5049,Z1190,Z1190⟩,⟨Z1967,Z5537,Z1967,Z1967⟩,⟨(R Z2786 u120 120),Z6680,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z478,Z4260,Z478,Z478⟩,⟨Z1354,(R (R Z5150 u78 78) u100 100),Z1354,Z1354⟩,⟨(R u108 Z2176 108),(R (R Z5707 u63 63) u127 127),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z3067 60),(R (R Z6809 u4 4) u68 68),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4738,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5281 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R (R Z5856 u63 63) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3496,(R Z6971 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z984,(R (R Z4893 u63 63) u127 127),Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5402 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z6368,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3684,(R Z7510 u88 88),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3707,Z7519,(R u1 Z12 1)⟩,⟨Z990,(R Z4905 u78 78),Z990,Z990⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5411 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z6388,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,(R Z3979 u78 78),(R Z7729 u64 64),Z292⟩,⟨(R Z1196 u88 88),(R Z5057 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1973,(R Z5555 u120 120),Z1973,Z1973⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6706 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z495,Z4316,Z495,Z495⟩,⟨Z1359,(R Z5159 u78 78),Z1359,Z1359⟩,⟨Z2189,Z5720,Z2189,Z2189⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z6815 u4 4) u68 68),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4750 u63 63) u127 127),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1486 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3505,(R Z6991 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z7603,Z35⟩,⟨(R (R Z1038 u68 68) u88 88),Z4932,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1771,Z5443,Z1771,Z1771⟩,⟨(R u113 Z2617 113),(R Z6472 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z4088,Z7785,Z331⟩,⟨Z1213,(R Z5077 u78 78),Z1213,Z1213⟩,⟨Z2033,Z5593,Z2033,Z2033⟩,⟨(R Z2861 u64 64),(R (R Z6742 u4 4) u68 68),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z533,(R (R Z4511 u63 63) u127 127),Z533,Z533⟩,⟨Z1391,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1391,Z1391⟩,⟨Z2241,(R (R Z5746 u63 63) u127 127),Z2241,Z2241⟩,⟨Z3205,(R (R Z6836 u4 4) u68 68),Z3205,Z3205⟩⟩,⟨⟨(R u16 Z794 16),Z4773,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1502 29),Z5321,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z5984 u4 4) u68 68) u88 88),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3564,Z7137,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R Z7658 u88 88),(R u1 Z101 1)⟩,⟨Z1114,Z4979,Z1114,Z1114⟩,⟨(R (R Z1840 u4 4) u44 44),Z5475,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2708 113),Z6540,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4144 u78 78),Z7815,(R u16 Z362 16)⟩,⟨(R u93 Z1281 93),(R (R Z5111 u78 78) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2049,Z5633,Z2049,Z2049⟩,⟨(R u60 Z2959 60),(R (R (R Z6763 u4 4) u64 64) u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z558,Z4604,Z558,Z558⟩,⟨(R u60 Z1420 60),(R Z5218 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,(R (R Z6854 u4 4) u68 68),Z3335,Z3335⟩⟩,⟨⟨Z907,Z4819,Z907,Z907⟩,⟨Z1553,Z5350,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R Z6016 u4 4) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,(R Z7271 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R Z7683 u88 88),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),(R Z5021 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1950,(R (R Z5502 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2756,Z6606,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1333,Z1333⟩,⟨Z2136,(R Z5682 u103 103),Z2136,Z2136⟩,⟨(R Z3025 u63 63),(R (R Z6797 u4 4) u68 68),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4704,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1447,(R (R Z5257 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u109 Z2324 109),(R (R Z5833 u103 103) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,(R (R (R Z6877 u4 4) u64 64) u68 68),Z3460,Z3460⟩⟩,⟨⟨Z959,(R (R Z4860 u100 100) u103 103),Z959,Z959⟩,⟨(R Z1628 u64 64),(R Z5380 u100 100),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2531 49),(R Z6122 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3653,Z7385,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R Z7556 u64 64),(R u65 Z21 65)⟩,⟨Z996,(R (R Z4911 u78 78) u100 100),Z996,Z996⟩,⟨Z1735,Z5418,Z1735,Z1735⟩,⟨(R u49 Z2589 49),(R Z6403 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3990,Z7735,(R Z298 u78 78)⟩,⟨Z1200,(R Z5062 u78 78),Z1200,Z1200⟩,⟨Z1983,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1983,Z1983⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6722 u4 4) u68 68),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z505,(R Z4338 u103 103),Z505,Z505⟩,⟨Z1368,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1368,Z1368⟩,⟨(R Z2212 u44 44),(R Z5726 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6820 u4 4) u68 68) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4754 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1490 93),Z5298,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,(R (R Z5956 u4 4) u68 68),Z2382,Z2382⟩,⟨Z3531,(R Z7030 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z7628,(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z4940,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R (R Z5453 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u60 Z2646 60),(R Z6479 u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z343,Z4104,Z7794,Z343⟩,⟨Z1217,(R (R Z5084 u78 78) u120 120),Z1217,Z1217⟩,⟨Z2037,Z5606,Z2037,Z2037⟩,⟨(R Z2866 u64 64),(R (R Z6748 u4 4) u68 68),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z542,Z4536,Z542,Z542⟩,⟨Z1395,Z5193,Z1395,Z1395⟩,⟨(R u108 Z2281 108),(R (R Z5753 u100 100) u103 103),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3306,(R (R Z6840 u4 4) u68 68),Z3306,Z3306⟩⟩,⟨⟨(R u16 Z798 16),Z4788,(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u29 Z1506 29),(R (R Z5326 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2472 108),(R (R Z5992 u4 4) u68 68),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3572,Z7204,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R Z7663 u88 88),(R u65 Z125 65)⟩,⟨Z1120,(R Z4987 u120 120),Z1120,Z1120⟩,⟨(R u109 Z1905 109),(R (R Z5484 u103 103) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2726 113),Z6552,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z369,(R Z4155 u78 78),(R Z7839 u64 64),Z369⟩,⟨(R u93 Z1293 93),(R Z5118 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z5642 u63 63) u127 127),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z2979,(R (R Z6768 u4 4) u68 68),Z2979,Z2979⟩⟩,⟨⟨Z562,(R (R Z4620 u63 63) u127 127),Z562,Z562⟩,⟨(R u60 Z1426 60),Z5229,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2312 45),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3373,(R (R Z6859 u4 4) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z922,Z4831,Z922,Z922⟩,⟨(R u29 Z1564 29),(R Z5355 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R (R Z6024 u4 4) u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,(R Z7282 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z262,Z3864,(R Z7696 u64 64),Z262⟩,⟨Z1155,(R (R Z5032 u103 103) u120 120),Z1155,Z1155⟩,⟨Z1956,Z5514,Z1956,Z1956⟩,⟨Z2778,Z6620,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z452 65),Z4228,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1342,(R Z5142 u78 78),Z1342,Z1342⟩,⟨(R Z2159 u44 44),(R (R Z5692 u63 63) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6802 u4 4) u68 68),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4720 u63 63) u120 120) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1456,Z5263,Z1456,Z1456⟩,⟨(R u45 Z2330 45),(R (R Z5842 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3469,(R (R Z6881 u4 4) u68 68),Z3469,Z3469⟩⟩,⟨⟨Z968,Z4874,Z968,Z968⟩,⟨(R Z1654 u88 88),(R (R Z5389 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2551 113),Z6154,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3672,Z7495,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R Z7572 u88 88),(R u65 Z25 65)⟩,⟨Z1004,(R (R Z4917 u78 78) u120 120),Z1004,Z1004⟩,⟨Z1757,(R Z5427 u120 120),Z1757,Z1757⟩,⟨(R u113 Z2603 113),Z6434,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,(R (R Z4048 u63 63) u127 127),Z7757,Z309⟩,⟨Z1205,(R Z5067 u78 78),Z1205,Z1205⟩,⟨Z1996,(R Z5573 u120 120),Z1996,Z1996⟩,⟨Z2844,(R (R Z6729 u4 4) u68 68),Z2844,Z2844⟩⟩,⟨⟨Z509,(R Z4354 u120 120),Z509,Z509⟩,⟨Z1381,(R (R Z5174 u78 78) u120 120),Z1381,Z1381⟩,⟨(R u108 Z2219 108),Z5732,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3180 u64 64),(R (R (R Z6826 u4 4) u68 68) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4759 u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1494 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2393 45),(R (R Z5964 u4 4) u68 68),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3538,(R Z7106 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R Z7638 u88 88),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R Z4948 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5458,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6496,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4119 u63 63) u127 127),Z7806,(R Z350 u103 103)⟩,⟨Z1221,(R Z5093 u78 78),Z1221,Z1221⟩,⟨Z2041,(R Z5615 u100 100),Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R (R Z6754 u4 4) u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z546,(R Z4555 u100 100),Z546,Z546⟩,⟨Z1409,Z5203,Z1409,Z1409⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u124 124),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R (R u108 (R Z2293 u100 100) 108) u124 124),(R (R u108 (R Z2293 u100 100) 108) u124 124)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z6845 u4 4) u68 68),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4801,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1510 29),Z5335,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2491 49),(R (R Z5996 u4 4) u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3579,Z7239,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R Z7673 u88 88),(R u65 Z129 65)⟩,⟨Z1139,(R Z5004 u103 103),Z1139,Z1139⟩,⟨Z1936,Z5492,Z1936,Z1936⟩,⟨Z2742,Z6570,Z2742,Z2742⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z4163 u78 78),(R Z7845 u64 64),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1321,(R (R Z5123 u78 78) u120 120),Z1321,Z1321⟩,⟨Z2083,(R (R (R Z5649 u63 63) u120 120) u127 127),Z2083,Z2083⟩,⟨(R Z2993 u124 124),(R (R Z6773 u4 4) u68 68),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1431 60),Z5236,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2316 109),Z5809,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3395,(R (R Z6869 u4 4) u68 68),Z3395,Z3395⟩⟩,⟨⟨Z930,(R Z4841 u103 103),Z930,Z930⟩,⟨(R u93 Z1581 93),(R Z5365 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6046,Z2522,Z2522⟩,⟨Z3637,Z7288,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z271,Z3874,Z7708,Z271⟩,⟨Z1170,(R (R Z5041 u63 63) u127 127),Z1170,Z1170⟩,⟨Z1962,Z5526,Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z6662,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z471,(R (R Z4251 u63 63) u127 127),Z471,Z471⟩,⟨Z1348,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1348,Z1348⟩,⟨(R u108 Z2166 108),(R (R Z5701 u63 63) u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u60 Z3054 60),(R (R (R Z6806 u4 4) u68 68) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z729 16),Z4734,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1465 u124 124),(R (R Z5273 u100 100) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2334 45),(R (R (R Z5849 u63 63) u120 120) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3491,Z6893,Z3491,Z3491⟩⟩,⟨⟨Z979,(R (R (R Z4882 u63 63) u103 103) u127 127),Z979,Z979⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5396 u63 63) u103 103) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z6352,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3679,(R Z7506 u88 88),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,Z7586,(R u65 Z29 65)⟩,⟨Z1024,Z4923,Z1024,Z1024⟩,⟨(R Z1762 u100 100),Z5438,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2613 113),(R Z6454 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z321,Z4072,Z7772,Z321⟩,⟨Z1209,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1209,Z1209⟩,⟨Z2003,(R (R Z5580 u63 63) u127 127),Z2003,Z2003⟩,⟨Z2852,(R (R Z6735 u4 4) u68 68),Z2852,Z2852⟩⟩,⟨⟨Z518,(R Z4408 u120 120),Z518,Z518⟩,⟨Z1385,(R (R Z5179 u78 78) u120 120),Z1385,Z1385⟩,⟨(R u108 Z2224 108),(R Z5739 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3195,(R (R Z6830 u4 4) u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z790 16),(R (R (R Z4767 u63 63) u78 78) u127 127),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1498 93),Z5313,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),(R (R Z5976 u4 4) u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3545,(R Z7114 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3794,(R Z7646 u88 88),(R Z87 u68 68)⟩,⟨Z1098,Z4964,Z1098,Z1098⟩,⟨Z1821,(R Z5464 u100 100),Z1821,Z1821⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z6532 u64 64),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4131 u78 78),(R Z7811 u64 64),(R u16 Z355 16)⟩,⟨Z1226,(R (R Z5098 u78 78) u120 120),Z1226,Z1226⟩,⟨Z2045,Z5623,Z2045,Z2045⟩,⟨Z2942,(R (R Z6759 u4 4) u68 68),Z2942,Z2942⟩⟩,⟨⟨Z554,(R Z4591 u103 103),Z554,Z554⟩,⟨Z1413,Z5209,Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R (R Z5779 u100 100) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R (R Z6850 u4 4) u68 68),Z3318,Z3318⟩⟩,⟨⟨Z883,Z4808,Z883,Z883⟩,⟨(R u93 Z1531 93),Z5341,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R (R Z6008 u4 4) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3594,(R Z7256 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,(R (R Z7677 u64 64) u88 88),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),(R (R Z5011 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1945,Z5497,Z1945,Z1945⟩,⟨Z2750,Z6584,Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R (R Z4176 u78 78) u120 120),(R Z7852 u64 64),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1328,(R (R Z5130 u78 78) u103 103),Z1328,Z1328⟩,⟨(R u109 Z2116 109),(R (R Z5662 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2998 u124 124),(R (R Z6793 u4 4) u68 68),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4671 u63 63) u127 127),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1441,Z5245,Z1441,Z1441⟩,⟨(R u109 Z2320 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3452,(R (R (R Z6873 u4 4) u64 64) u68 68),Z3452,Z3452⟩⟩,⟨⟨Z934,Z4854,Z934,Z934⟩,⟨(R u93 Z1593 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z6082,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3645,(R Z7333 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z283,Z3878,Z7720,Z283⟩,⟨Z1191,(R (R Z5050 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1968,(R Z5538 u120 120),Z1968,Z1968⟩,⟨Z2787,Z6692,Z2787,Z2787⟩⟩,⟨⟨Z483,(R Z4300 u120 120),Z483,Z483⟩,⟨Z1355,(R (R (R Z5153 u78 78) u100 100) u120 120),Z1355,Z1355⟩,⟨(R u108 Z2177 108),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z6810 u4 4) u68 68),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4740,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1479 29),Z5283,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2338 45),(R Z5858 u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3498,(R Z6974 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z985,(R (R Z4897 u63 63) u127 127),Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5404 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,Z6378,Z2574,Z2574⟩,⟨Z3686,(R (R Z7511 u64 64) u88 88),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z7525,(R u1 Z18 1)⟩,⟨Z991,(R Z4906 u78 78),Z991,Z991⟩,⟨Z1712,(R Z5413 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2586 49),Z6395,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z3980 u78 78),(R Z7731 u64 64),(R Z294 u78 78)⟩,⟨(R Z1197 u88 88),(R Z5058 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1974,(R (R Z5558 u63 63) u127 127),Z1974,Z1974⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6717 u4 4) u68 68),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z499,Z4328,Z499,Z499⟩,⟨Z1360,(R Z5160 u78 78),Z1360,Z1360⟩,⟨Z2209,(R Z5721 u120 120),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z6817 u4 4) u64 64) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4751 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1487 93),(R Z5294 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),(R (R Z5868 u63 63) u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3506,(R Z7000 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,Z7606,(R u1 Z41 1)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z4933 u120 120),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1772,Z5449,Z1772,Z1772⟩,⟨Z2626,(R Z6474 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z332,(R Z4092 u103 103),(R Z7790 u64 64),Z332⟩,⟨Z1214,(R (R Z5078 u78 78) u100 100),Z1214,Z1214⟩,⟨Z2034,(R (R Z5597 u63 63) u127 127),Z2034,Z2034⟩,⟨(R Z2862 u64 64),(R (R Z6743 u4 4) u68 68),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z534,(R (R Z4512 u63 63) u127 127),Z534,Z534⟩,⟨Z1392,(R (R Z5188 u78 78) u120 120),Z1392,Z1392⟩,⟨(R u108 Z2269 108),(R Z5748 u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3207,(R (R Z6837 u4 4) u68 68),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z795 16),(R Z4776 u103 103),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1503 29),Z5322,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 Z2466 108),(R (R Z5986 u4 4) u68 68),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3566,Z7150,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3818,(R (R Z7659 u64 64) u88 88),(R u1 Z102 1)⟩,⟨Z1116,Z4980,Z1116,Z1116⟩,⟨(R (R Z1843 u4 4) u44 44),Z5476,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u113 Z2713 113),Z6545,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z363,(R Z4148 u78 78),Z7833,Z363⟩,⟨(R u93 Z1286 93),(R (R (R Z5114 u63 63) u78 78) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2050,Z5636,Z2050,Z2050⟩,⟨(R u60 Z2962 60),(R (R Z6765 u4 4) u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z559,(R Z4608 u120 120),Z559,Z559⟩,⟨(R u60 Z1422 60),Z5220,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2307 45),(R Z5790 u103 103),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3337,(R (R (R Z6855 u4 4) u64 64) u68 68),Z3337,Z3337⟩⟩,⟨⟨Z908,(R Z4822 u120 120),Z908,Z908⟩,⟨(R u29 Z1554 29),(R (R Z5351 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R (R Z6018 u4 4) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,Z7279,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z244,Z3861,(R (R Z7684 u64 64) u88 88),Z244⟩,⟨Z1148,(R Z5025 u120 120),Z1148,Z1148⟩,⟨Z1951,(R Z5504 u120 120),Z1951,Z1951⟩,⟨Z2757,Z6608,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z441 65),Z4192,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,(R Z5139 u78 78),Z1335,Z1335⟩,⟨Z2156,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2156,Z2156⟩,⟨Z3041,(R (R Z6798 u4 4) u68 68),Z3041,Z3041⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4707 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1450,Z5259,Z1450,Z1450⟩,⟨(R u109 Z2325 109),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3462,(R (R Z6878 u4 4) u68 68),Z3462,Z3462⟩⟩,⟨⟨Z960,(R (R Z4864 u100 100) u120 120),Z960,Z960⟩,⟨Z1639,(R (R (R Z5381 u63 63) u100 100) u127 127),Z1639,Z1639⟩,⟨(R u49 Z2532 49),(R Z6124 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3654,(R Z7387 u64 64),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z7566 u64 64),(R u65 Z22 65)⟩,⟨Z998,(R Z4912 u78 78),Z998,Z998⟩,⟨Z1736,Z5419,Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z6420,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4012 u100 100),Z7739,(R Z299 u78 78)⟩,⟨Z1202,(R Z5064 u78 78),Z1202,Z1202⟩,⟨Z1984,(R Z5568 u120 120),Z1984,Z1984⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6723 u4 4) u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4340 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1369,(R (R (R Z5168 u78 78) u103 103) u120 120),Z1369,Z1369⟩,⟨(R Z2213 u44 44),(R Z5727 u103 103),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6821 u4 4) u68 68) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4755 u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1491 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),(R (R Z5958 u4 4) u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3533,(R Z7033 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z7629 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),Z4941,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1791,Z5455,Z1791,Z1791⟩,⟨Z2647,(R Z6480 u88 88),Z2647,Z2647⟩⟩,⟨⟨Z347,(R Z4107 u120 120),Z7803,Z347⟩,⟨Z1218,(R (R (R Z5087 u63 63) u78 78) u127 127),Z1218,Z1218⟩,⟨Z2038,(R (R Z5607 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2893,(R (R Z6750 u4 4) u68 68),Z2893,Z2893⟩⟩,⟨⟨Z543,(R (R Z4549 u63 63) u127 127),Z543,Z543⟩,⟨Z1396,Z5194,Z1396,Z1396⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R Z5757 u100 100) u120 120),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z6842 u4 4) u68 68),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z802 16),Z4797,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u29 Z1507 29),Z5328,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 Z2473 108),(R (R Z5993 u4 4) u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3574,(R Z7214 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R Z7664 u88 88),(R u65 Z126 65)⟩,⟨Z1128,(R (R Z4990 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u109 Z1906 109),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6554,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z373 16),(R Z4156 u78 78),Z7840,(R u16 Z373 16)⟩,⟨Z1304,(R (R Z5119 u78 78) u103 103),Z1304,Z1304⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z5645,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z2989,(R (R Z6769 u4 4) u68 68),Z2989,Z2989⟩⟩,⟨⟨Z563,(R Z4627 u103 103),Z563,Z563⟩,⟨Z1427,Z5230,Z1427,Z1427⟩,⟨(R u109 Z2313 109),(R (R Z5801 u63 63) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R (R Z6860 u4 4) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z923,Z4836,Z923,Z923⟩,⟨(R u29 Z1565 29),Z5358,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z6026 u4 4) u64 64) u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,Z7284,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z263,Z3866,Z7703,Z263⟩,⟨Z1158,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1158,Z1158⟩,⟨Z1957,(R Z5517 u120 120),Z1957,Z1957⟩,⟨Z2780,Z6624,Z2780,Z2780⟩⟩,⟨⟨Z455,Z4236,Z455,Z455⟩,⟨Z1344,(R Z5143 u78 78),Z1344,Z1344⟩,⟨(R Z2162 u44 44),Z5693,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6803 u4 4) u68 68),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4731 u63 63) u127 127),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1462 u124 124),(R Z5264 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2331 45),Z5845,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3470,(R (R (R Z6882 u4 4) u64 64) u68 68),Z3470,Z3470⟩⟩,⟨⟨Z969,(R (R Z4875 u63 63) u127 127),Z969,Z969⟩,⟨(R Z1655 u80 80),(R Z5390 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2552 113),Z6156,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3674,Z7497,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R Z7574 u88 88),(R u65 Z26 65)⟩,⟨Z1007,(R (R (R Z4920 u63 63) u78 78) u127 127),Z1007,Z1007⟩,⟨(R Z1759 u100 100),(R (R Z5430 u63 63) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2604 113),Z6436,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z310,(R Z4052 u78 78),(R Z7762 u64 64),Z310⟩,⟨Z1206,(R Z5068 u78 78),Z1206,Z1206⟩,⟨Z1998,(R (R Z5576 u63 63) u127 127),Z1998,Z1998⟩,⟨Z2846,(R (R (R Z6730 u4 4) u64 64) u68 68),Z2846,Z2846⟩⟩,⟨⟨(R Z510 u78 78),(R Z4356 u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1382,(R Z5176 u78 78),Z1382,Z1382⟩,⟨(R u108 Z2220 108),(R Z5734 u120 120),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3181 u64 64),(R (R (R Z6827 u4 4) u68 68) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4760 u78 78) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1495 93),(R Z5308 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),(R (R Z5966 u4 4) u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3540,(R Z7107 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R Z7639 u88 88),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R (R Z4951 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1815 u100 100),Z5459,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6504,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4120 u63 63) u127 127),(R Z7807 u64 64),(R Z351 u103 103)⟩,⟨Z1222,(R (R Z5094 u78 78) u103 103),Z1222,Z1222⟩,⟨Z2042,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2042,Z2042⟩,⟨(R u113 Z2928 113),(R (R Z6755 u4 4) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z548,(R (R Z4559 u100 100) u103 103),Z548,Z548⟩,⟨Z1410,(R Z5204 u120 120),Z1410,Z1410⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u124 124),(R Z5772 u100 100),(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R u108 (R Z2294 u100 100) 108) u124 124)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z6846 u4 4) u68 68),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4802,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5336 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R (R Z5998 u4 4) u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,Z7240,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R Z7674 u88 88),(R u65 Z130 65)⟩,⟨Z1140,Z5005,Z1140,Z1140⟩,⟨Z1937,(R (R Z5493 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2744,Z6572,Z2744,Z2744⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4164 u78 78),(R Z7847 u64 64),(R (R Z402 u68 68) u88 88)⟩,⟨Z1322,(R Z5125 u78 78),Z1322,Z1322⟩,⟨(R u45 Z2084 45),(R (R Z5652 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2994 u124 124),(R (R Z6774 u4 4) u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1432 60),(R Z5239 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2317 109),(R (R Z5810 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R (R Z6870 u4 4) u68 68),Z3417,Z3417⟩⟩,⟨⟨Z931,(R (R Z4848 u63 63) u127 127),Z931,Z931⟩,⟨(R u93 Z1582 93),Z5366,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z6050,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3639,(R Z7289 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z273,Z3875,(R Z7711 u64 64),Z273⟩,⟨Z1172,(R (R Z5046 u63 63) u127 127),Z1172,Z1172⟩,⟨Z1963,(R (R Z5531 u63 63) u127 127),Z1963,Z1963⟩,⟨(R Z2784 u120 120),(R Z6670 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z472,(R (R Z4252 u63 63) u127 127),Z472,Z472⟩,⟨Z1349,(R (R Z5148 u78 78) u100 100),Z1349,Z1349⟩,⟨(R u108 Z2174 108),(R Z5703 u120 120),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u60 Z3056 60),(R (R Z6807 u4 4) u68 68),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z750,Z4735,Z750,Z750⟩,⟨(R u29 Z1473 29),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),(R (R Z5852 u63 63) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3493,(R Z6916 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z980,Z4887,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5399 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6354 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3680,(R Z7507 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3737,Z7591,(R u65 Z30 65)⟩,⟨Z1030,Z4924,Z1030,Z1030⟩,⟨Z1763,(R Z5439 u120 120),Z1763,Z1763⟩,⟨(R u113 Z2614 113),(R Z6460 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z323,Z4076,Z7773,Z323⟩,⟨Z1210,(R Z5073 u78 78),Z1210,Z1210⟩,⟨Z2030,(R (R (R Z5583 u63 63) u120 120) u127 127),Z2030,Z2030⟩,⟨Z2853,(R (R (R Z6736 u4 4) u68 68) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z519,(R (R Z4419 u63 63) u127 127),Z519,Z519⟩,⟨Z1388,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1388,Z1388⟩,⟨(R u108 Z2225 108),(R (R Z5742 u63 63) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3198,(R (R Z6831 u4 4) u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z791 16),Z4768,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1499 93),Z5316,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),(R (R Z5978 u4 4) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3546,(R Z7115 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3811,(R Z7648 u88 88),Z88⟩,⟨Z1107,(R (R Z4965 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1824,(R (R Z5469 u100 100) u120 120),Z1824,Z1824⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6534,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z356,(R Z4132 u78 78),Z7812,Z356⟩,⟨Z1227,(R (R (R Z5101 u63 63) u78 78) u127 127),Z1227,Z1227⟩,⟨Z2046,(R (R Z5624 u63 63) u127 127),Z2046,Z2046⟩,⟨Z2946,(R (R Z6760 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨Z555,(R Z4592 u103 103),Z555,Z555⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨(R u45 Z2302 45),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,(R (R Z6851 u4 4) u68 68),Z3328,Z3328⟩⟩,⟨⟨Z894,(R Z4809 u120 120),Z894,Z894⟩,⟨(R u93 Z1533 93),(R Z5342 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R (R Z6010 u4 4) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,(R Z7264 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3855,(R Z7678 u88 88),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),(R Z5014 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1946,(R (R Z5498 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2753,Z6590,Z2753,Z2753⟩⟩,⟨⟨Z406,(R Z4183 u78 78),Z406,Z406⟩,⟨Z1329,(R Z5132 u78 78),Z1329,Z1329⟩,⟨(R u109 Z2121 109),(R Z5667 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R (R (R Z6794 u4 4) u68 68) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4672 u63 63) u127 127),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1442,(R (R Z5246 u63 63) u127 127),Z1442,Z1442⟩,⟨(R u109 Z2321 109),(R (R Z5824 u103 103) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3454,(R (R Z6874 u4 4) u68 68),Z3454,Z3454⟩⟩,⟨⟨Z936,(R Z4855 u120 120),Z936,Z936⟩,⟨(R Z1604 u127 127),(R Z5375 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2528 49),Z6086,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3649,Z7359,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z285,Z3879,Z7721,Z285⟩,⟨Z1193,(R Z5052 u120 120),Z1193,Z1193⟩,⟨Z1969,(R (R Z5541 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2791,Z6695,Z2791,Z2791⟩⟩,⟨⟨Z484,(R (R Z4310 u63 63) u127 127),Z484,Z484⟩,⟨Z1356,(R (R (R (R Z5156 u63 63) u78 78) u100 100) u127 127),Z1356,Z1356⟩,⟨(R u108 Z2178 108),(R Z5717 u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6812 u4 4) u68 68),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4743 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5284 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3500,(R Z6976 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z986,(R (R (R Z4900 u63 63) u120 120) u127 127),Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5407 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z6380,Z2575,Z2575⟩,⟨Z3688,Z7516,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R Z7530 u64 64),(R u65 Z19 65)⟩,⟨Z993,(R Z4908 u78 78),Z993,Z993⟩,⟨Z1723,(R (R (R Z5414 u63 63) u120 120) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2587 49),Z6396,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3984,(R Z7732 u64 64),(R Z295 u78 78)⟩,⟨(R Z1198 u88 88),(R Z5059 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,(R Z5560 u103 103),Z1975,Z1975⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z6719 u4 4) u68 68) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z500,Z4334,Z500,Z500⟩,⟨Z1362,(R (R Z5161 u78 78) u120 120),Z1362,Z1362⟩,⟨(R Z2210 u44 44),(R (R Z5724 u63 63) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z6818 u4 4) u68 68) u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4752 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1488 93),Z5296,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3527,(R Z7015 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7608,(R u1 Z42 1)⟩,⟨(R (R Z1041 u68 68) u88 88),(R (R Z4936 u63 63) u127 127),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1782,(R Z5450 u120 120),Z1782,Z1782⟩,⟨Z2628,(R Z6476 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z334,Z4095,Z7792,Z334⟩,⟨Z1215,(R Z5081 u78 78),Z1215,Z1215⟩,⟨Z2035,(R Z5600 u103 103),Z2035,Z2035⟩,⟨(R Z2864 u64 64),(R (R Z6745 u4 4) u68 68),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z539,(R Z4524 u103 103),Z539,Z539⟩,⟨Z1393,(R (R (R (R Z5189 u63 63) u78 78) u120 120) u127 127),Z1393,Z1393⟩,⟨(R u108 Z2272 108),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3208,(R (R (R Z6838 u4 4) u64 64) u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z796 16),Z4779,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1504 29),(R Z5323 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u108 Z2467 108),(R (R Z5988 u4 4) u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3569,Z7168,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R Z7661 u88 88),(R u1 Z103 1)⟩,⟨Z1117,(R Z4981 u100 100),Z1117,Z1117⟩,⟨Z1871,(R (R Z5480 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6546,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4151 u78 78) u100 100),Z7834,(R u16 Z367 16)⟩,⟨(R u93 Z1287 93),(R Z5116 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2053,(R (R Z5637 u63 63) u127 127),Z2053,Z2053⟩,⟨Z2965,(R (R Z6766 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨Z560,Z4616,Z560,Z560⟩,⟨(R u60 Z1423 60),(R (R Z5221 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2309 45),(R Z5791 u103 103),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3339,(R (R Z6857 u4 4) u68 68),Z3339,Z3339⟩⟩,⟨⟨Z920,(R (R Z4825 u63 63) u127 127),Z920,Z920⟩,⟨(R u29 Z1555 29),Z5352,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R (R Z6020 u4 4) u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3618,Z7280,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z247,Z3862,(R (R Z7686 u64 64) u88 88),Z247⟩,⟨Z1149,(R (R Z5028 u63 63) u127 127),Z1149,Z1149⟩,⟨Z1953,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1953,Z1953⟩,⟨Z2769,Z6612,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,(R (R Z5140 u78 78) u103 103),Z1336,Z1336⟩,⟨(R Z2157 u44 44),Z5688,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3045,(R (R Z6800 u4 4) u68 68),Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4708 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,(R Z5260 u103 103),Z1451,Z1451⟩,⟨(R u109 Z2326 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3463,(R (R Z6879 u4 4) u68 68),Z3463,Z3463⟩⟩,⟨⟨Z962,(R (R (R Z4867 u63 63) u100 100) u127 127),Z962,Z962⟩,⟨Z1645,(R Z5386 u120 120),Z1645,Z1645⟩,⟨(R u113 Z2549 113),Z6130,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3656,Z7393,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R Z7567 u88 88),(R u65 Z23 65)⟩,⟨Z1000,(R Z4915 u78 78),Z1000,Z1000⟩,⟨Z1737,Z5420,Z1737,Z1737⟩,⟨(R u49 Z2591 49),Z6426,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z4016,Z7746,Z300⟩,⟨Z1203,(R (R Z5065 u78 78) u103 103),Z1203,Z1203⟩,⟨Z1987,(R (R Z5571 u63 63) u127 127),Z1987,Z1987⟩,⟨Z2841,(R (R Z6725 u4 4) u68 68),Z2841,Z2841⟩⟩,⟨⟨(R Z507 u78 78),Z4344,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1376,(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),Z1376,Z1376⟩,⟨(R u108 Z2217 108),(R (R Z5728 u103 103) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3158,(R (R (R Z6823 u4 4) u68 68) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z784 16),(R Z4757 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1492 93),(R Z5303 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2384 45),(R (R Z5960 u4 4) u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3534,Z7060,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R Z7632 u64 64),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4945,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5456 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u60 Z2648 60),(R Z6481 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z348 u103 103),Z4115,Z7804,(R Z348 u103 103)⟩,⟨Z1219,(R Z5088 u78 78),Z1219,Z1219⟩,⟨Z2039,(R Z5610 u100 100),Z2039,Z2039⟩,⟨(R u49 Z2895 49),(R (R Z6751 u4 4) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z544,(R (R Z4551 u63 63) u127 127),Z544,Z544⟩,⟨Z1407,Z5195,Z1407,Z1407⟩,⟨(R (R u108 Z2291 108) u124 124),(R (R (R Z5760 u63 63) u100 100) u127 127),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z6843 u4 4) u68 68),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4798 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),Z5329,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2478 108),(R (R Z5994 u4 4) u68 68),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3575,(R Z7232 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R Z7665 u88 88),(R u65 Z127 65)⟩,⟨Z1131,Z4991,Z1131,Z1131⟩,⟨(R Z1920 u103 103),Z5489,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,Z6560,Z2734,Z2734⟩⟩,⟨⟨(R Z376 u4 4),(R (R Z4159 u78 78) u103 103),(R Z7841 u64 64),(R Z376 u4 4)⟩,⟨Z1307,(R Z5120 u78 78),Z1307,Z1307⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5646 u63 63) u127 127),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2990,(R (R Z6770 u4 4) u68 68),Z2990,Z2990⟩⟩,⟨⟨Z564,(R (R Z4636 u103 103) u120 120),Z564,Z564⟩,⟨(R u60 Z1428 60),(R Z5231 u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2314 109),(R (R Z5806 u63 63) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3382,(R (R Z6861 u4 4) u68 68),Z3382,Z3382⟩⟩,⟨⟨Z926,(R (R Z4837 u63 63) u127 127),Z926,Z926⟩,⟨(R u29 Z1567 29),(R (R Z5362 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z6028 u4 4) u64 64) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,(R Z7286 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z267,Z3868,(R Z7704 u64 64),Z267⟩,⟨Z1167,Z5037,Z1167,Z1167⟩,⟨Z1960,(R (R Z5520 u63 63) u127 127),Z1960,Z1960⟩,⟨(R Z2781 u120 120),(R Z6626 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z459,(R Z4240 u120 120),Z459,Z459⟩,⟨Z1345,(R (R Z5144 u78 78) u120 120),Z1345,Z1345⟩,⟨(R u108 Z2164 108),(R (R Z5697 u63 63) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3049 u124 124),(R (R Z6804 u4 4) u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z696,(R (R Z4732 u63 63) u127 127),Z696,Z696⟩,⟨(R Z1463 u124 124),(R (R Z5267 u63 63) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z5846 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3488,(R (R (R Z6883 u4 4) u64 64) u68 68),Z3488,Z3488⟩⟩,⟨⟨Z971,(R (R Z4879 u103 103) u120 120),Z971,Z971⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5393 u103 103) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6280,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3675,Z7499,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R Z7576 u88 88),(R u65 Z27 65)⟩,⟨Z1017,Z4921,Z1017,Z1017⟩,⟨(R Z1760 u100 100),Z5434,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2605 113),Z6440,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z316,Z4056,(R Z7765 u64 64),Z316⟩,⟨Z1207,(R (R Z5069 u78 78) u120 120),Z1207,Z1207⟩,⟨Z1999,(R Z5577 u120 120),Z1999,Z1999⟩,⟨Z2847,(R (R Z6731 u4 4) u68 68),Z2847,Z2847⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4367 u63 63) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1383,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1383,Z1383⟩,⟨(R u108 Z2222 108),Z5736,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3182 u64 64),(R (R (R (R Z6828 u4 4) u64 64) u68 68) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z788 16),(R Z4761 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1496 93),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2397 45),(R (R Z5968 u4 4) u68 68),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3542,(R Z7110 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R Z7640 u88 88),(R u65 Z70 65)⟩,⟨Z1091,Z4961,Z1091,Z1091⟩,⟨(R Z1817 u103 103),(R Z5460 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2677 u100 100) u120 120),Z6520,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4124 u78 78),Z7808,(R Z352 u103 103)⟩,⟨Z1224,(R Z5096 u78 78),Z1224,Z1224⟩,⟨Z2043,Z5618,Z2043,Z2043⟩,⟨(R u113 Z2933 113),(R (R Z6756 u4 4) u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,(R (R (R Z4587 u63 63) u100 100) u127 127),Z550,Z550⟩,⟨Z1411,(R (R Z5207 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R (R Z6847 u4 4) u64 64) u68 68),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4804,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5339 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R (R Z6000 u4 4) u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,Z7242,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3831,(R Z7675 u88 88),(R Z139 u68 68)⟩,⟨Z1141,Z5007,Z1141,Z1141⟩,⟨Z1940,Z5494,Z1940,Z1940⟩,⟨Z2748,Z6578,Z2748,Z2748⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4172 u78 78),(R Z7850 u64 64),(R (R Z403 u80 80) u88 88)⟩,⟨Z1323,(R (R (R Z5126 u63 63) u78 78) u127 127),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R Z5653 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2995 u124 124),(R (R Z6777 u4 4) u68 68),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4656,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u60 Z1433 60),Z5240,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2318 109),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,(R (R Z6871 u4 4) u68 68),Z3422,Z3422⟩⟩,⟨⟨Z932,Z4850,Z932,Z932⟩,⟨(R u93 Z1590 93),Z5368,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z6054 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3641,(R Z7291 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z276,Z3876,Z7718,Z276⟩,⟨Z1186,(R Z5047 u120 120),Z1186,Z1186⟩,⟨Z1966,Z5536,Z1966,Z1966⟩,⟨Z2785,Z6676,Z2785,Z2785⟩⟩,⟨⟨Z475,Z4256,Z475,Z475⟩,⟨Z1353,(R (R (R Z5149 u78 78) u100 100) u103 103),Z1353,Z1353⟩,⟨(R u108 Z2175 108),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u60 Z3061 60),(R (R Z6808 u4 4) u68 68),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z767,Z4737,Z767,Z767⟩,⟨(R u29 Z1474 29),Z5280,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),Z5855,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3495,Z6948,Z3495,Z3495⟩⟩,⟨⟨Z983,(R (R Z4888 u63 63) u127 127),Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5401,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z6366,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3682,(R Z7508 u88 88),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3738,(R Z7596 u64 64),(R u65 Z32 65)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4926,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z6464 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z328,Z4080,Z7774,Z328⟩,⟨Z1211,(R Z5074 u78 78),Z1211,Z1211⟩,⟨Z2031,(R (R Z5586 u63 63) u127 127),Z2031,Z2031⟩,⟨Z2856,(R (R Z6738 u4 4) u68 68),Z2856,Z2856⟩⟩,⟨⟨Z522,(R (R Z4420 u63 63) u127 127),Z522,Z522⟩,⟨Z1389,(R (R Z5183 u78 78) u120 120),Z1389,Z1389⟩,⟨Z2231,(R Z5743 u120 120),Z2231,Z2231⟩,⟨Z3199,(R (R Z6833 u4 4) u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z792 16),Z4769,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1500,Z5318,Z1500,Z1500⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z5980 u4 4) u68 68),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3547,(R (R Z7117 u64 64) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R (R Z7651 u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z1108,(R Z4975 u120 120),Z1108,Z1108⟩,⟨Z1830,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1830,Z1830⟩,⟨Z2681,Z6536,Z2681,Z2681⟩⟩,⟨⟨Z357,(R Z4136 u78 78),Z7813,Z357⟩,⟨Z1254,(R Z5104 u78 78),Z1254,Z1254⟩,⟨Z2047,(R Z5627 u103 103),Z2047,Z2047⟩,⟨Z2952,(R (R Z6761 u4 4) u68 68),Z2952,Z2952⟩⟩,⟨⟨Z556,Z4595,Z556,Z556⟩,⟨Z1415,Z5213,Z1415,Z1415⟩,⟨(R u45 Z2303 45),(R (R Z5784 u100 100) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3331,(R (R Z6852 u4 4) u68 68),Z3331,Z3331⟩⟩,⟨⟨Z904,(R (R Z4812 u63 63) u127 127),Z904,Z904⟩,⟨(R u93 Z1535 93),Z5345,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R (R Z6012 u4 4) u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,Z7269,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3858,(R (R Z7681 u64 64) u88 88),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),(R (R Z5017 u100 100) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1947,(R Z5499 u120 120),Z1947,Z1947⟩,⟨Z2754,Z6594,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),(R Z4184 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R (R Z5134 u78 78) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),(R (R Z6795 u4 4) u68 68),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4691 u63 63) u127 127),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1444,Z5253,Z1444,Z1444⟩,⟨(R u109 Z2322 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,(R (R Z6875 u4 4) u68 68),Z3456,Z3456⟩⟩,⟨⟨Z941,(R (R Z4858 u63 63) u127 127),Z941,Z941⟩,⟨Z1606,(R Z5377 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z6118,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3651,Z7371,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z286,Z3881,(R Z7722 u64 64),Z286⟩,⟨Z1194,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1194,Z1194⟩,⟨Z1971,(R (R Z5543 u100 100) u103 103),Z1971,Z1971⟩,⟨Z2797,Z6696,Z2797,Z2797⟩⟩,⟨⟨Z488,(R (R Z4312 u63 63) u127 127),Z488,Z488⟩,⟨Z1357,(R (R Z5157 u78 78) u103 103),Z1357,Z1357⟩,⟨Z2182,Z5718,Z2182,Z2182⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z6813 u4 4) u68 68),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4744,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5286 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3501,(R Z6979 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z988,(R (R Z4903 u63 63) u127 127),Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5408 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z6382,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3689,Z7517,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31777 ok31777)
