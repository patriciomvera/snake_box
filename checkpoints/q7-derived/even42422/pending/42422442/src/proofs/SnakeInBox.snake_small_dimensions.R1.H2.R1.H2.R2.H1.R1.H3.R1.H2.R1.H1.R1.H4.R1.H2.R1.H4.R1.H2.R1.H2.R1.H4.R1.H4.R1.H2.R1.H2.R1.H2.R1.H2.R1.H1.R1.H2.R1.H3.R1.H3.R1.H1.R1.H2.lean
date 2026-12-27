import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s24372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001475) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 109963377180726) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 14497120324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958123)) (node (node (lf 900799099506311300) (lf 5829873772398985314328) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062952877763674252) (lf 1107970730417373204) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 1108004267937939512) (lf 44535388872717) (lf 44535388872717)) (lf 3178761)) (node (node (lf 1140973577) (lf 7527091322972686172188) (lf 1140973577) (lf 1140973577)) (node (lf 65424633159703) (lf 90169080578056) (lf 65424633159703) (lf 65424633159703)) (lf 1108004270018969750) (lf 3490135)) (node (node (lf 118209782145159) (lf 819749695819005996) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 129751902421006) (lf 1564843) (lf 1564843)) (lf 1892547) (lf 783715955829489692))) (node (node (node (lf 1089541) (lf 6715317483540607893520) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 117660629778496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512007) (lf 2097232) (lf 13490512007) (lf 13490512007)) (lf 958517)) (node (node (lf 42334217805837) (lf 7527046284777389129752) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 15838576667) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464460) (lf 1153049061109858372) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3359007)) (node (node (lf 10134659219) (lf 6715389548831227346974) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 1153011673687425032) (lf 135802505322663) (lf 135802505322663)) (lf 12765570287955020955674) (lf 3309923)) (node (node (lf 1261038683667202056) (lf 7084360467899201519662) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 499741) (lf 1153049057888632852) (lf 499741) (lf 499741)) (lf 16443613413) (lf 1008893184392585246))) (node (node (node (lf 11074183301) (lf 7084324422609508073488) (lf 11074183301) (lf 11074183301)) (node (lf 303113) (lf 698134917183275016) (lf 303113) (lf 303113)) (node (lf 12101424440460528091144) (lf 8707610890496253411364) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1112522164304265398)) (node (node (lf 112711552835717) (lf 109961363914776) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 1062940781927301158) (lf 12282405043) (lf 12282405043)) (node (lf 1513254010118275088) (lf 1099005866923688040) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3522875)) (node (node (lf 99516071190675) (lf 810734799982854174) (lf 99516071190675) (lf 99516071190675)) (node (lf 466999) (lf 9076680864566774104072) (lf 466999) (lf 466999)) (lf 761933) (lf 3219847)) (node (node (lf 253979) (lf 109962840309806) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 1153049058022850582) (lf 12953575583) (lf 12953575583)) (lf 16040911047) (lf 1008905279020490804))) (node (node (node (lf 11208417415) (lf 7084369458605781860368) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 85221547048972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 9003074047650059616292) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 17181884654)) (node (node (lf 9731956871) (lf 6715389547731715719196) (lf 9731956871) (lf 9731956871)) (node (lf 103916265447589) (lf 135250333057104) (lf 103916265447589) (lf 103916265447589)) (lf 1761367) (lf 3408201)) (node (node (lf 47832447049751) (lf 963857187447930910) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495992472) (lf 9076842994153359736840) (lf 864792845495992472) (lf 864792845495992472)) (lf 141302345474265) (lf 918841536031588368)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (node (lf 140750441922744) (lf 14496874534) (lf 140750441922744) (lf 140750441922744)) (lf 15772246187) (lf 112155823800387)))) (node (node (node (node (lf 1106053) (lf 5756068777307456864272) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 12214501430) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 135253084520516) (lf 112713432342661) (lf 112713432342661)) (lf 16040911023)) (node (node (lf 1006739467) (lf 702645110390882328) (lf 1006739467) (lf 1006739467)) (node (lf 3154468903) (lf 1044920335768289302) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939109294114947084) (lf 9002902928456405270596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3244301)) (node (node (lf 44531361882121) (lf 7896071240443822080028) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104703966975552176150) (lf 108860778528776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 119311441666201) (lf 3440987)) (node (node (lf 7896026202252887867526) (lf 7896071249239915102252) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1400987) (lf 9003074035555431710734) (lf 1400987) (lf 1400987)) (lf 1990851) (lf 900805692213452828))) (node (node (node (lf 1409392645) (lf 6346391609265000529936) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 13422461000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 16510550134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 134706416615604)) (node (node (lf 112709673787531) (lf 8264925054926368129048) (lf 112709673787531) (lf 112709673787531)) (node (lf 385069) (lf 2097307) (lf 385069) (lf 385069)) (node (lf 13624729743) (lf 1098987168514834502) (lf 13624729743) (lf 13624729743)) (lf 3195173)) (node (node (lf 14161207443) (lf 6641611579735509680158) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8560036922513145774088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1728715) (lf 3162479)) (node (node (lf 119307280507017) (lf 98967723868206) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058221) (lf 101165136543766) (lf 12685058221) (lf 12685058221)) (lf 16443547813) (lf 864785690951942188))) (node (node (node (lf 4764803079) (lf 6641611572038928285712) (lf 4764803079) (lf 4764803079)) (node (lf 7046733833) (lf 828747552714588168) (lf 7046733833) (lf 7046733833)) (node (lf 128107668906183) (lf 9002839860469435924516) (lf 128107668906183) (lf 128107668906183)) (lf 7852597305)) (node (node (lf 7527046280383705464964) (lf 117657945423896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 1044936279022436408) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 1108019663248212084) (lf 1728595) (lf 1728595)) (lf 3506497)) (node (node (lf 99516071190661) (lf 819741999237611550) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 9002902895471056437256) (lf 3825639449) (lf 3825639449)) (lf 15101304989) (lf 3441021)) (node (node (lf 1269899) (lf 1008901980485746734) (lf 1269899) (lf 1269899)) (node (lf 1564855) (lf 107763145932836) (lf 1564855) (lf 1564855)) (lf 15503777959) (lf 12215148598))) (node (node (node (lf 1677860873) (lf 100065222246416) (lf 1677860873) (lf 1677860873)) (node (lf 7315234853) (lf 1098963530625744908) (lf 7315234853) (lf 7315234853)) (node (lf 15772262603) (lf 8560172046994641551398) (lf 15772262603) (lf 15772262603)) (lf 17248821441)) (node (node (lf 96217938911371) (lf 94568469331996) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 1071984265065775208) (lf 134702591025317) (lf 134702591025317)) (lf 12618104422856248672278) (lf 3457357)) (node (node (lf 87421443301511) (lf 6641611587432091074604) (lf 87421443301511) (lf 87421443301511)) (node (lf 516157) (lf 107761535320076) (lf 516157) (lf 516157)) (lf 17181712604) (lf 1008913528579162128)) (node (node (lf 10551960982613777399822) (lf 918833285667848244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 135251071254566) (lf 614467) (lf 614467)) (lf 13429720636300764741676) (lf 1008918477656555596)))) (node (node (node (node (lf 1597573) (lf 6715299469142098378768) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049378) (lf 109964048269376) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412634141899923931268) (lf 127556637229126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443662515)) (node (node (lf 11476787339) (lf 6420178589958019465240) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 13153894427) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 1044942872669454404) (lf 130305886871693) (lf 130305886871693)) (lf 3375385)) (node (node (lf 79724123619464) (lf 109961632350236) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669491) (lf 129751499767816) (lf 135802102669491) (lf 135802102669491)) (lf 119311374549144) (lf 3375457)) (node (node (lf 13745439023113) (lf 109962706092076) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 129752305074196) (lf 4362575917) (lf 4362575917)) (lf 7047258181) (lf 1008892084880957468))) (node (node (node (lf 4630814725) (lf 7084261372214724771856) (lf 4630814725) (lf 4630814725)) (node (lf 7046750245) (lf 1008918473160163404) (lf 7046750245) (lf 7046750245)) (node (lf 40136939708425) (lf 17181769832) (lf 40136939708425) (lf 40136939708425)) (lf 7986896983)) (node (node (lf 86321394720901) (lf 98966247473176) (lf 86321394720901) (lf 86321394720901)) (node (lf 385041) (lf 891802896575283236) (lf 385041) (lf 385041)) (node (lf 13557612686) (lf 140751985492038) (lf 13557612686) (lf 13557612686)) (lf 3424565)) (node (node (lf 46731190509587) (lf 7527055295275178770462) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515577) (lf 7231952413996934955016) (lf 1515577) (lf 1515577)) (lf 1810525) (lf 3252619)) (node (node (lf 119309428007061) (lf 8264961095818015064110) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592311) (lf 129752439291926) (lf 4362592311) (lf 4362592311)) (lf 7047274567) (lf 1008900880973979692))) (node (node (node (lf 4764917767) (lf 783705505637187600) (lf 4764917767) (lf 4764917767)) (node (lf 7046897673) (lf 1044920334828765192) (lf 7046897673) (lf 7046897673)) (node (lf 119310502109321) (lf 8560181053094384680996) (lf 119310502109321) (lf 119310502109321)) (lf 206715971502136)) (node (node (lf 1171471) (lf 6715326497336932417564) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 118760410406980) (lf 64325255864341) (lf 64325255864341)) (lf 16309182611) (lf 3195205)) (node (node (lf 810731505810817156) (lf 864777995511398430) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 532537) (lf 1044909887320621064) (lf 532537) (lf 532537)) (lf 6510338079) (lf 3383707)) (node (node (lf 10478164998020038606860) (lf 123156980039726) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 129753378816036) (lf 1581121) (lf 1581121)) (lf 15638249700) (lf 1008911876090257472))) (node (node (node (lf 110510650499207) (lf 105562780467216) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125901) (lf 882790748645785614) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 8707908129171172032550) (lf 15772246155) (lf 15772246155)) (lf 3260675)) (node (node (lf 10671480967) (lf 783712102706954268) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 81372987424776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 135804250415303) (lf 3375445)) (node (node (lf 118207768879239) (lf 95669054717996) (lf 118207768879239) (lf 118207768879239)) (node (lf 516123) (lf 17181016076) (lf 516123) (lf 516123)) (lf 106994141370981130044981282) (lf 918817891968114712)) (node (node (lf 104464276209814) (lf 1008905279020630068) (lf 104464276209814) (lf 104464276209814)) (node (lf 1663171) (lf 14497022008) (lf 1663171) (lf 1663171)) (lf 130307833233580) (lf 13691805772)))) (node (node (node (node (lf 1204363) (lf 5829873768000938803216) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 963875879145603136) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 15570108496) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1108019665060905138)) (node (node (lf 24740957888523) (lf 711652309645639704) (lf 24740957888523) (lf 24740957888523)) (node (lf 131404458746023) (lf 1269840) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629901) (lf 1044953873959944260) (lf 130306960629901) (lf 130306960629901)) (lf 3391773)) (node (node (lf 9731948680) (lf 10469670940) (lf 9731948680) (lf 9731948680)) (node (lf 135802102669479) (lf 7305649318299359805448) (lf 135802102669479) (lf 135802102669479)) (lf 761883) (lf 3490145)) (node (node (lf 10330428896601853558792) (lf 11543412780) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094074909) (lf 9002893894868871446548) (lf 4094074909) (lf 4094074909)) (lf 15906709733) (lf 810734798842003486))) (node (node (node (lf 13221568645) (lf 86871082516496) (lf 13221568645) (lf 13221568645)) (node (lf 3825524745) (lf 1008923970718318676) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874309) (lf 135255903092846) (lf 57729796874309) (lf 57729796874309)) (lf 16577880247)) (node (node (lf 112710479126669) (lf 864774696976515096) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362444817) (lf 882796796832153638) (lf 4362444817) (lf 4362444817)) (node (lf 53331750395977) (lf 17181638736) (lf 53331750395977) (lf 53331750395977)) (lf 3522871)) (node (node (lf 46732801155093) (lf 95668115193886) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543159) (lf 882780299124572168) (lf 4362543159) (lf 4362543159)) (lf 6510321693) (lf 3449251)) (node (node (lf 972878684850667668) (lf 7896071250339426730030) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309023) (lf 6789149499130388987926) (lf 4228309023) (lf 4228309023)) (lf 16577798375) (lf 1008913530592428078))) (node (node (node (lf 13355786375) (lf 7527082309176361648144) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 747682759690207244) (lf 11611234443) (lf 11611234443)) (node (lf 972888033719779464) (lf 1044953871812460580) (lf 972888033719779464) (lf 972888033719779464)) (lf 1711431637323710524)) (node (node (lf 96216999387275) (lf 7895918118056491204636) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 1044943975603830854) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12544200348022960848916) (lf 3342661)) (node (node (lf 30238650343447) (lf 109961766567966) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107974297) (lf 1044953869933412360) (lf 101717107974297) (lf 101717107974297)) (lf 193520556818524) (lf 774698305241579536)) (node (node (lf 990878240020267148) (lf 7527136372163099492404) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624304824) (lf 17181212708) (lf 106115624304824) (lf 106115624304824)) (lf 7449976939) (lf 918844288233209928))) (node (node (node (lf 110511187370117) (lf 1008885487811330064) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884109) (lf 10403086356) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921869) (lf 9002902921859335503928) (lf 44535388921869) (lf 44535388921869)) (lf 3449251)) (node (node (lf 1187857) (lf 7527082315773431414812) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 7305586267904576503816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 135804116066455) (lf 3539285)) (node (node (lf 118209782145171) (lf 8264952087519248678956) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 1153051256375050252) (lf 1548467) (lf 1548467)) (lf 1876163) (lf 1008913529116033048)) (node (node (lf 352291) (lf 7527136373262611120182) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 135252279214136) (lf 55531042086981) (lf 55531042086981)) (lf 1957999) (lf 688195))))) (node (node (node (node (node (lf 286725) (lf 14362894422) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 7896125297933001785398) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 127556503011396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040943791)) (node (node (lf 900803497552822404) (lf 6641530511643681980440) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 10403102742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 1153055657374416952) (lf 59928820162573) (lf 59928820162573)) (lf 3211529)) (node (node (lf 44531361898505) (lf 819740899725983772) (lf 44531361898505) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 91268592222216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1108003719927611542) (lf 3539287)) (node (node (lf 6715326495144419672198) (lf 8264961094718503436332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564827) (lf 130851414065166) (lf 1564827) (lf 1564827)) (lf 1892515) (lf 810733699330375708))) (node (node (node (lf 872488965) (lf 7084252365015470014480) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652258) (lf 123158187999296) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 15571026024) (lf 118210990497927) (lf 118210990497927)) (lf 7852433461)) (node (node (lf 81000834017446539126980612) (lf 94568200896536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664260750) (lf 15838961772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 9003074065242245660740) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3408159)) (node (node (lf 12013707411) (lf 7084324430306089467934) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 7231871349203642138632) (lf 135801968320663) (lf 135801968320663)) (lf 1810643) (lf 3178861)) (node (node (lf 84122774184073) (lf 7527082325669036064814) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 1153055654958497812) (lf 12953559221) (lf 12953559221)) (lf 15906676933) (lf 10603749406))) (node (node (node (lf 13221666949) (lf 7527046280379342618640) (lf 13221666949) (lf 13221666949)) (node (lf 860197) (lf 10402988040) (lf 860197) (lf 860197)) (node (lf 119310502125765) (lf 9002758795676143108132) (lf 119310502125765) (lf 119310502125765)) (lf 7986913385)) (node (node (lf 112711552966797) (lf 7896125281440327368728) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1071947981182058534) (lf 12148170899) (lf 12148170899)) (node (lf 1513262256791060496) (lf 1108013066178445416) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 3375425)) (node (node (lf 99516339626131) (lf 8264952079822667284510) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655833) (lf 1153029265873731592) (lf 3825655833) (lf 3825655833)) (lf 6241755165) (lf 3375485)) (node (node (lf 1286299) (lf 918829987132964910) (lf 1286299) (lf 1286299)) (node (lf 1581247) (lf 1153055655092715542) (lf 1581247) (lf 1581247)) (lf 16040911015) (lf 1008913530995081268))) (node (node (node (lf 13355901063) (lf 7527091316375616405520) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 118757658820620) (lf 1417261) (lf 1417261)) (node (lf 7181279307) (lf 7231952430489609371686) (lf 7181279307) (lf 7181279307)) (lf 17181884606)) (node (node (lf 96217938927759) (lf 7084324429206577840156) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916265447573) (lf 17181139024) (lf 103916265447573) (lf 103916265447573)) (lf 65426780905495) (lf 3457353)) (node (node (lf 87421443301523) (lf 10603888670) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717040857240) (lf 1153049057083326472) (lf 101717040857240) (lf 101717040857240)) (lf 140752589652184) (lf 79170474893328)) (node (node (lf 10551816850382935736334) (lf 7527172400960118521908) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 140750441906360) (lf 127554489745446) (lf 140750441906360) (lf 140750441906360)) (lf 1071986469458493610) (lf 112163272949836)))) (node (node (node (node (lf 1138821) (lf 5829855753602429288464) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 117659958689846) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 17181474884) (lf 125907840311429) (lf 125907840311429)) (lf 1958063)) (node (node (lf 9597722763) (lf 7895909108658213191704) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 11007123492) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939107644646129676) (lf 9076689904751377694788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3211535)) (node (node (lf 5435957261) (lf 8265006121918684200988) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407757334) (lf 9127460872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123709622395033) (lf 3490139)) (node (node (lf 7896026205551489900678) (lf 8265006130714777223212) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 855787295240175770) (lf 101165002326036) (lf 855787295240175770) (lf 855787295240175770)) (lf 1990819) (lf 918820090991370268))) (node (node (node (lf 2483134469) (lf 6420178585559972954128) (lf 2483134469) (lf 2483134469)) (node (lf 319525) (lf 117661166649416) (lf 319525) (lf 319525)) (node (lf 1646665) (lf 2097368) (lf 1646665) (lf 1646665)) (lf 16443654324)) (node (node (lf 95118293049483) (lf 95667712540696) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362461229) (lf 747687708499165220) (lf 4362461229) (lf 4362461229)) (node (lf 16040681615) (lf 140750776565830) (lf 16040681615) (lf 16040681615)) (lf 3326245)) (node (node (lf 14161436819) (lf 6715398556030482104350) (lf 14161436819) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 8707610875103090622472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1728667) (lf 3244399)) (node (node (lf 119309428007063) (lf 7527091332868290822190) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685058205) (lf 108861718052886) (lf 12685058205) (lf 12685058205)) (lf 15369543845) (lf 918828892922937388))) (node (node (node (lf 1543626759) (lf 6715398548333900709904) (lf 1543626759) (lf 1543626759)) (node (lf 466953) (lf 882790748243132424) (lf 466953) (lf 466953)) (node (lf 119310502125705) (lf 7305793448880598712356) (lf 119310502125705) (lf 119310502125705)) (lf 206716105818216)) (node (node (lf 7527046286980976582794) (lf 123155503644696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308920467) (lf 1071957876786708536) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 140753864687732) (lf 5839167571) (lf 5839167571)) (lf 3522881)) (node (node (lf 99516339626117) (lf 100066161770526) (lf 99516339626117) (lf 99516339626117)) (node (lf 466997) (lf 9076689871766028861448) (lf 466997) (lf 466997)) (lf 14832738461) (lf 3473789)) (node (node (lf 1286173) (lf 11677630510) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 11006509092) (lf 12819226783) (lf 12819226783)) (lf 1908841) (lf 918839882200670272))) (node (node (node (lf 40133852274697) (lf 7527136352371890192400) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315234829) (lf 10403037198) (lf 7315234829) (lf 7315234829)) (node (lf 13758980235) (lf 1044926379995037734) (lf 13758980235) (lf 13758980235)) (lf 17248813248)) (node (node (lf 10671480971) (lf 6641611578635998052380) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025301) (lf 140753058881640) (lf 134702591025301) (lf 134702591025301)) (lf 12618104419007622332438) (lf 3178833)) (node (node (lf 100615985504407) (lf 7084333445201925619756) (lf 100615985504407) (lf 100615985504407)) (node (lf 499763) (lf 9395896332) (lf 499763) (lf 499763)) (lf 17181712600) (lf 9664225296)) (node (node (lf 105014031999119) (lf 7896125296833490157620) (lf 105014031999119) (lf 105014031999119)) (node (lf 680003) (lf 17181229094) (lf 680003) (lf 680003)) (lf 130307900154029) (lf 1008918473160097859)))) (node (node (node (node (lf 1138823) (lf 7084234350616960499728) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 918839882737614912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026930679425286276) (lf 135253218738246) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577880275)) (node (node (lf 13624270987) (lf 6641539518842936737816) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 13154607172) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 1098986069003206724) (lf 130306960629957) (lf 130306960629957)) (lf 3408153)) (node (node (lf 79724123619464) (lf 918820091528314908) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015777091751) (lf 134149546344456) (lf 105015777091751) (lf 105015777091751)) (lf 123159866572952) (lf 3408225)) (node (node (lf 31337759301653) (lf 918828887621337132) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 134150351650836) (lf 4362575901) (lf 4362575901)) (lf 7315693637) (lf 10469531676))) (node (node (node (lf 9463472261) (lf 7526983229984559317008) (lf 9463472261) (lf 9463472261)) (node (lf 466983) (lf 13690896460) (lf 466983) (lf 466983)) (node (lf 57729796874311) (lf 134156257230956) (lf 57729796874311) (lf 57729796874311)) (lf 7986798679)) (node (node (lf 95117487743109) (lf 7084369463003828371480) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362461201) (lf 1044925283906158628) (lf 4362461201) (lf 4362461201)) (node (lf 15973564558) (lf 1153049061244076102) (lf 15973564558) (lf 15973564558)) (lf 3522869)) (node (node (lf 46732801122323) (lf 783713202218582046) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953558581) (lf 7305739390291907379208) (lf 35737953558581) (lf 35737953558581)) (lf 6510321749) (lf 3375481)) (node (node (lf 119309428007049) (lf 100067235512366) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592303) (lf 135249997512726) (lf 4362592303) (lf 4362592303)) (lf 7986864231) (lf 11543273516))) (node (node (node (lf 9597689991) (lf 8264925050528321617936) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 698139315498287116) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 9002902910864219226148) (lf 128106595131529) (lf 128106595131529)) (lf 208914994790492)) (node (node (lf 25840603766799) (lf 7084261378811794538524) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 1044942876092203076) (lf 64324987297813) (lf 64324987297813)) (lf 1089988771729391762) (lf 3227973)) (node (node (lf 810733704834072708) (lf 7896071241543333707806) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543129) (lf 1098953083654373384) (lf 4362543129) (lf 4362543129)) (lf 6376054815) (lf 684626312694005776)) (node (node (lf 85837127663780156267462668) (lf 7084369478396991160372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047702584) (lf 130852890460196) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 128108541542600) (lf 12885450816))) (node (node (node (lf 110511187370119) (lf 109960827043856) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915460010125) (lf 85221681266702) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 9003056034351061729318) (lf 1679437) (lf 1679437)) (lf 3293443)) (node (node (lf 11745222791) (lf 8264925057125391384604) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 7305577260705321746440) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311441649815) (lf 3391829)) (node (node (lf 118209782161559) (lf 7527082324569524437036) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 1062926485121794060) (lf 417835) (lf 417835)) (lf 1892581) (lf 918841536568459288)) (node (node (lf 104464276209806) (lf 12080283700) (lf 104464276209806) (lf 104464276209806)) (node (lf 1728707) (lf 127555697705016) (lf 1728707) (lf 1728707)) (lf 1067481769849749676) (lf 117653516222531)))) (node (node (node (node (lf 1597579) (lf 6346382602065745772560) (lf 1597579) (lf 1597579)) (node (lf 3691372583) (lf 1008911876090396736) (lf 3691372583) (lf 3691372583)) (node (lf 12027736542807803314182) (lf 15838576720) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2007157)) (node (node (lf 24740957921293) (lf 7895918115857467949080) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 1769499) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464516) (lf 1098997069488488516) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3440925)) (node (node (lf 9731932296) (lf 117658213859356) (lf 9731932296) (lf 9731932296)) (node (lf 135802102669463) (lf 972867688592605192) (lf 135802102669463) (lf 135802102669463)) (lf 778323) (lf 3514795)) (node (node (lf 1261038683667218452) (lf 117659287601196) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 499765) (lf 118757188567060) (lf 499765) (lf 499765)) (lf 16443580645) (lf 918821190502998046))) (node (node (node (lf 10000375941) (lf 6420241635954756255760) (lf 10000375941) (lf 10000375941)) (node (lf 7046897703) (lf 14362001492) (lf 7046897703) (lf 7046897703)) (node (lf 44535120437257) (lf 135256305746036) (lf 44535120437257) (lf 44535120437257)) (lf 16577781975)) (node (node (lf 112711552868493) (lf 7896071238244798824472) (lf 112711552868493) (lf 112711552868493)) (node (lf 532497) (lf 91269867634726) (lf 532497) (lf 532497)) (node (lf 44535388905489) (lf 1108013059601662032) (lf 44535388905489) (lf 44535388905489)) (lf 3359035)) (node (node (lf 46732801187861) (lf 7084360459103108497438) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558553) (lf 972885280778911752) (lf 35737953558553) (lf 35737953558553)) (lf 6241820749) (lf 3506553)) (node (node (lf 972878684850667656) (lf 8265006131814288850990) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228243487) (lf 9002758787979561713686) (lf 4228243487) (lf 4228243487)) (lf 15638257863) (lf 864790088998453300))) (node (node (node (lf 10134610055) (lf 810727103401459728) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 828747552983023628) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 140751985213476) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17249001711)) (node (node (lf 9731956875) (lf 86871887822876) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740197) (lf 127553751547984) (lf 101716973740197) (lf 101716973740197)) (lf 12544308438262509879316) (lf 3162439)) (node (node (lf 47830836387863) (lf 918821191039942686) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719513) (lf 140751984984072) (lf 106115288719513) (lf 106115288719513)) (lf 1585320401457348688) (lf 810727102260609040)) (node (node (lf 990895282651873428) (lf 864790090139303988) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 101166210285606) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040960235) (lf 109956800512067))) (node (node (node (lf 110511187435657) (lf 9664364560) (lf 110511187435657) (lf 110511187435657)) (node (lf 846771849111306380) (lf 738675560972320788) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551710789) (lf 1098979471933440056) (lf 59928551710789) (lf 59928551710789)) (lf 3514795)) (node (node (lf 9346855575561) (lf 810733700471226396) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 675614716265152520) (lf 65424767508503) (lf 65424767508503)) (lf 1108004270019068102) (lf 3359063)) (node (node (lf 100615985488007) (lf 98967589650476) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 90169483231246) (lf 1548459) (lf 1548459)) (lf 1876131) (lf 10201096216)) (node (node (lf 417827) (lf 864791189650931766) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 17181376568) (lf 46734412128261) (lf 46734412128261)) (lf 201218077835366) (lf 1597524))))) (node (node (node (node (node (lf 90119) (lf 15033172003) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 129755526299716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1958119)) (node (node (lf 900803498022609030) (lf 6715317487938654404632) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062952877763625100) (lf 738675561106538518) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 891820483728162884) (lf 59928551661581) (lf 59928551661581)) (lf 3227913)) (node (node (lf 5435957263) (lf 100066027552796) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855654) (lf 101164197019656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123709622509769) (lf 3359067)) (node (node (lf 7895918115861830975622) (lf 100067101294636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466539) (lf 135249460641806) (lf 1466539) (lf 1466539)) (lf 1990891) (lf 819740898585133084))) (node (node (node (lf 2483101701) (lf 702640712344371216) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 112163608428616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503909063) (lf 15839461484) (lf 15503909063) (lf 15503909063)) (lf 7852433461)) (node (node (lf 86321394720907) (lf 7084333434206809341976) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 15973179502) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472097415308) (lf 118760544010310) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3440927)) (node (node (lf 14161191059) (lf 774706002963824670) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 747672310303211528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810635) (lf 3309933)) (node (node (lf 101715094462613) (lf 810743596075876398) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 90170020102166) (lf 12953559213) (lf 12953559213)) (lf 15906676901) (lf 783720904101576748))) (node (node (node (lf 13221798021) (lf 774698306382430224) (lf 13221798021) (lf 13221798021)) (node (lf 3825508361) (lf 738675560167014408) (lf 3825508361) (lf 3825508361)) (node (lf 128106595147973) (lf 1153012775078117412) (lf 128106595147973) (lf 128106595147973)) (lf 7986913337)) (node (node (lf 6346382602072256233604) (lf 112160387203096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308936883) (lf 882806692436803640) (lf 16308936883) (lf 16308936883)) (node (lf 1513262256791027728) (lf 140753059381352) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3408193)) (node (node (lf 86321931657349) (lf 98966650126366) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953542169) (lf 891787498379329544) (lf 35737953542169) (lf 35737953542169)) (lf 761885) (lf 3391869)) (node (node (lf 1302683) (lf 112161863598126) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 91270471270436) (lf 12819292335) (lf 12819292335)) (lf 16577781959) (lf 100061195821110))) (node (node (node (lf 13356032135) (lf 819734302656217104) (lf 13356032135) (lf 13356032135)) (node (lf 3020251173) (lf 1044920335097200652) (lf 3020251173) (lf 3020251173)) (node (lf 5167996939) (lf 8560118003799113007142) (lf 5167996939) (lf 5167996939)) (lf 17181819070)) (node (node (lf 10671497359) (lf 7527046286976412385308) (lf 10671497359) (lf 10671497359)) (node (lf 134702859493557) (lf 127557845606504) (lf 134702859493557) (lf 134702859493557)) (lf 12618104422856248672326) (lf 3375437)) (node (node (lf 100615582834835) (lf 117658348077086) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565532897432) (lf 78074720927756) (lf 105565532897432) (lf 105565532897432)) (lf 15101296856) (lf 107212048072720)) (node (node (lf 10551960965571011592206) (lf 900818887158333492) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 129753513033766) (lf 565315) (lf 565315)) (lf 1941613) (lf 963882476215304259)))) (node (node (node (node (lf 1204357) (lf 6420151563962208682000) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 123157516910646) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649893058) (lf 13288210502) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16577896691)) (node (node (lf 11476770955) (lf 85772107743256) (lf 11476770955) (lf 11476770955)) (node (lf 7449468967) (lf 11141341222) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871749) (lf 1153030369411907652) (lf 130305886871749) (lf 130305886871749)) (lf 3244303)) (node (node (lf 5435957257) (lf 105563585773596) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957927) (lf 14496628744) (lf 101717107957927) (lf 101717107957927)) (lf 123159866687688) (lf 3539291)) (node (node (lf 7896026205551422750854) (lf 105564659515436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 9932767252) (lf 1548349) (lf 1548349)) (lf 8929278100447367282850) (lf 85767544659996))) (node (node (node (lf 4630618117) (lf 6641539514444890226704) (lf 4630618117) (lf 4630618117)) (node (lf 3825524773) (lf 123158724870216) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453701) (lf 134155988795496) (lf 44535120453701) (lf 44535120453701)) (lf 16443539636)) (node (node (lf 112710479093899) (lf 6715425574329711493144) (lf 112710479093899) (lf 112710479093899)) (node (lf 3154485265) (lf 828752501791981604) (lf 3154485265) (lf 3154485265)) (node (lf 16040648847) (lf 1044953874094161990) (lf 16040648847) (lf 16040648847)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 7084333437505344225310) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 9002758780282980319240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1663131) (lf 3285391)) (node (node (lf 101715094446217) (lf 819750795330633774) (lf 101715094446217) (lf 101715094446217)) (node (lf 12684992669) (lf 10066984982) (lf 12684992669) (lf 12684992669)) (lf 1892455) (lf 918841537910636588))) (node (node (node (lf 4764852231) (lf 7084333429808762830864) (lf 4764852231) (lf 4764852231)) (node (lf 860217) (lf 85221278613512) (lf 860217) (lf 860217)) (node (lf 128106595147913) (lf 972885282657959972) (lf 128106595147913) (lf 128106595147913)) (lf 206716105818168)) (node (node (lf 7527046286980775231620) (lf 6346391615862070296604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 891820488761327684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 8781713156148537688168) (lf 16309215443) (lf 16309215443)) (lf 3547567)) (node (node (lf 702645114753925252) (lf 7379562407478526738462) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825639449) (lf 1153030365385375752) (lf 3825639449) (lf 3825639449)) (lf 123160135041180) (lf 3506557)) (node (node (lf 10478164980977407000588) (lf 8265105211006091182126) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564847) (lf 14496858148) (lf 1564847) (lf 1564847)) (lf 860233) (lf 105558753960000))) (node (node (node (lf 79791760533807327459983364) (lf 864770298930003984) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 738675560569667598) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 140748629082150) (lf 1925323) (lf 1925323)) (lf 3195139)) (node (node (lf 11745222795) (lf 7084333436405832597532) (lf 11745222795) (lf 11745222795)) (node (lf 134702322458773) (lf 76974940848136) (lf 134702322458773) (lf 134702322458773)) (lf 119311441748167) (lf 3211601)) (node (node (lf 118208171548823) (lf 783720898799976492) (lf 118208171548823) (lf 118208171548823)) (node (lf 499739) (lf 129751768203276) (lf 499739) (lf 499739)) (lf 843877) (lf 702645109250031640)) (node (node (lf 855771350710796430) (lf 112162266251316) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 108863999754296) (lf 1614019) (lf 1614019)) (lf 130307497500845) (lf 1008918479804039244)))) (node (node (node (node (lf 1204359) (lf 684626313834856464) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 7896125303430559924288) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878448541828) (lf 17181491270) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16577880243)) (node (node (lf 7453250302387237781643) (lf 6715326495137909162008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 13288128539) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 1107993268392165444) (lf 121509793800333) (lf 121509793800333)) (lf 3424537)) (node (node (lf 79724123619464) (lf 7896125283639350624284) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015777091735) (lf 135249057988616) (lf 105015777091735) (lf 105015777091735)) (lf 778333) (lf 3440993)) (node (node (lf 31337759301641) (lf 112161729380396) (lf 31337759301641) (lf 31337759301641)) (node (lf 532541) (lf 135249863294996) (lf 532541) (lf 532541)) (lf 7852564549) (lf 13087506460))) (node (node (node (lf 10000343173) (lf 711647911599128592) (lf 10000343173) (lf 10000343173)) (node (lf 319497) (lf 117661435084876) (lf 319497) (lf 319497)) (node (lf 44535120453641) (lf 135255768875116) (lf 44535120453641) (lf 44535120453641)) (lf 7986667575)) (node (node (lf 112709673787525) (lf 7896026202248525037592) (lf 112709673787525) (lf 112709673787525)) (node (lf 532525) (lf 1062939682415673380) (lf 532525) (lf 532525)) (node (lf 15973531790) (lf 9003074066341757288518) (lf 15973531790) (lf 15973531790)) (lf 3359031)) (node (node (lf 29139004497941) (lf 7895990176750040891422) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 1153022668803866632) (lf 31339772813337) (lf 31339772813337)) (lf 6510321741) (lf 3408249)) (node (node (lf 828746454143238280) (lf 7527136368864564609070) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592287) (lf 17181098006) (lf 4362592287) (lf 4362592287)) (lf 7449927751) (lf 918829992434565166))) (node (node (node (lf 10134560903) (lf 95667175669776) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 10403020812) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 9076689887159191650340) (lf 128107668906121) (lf 128107668906121)) (lf 208914994659388)) (node (node (lf 9961448974183116652550) (lf 7379409283991684235292) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 1062957274601717828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 64327135043605) (lf 3260741)) (node (node (lf 810733705035423876) (lf 105563719991326) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 466969) (lf 1107960283043332104) (lf 466969) (lf 466969)) (lf 1843297) (lf 702640711203520528)) (node (node (lf 103914386137229) (lf 8264961099116549947444) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744825) (lf 134151425392676) (lf 141300197744825) (lf 141300197744825)) (lf 15638249672) (lf 918844280247222307))) (node (node (node (lf 84122371432581) (lf 918813494458548240) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884133) (lf 1044920335231418382) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921925) (lf 1153049059096592422) (lf 44535388921925) (lf 44535388921925)) (lf 3350935)) (node (node (lf 11745353871) (lf 95667980976156) (lf 11745353871) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 82472499068936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135804250415255) (lf 3424597)) (node (node (lf 100615985488019) (lf 810742496564248620) (lf 100615985488019) (lf 100615985488019)) (node (lf 11584834534455200006170) (lf 140751985016844) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1925349) (lf 83568521404440)) (node (node (lf 303139) (lf 117659824472116) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 129754720993336) (lf 1613893) (lf 1613893)) (lf 130307833036972) (lf 123151745450051)))) (node (node (node (node (lf 1597587) (lf 6420169578360718196752) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 12885590080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430052551) (lf 16375513168) (lf 14430052551) (lf 14430052551)) (lf 7852679253)) (node (node (lf 42333143965709) (lf 86871619387416) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780147877691534) (lf 1769627) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990904631520952460) (lf 140751985475652) (lf 990904631520952460) (lf 990904631520952460)) (lf 3490077)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 8707601867903835865096) (lf 135801968418983) (lf 135801968418983)) (lf 778315) (lf 3539297)) (node (node (lf 10330428896601853558792) (lf 123156845821996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094009373) (lf 1098959680724140052) (lf 4094009373) (lf 4094009373)) (lf 15638241477) (lf 86867056287774))) (node (node (node (lf 11074117765) (lf 6641602564839673528336) (lf 11074117765) (lf 11074117765)) (node (lf 7046750217) (lf 15033172052) (lf 7046750217) (lf 7046750217)) (node (lf 57729259970569) (lf 17181868148) (lf 57729259970569) (lf 57729259970569)) (lf 16577781943)) (node (node (lf 95118293049477) (lf 105563317338136) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 118758397141030) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 140753058463824) (lf 53331750395921) (lf 53331750395921)) (lf 3391803)) (node (node (lf 83418980840614172431630340) (lf 7379508364282998194206) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543159) (lf 8560172030501967134728) (lf 4362543159) (lf 4362543159)) (lf 761941) (lf 3539321)) (node (node (lf 972878684850651272) (lf 105564793733166) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575607) (lf 118757322784790) (lf 12953575607) (lf 12953575607)) (lf 15638257831) (lf 918833285130903604))) (node (node (node (lf 11208351879) (lf 8264952072126085890064) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 882790748511567884) (lf 11745452171) (lf 11745452171)) (node (lf 8560262138234951729288) (lf 9003056033251550101540) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17248936127)) (node (node (lf 87420906365063) (lf 6420241642551826022428) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973740181) (lf 129752774836304) (lf 101716973740181) (lf 101716973740181)) (lf 12544308434414017740820) (lf 3211591)) (node (node (lf 47832447000599) (lf 7896125284738862252062) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 8781695088973470040072) (lf 106115288703129) (lf 106115288703129)) (lf 193520556818512) (lf 864770297789153296)) (node (node (lf 990895282651873420) (lf 7896071253637961613364) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 107763280150566) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906726059) (lf 13422362691))) (node (node (node (lf 684626317392527492) (lf 117657408552976) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062952877763674276) (lf 828747553519894548) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 1044953873154637880) (lf 42336231399437) (lf 42336231399437)) (lf 3547567)) (node (node (lf 1140973581) (lf 7896017197248293535772) (lf 1140973581) (lf 1140973581)) (node (lf 65424633258023) (lf 8559964864919107715080) (lf 65424633258023) (lf 65424633258023)) (lf 972895731106496662) (lf 3408215)) (node (node (lf 118208171532423) (lf 7084369473998944649260) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 91268994875406) (lf 1548443) (lf 1548443)) (lf 1925351) (lf 13087473688)) (node (node (lf 1351843) (lf 7896071254737473241142) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 108864805060676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1648378493627318318) (lf 1008923977362178134))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15033172035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557138469) (lf 1008906378532257846) (lf 3557138469) (lf 3557138469)) (node (lf 125907840344261) (lf 134153572876356) (lf 125907840344261) (lf 125907840344261)) (lf 16040911023)) (node (node (lf 900803498022609028) (lf 7084252369413516525592) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1433647) (lf 747682760361295894) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 972886384317087812) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3195149)) (node (node (lf 1140957193) (lf 864776895999770652) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 107761266884616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709622509721) (lf 3391835)) (node (node (lf 7896026205551489900690) (lf 864785692092792876) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466523) (lf 140751985033230) (lf 1466523) (lf 1466523)) (lf 1925315) (lf 864776894858919964))) (node (node (node (lf 4630585349) (lf 85771570872336) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1008916274136907848) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430036103) (lf 16376332404) (lf 14430036103) (lf 14430036103)) (lf 16443654372)) (node (node (lf 95117487743115) (lf 783709903683698712) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 16510050422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681671) (lf 1044943972181082182) (lf 16040681671) (lf 16040681671)) (lf 3522847)) (node (node (lf 12013723795) (lf 94568603549726) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 972868788104249352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810587) (lf 3342701)) (node (node (lf 101715094462601) (lf 8264952088618760306734) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 91269531746326) (lf 12953559197) (lf 12953559197)) (lf 16443547845) (lf 810742495423397932))) (node (node (node (lf 1543577607) (lf 94567664025616) (lf 1543577607) (lf 1543577607)) (node (lf 7046897701) (lf 747682759421771784) (lf 7046897701) (lf 7046897701)) (node (lf 110514274869385) (lf 7305739405685070168100) (lf 110514274869385) (lf 110514274869385)) (lf 7986815033)) (node (node (lf 7526974222789667537028) (lf 10201235480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 101165472284728) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632368042000) (lf 1099008065946943596) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3440961)) (node (node (lf 99516339658901) (lf 7527091324072197799966) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543157) (lf 972886380290555912) (lf 4362543157) (lf 4362543157)) (lf 15101305037) (lf 3416479)) (node (node (lf 1269907) (lf 963865983540953134) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 101166076067876) (lf 12819292319) (lf 12819292319)) (lf 16577781927) (lf 1008913531129298998))) (node (node (node (lf 1122313) (lf 8264961079325340647440) (lf 1122313) (lf 1122313)) (node (lf 3020201997) (lf 1062934733606715404) (lf 3020201997) (lf 3020201997)) (node (lf 1679563) (lf 1153022670817132582) (lf 1679563) (lf 1679563)) (lf 16510730430)) (node (node (lf 11745239183) (lf 774704903452196892) (lf 11745239183) (lf 11745239183)) (node (lf 101716973625493) (lf 17181638683) (lf 101716973625493) (lf 101716973625493)) (lf 12617996332616565440534) (lf 3391821)) (node (node (lf 118207768879251) (lf 123155906297886) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532881048) (lf 90169349013516) (lf 105565532881048) (lf 105565532881048)) (lf 140752589652184) (lf 1008885487811190800)) (node (node (lf 10551960982613777399830) (lf 109963242962996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 130853024677926) (lf 581699) (lf 581699)) (lf 7315497005) (lf 963882483530252364)))) (node (node (node (node (lf 1335429) (lf 6641512492847125954576) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 900825484228100160) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 918844288368394372) (lf 14497136710) (lf 918844288368394372) (lf 918844288368394372)) (lf 16443662547)) (node (node (lf 13624254603) (lf 6346391613663047041048) (lf 13624254603) (lf 13624254603)) (node (lf 7449468943) (lf 12349300792) (lf 7449468943) (lf 7449468943)) (node (lf 112713566560397) (lf 118760409792580) (lf 112713566560397) (lf 112713566560397)) (lf 3277077)) (node (node (lf 79724190736521) (lf 7527172387765978988572) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957911) (lf 127552476479496) (lf 101717107957911) (lf 101717107957911)) (lf 123159866687640) (lf 3318163)) (node (node (lf 1253401) (lf 7527172396562072010796) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 14496727060) (lf 4362575925) (lf 4362575925)) (lf 1876069) (lf 963856087936163868))) (node (node (node (lf 4630683653) (lf 6715326490739862650896) (lf 4630683653) (lf 4630683653)) (node (lf 2617548809) (lf 963882476215369804) (lf 2617548809) (lf 2617548809)) (node (lf 57729259987013) (lf 135255500439656) (lf 57729259987013) (lf 57729259987013)) (lf 2023543)) (node (node (lf 112711552835723) (lf 7084360455804573614104) (lf 112711552835723) (lf 112711552835723)) (node (lf 532527) (lf 882795697320525860) (lf 532527) (lf 532527)) (node (lf 15973564614) (lf 1098997069622706246) (lf 15973564614) (lf 15973564614)) (lf 3391797)) (node (node (lf 1220629) (lf 7379481342685233922078) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1153012773199069192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 120960373571738) (lf 3482023)) (node (node (lf 119307280490633) (lf 7896026214343152943150) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 14496743446) (lf 1564735) (lf 1564735)) (lf 7449944167) (lf 94563637682220))) (node (node (node (lf 2617434119) (lf 7527055287578597376016) (lf 2617434119) (lf 2617434119)) (node (lf 860169) (lf 118757658787848) (lf 860169) (lf 860169)) (node (lf 128107668906181) (lf 972886382169604132) (lf 128107668906181) (lf 128107668906181)) (lf 206716105719864)) (node (node (lf 7527046286980976582788) (lf 6420178592157042720796) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482805) (lf 107762542051396) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9003074085033454960744) (lf 14430134419) (lf 14430134419)) (lf 3178821)) (node (node (lf 810733705035423890) (lf 7527136360068471586846) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362543129) (lf 118756383260680) (lf 4362543129) (lf 4362543129)) (lf 6510338135) (lf 3539325)) (node (node (lf 10478164998020038606868) (lf 117659421818926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564831) (lf 127554355527716) (lf 1564831) (lf 1564831)) (lf 128108541542600) (lf 963875879145463872))) (node (node (node (lf 84122371432583) (lf 8265006115321614434320) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125925) (lf 747682759824424974) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 140751985229862) (lf 1663115) (lf 1663115)) (lf 3219847)) (node (node (lf 96217938911367) (lf 7527055294175667142684) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 78074452492296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119311441748119) (lf 3244369)) (node (node (lf 100615582834823) (lf 8264925065921484406828) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 135249326424076) (lf 516147) (lf 516147)) (lf 843811) (lf 900803493190197272)) (node (node (lf 87421510402190) (lf 963869282075836468) (lf 87421510402190) (lf 87421510402190)) (node (lf 1630403) (lf 12348686392) (lf 1630403) (lf 1630403)) (lf 130307833233612) (lf 13690830915)))) (node (node (node (node (lf 1597575) (lf 83572547584016) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 112163071557696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1769552) (lf 1630279) (lf 1630279)) (lf 16309182643)) (node (node (lf 1155085) (lf 7084261376612771282968) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 13288824902) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 140750642348100) (lf 130305886822541) (lf 130305886822541)) (lf 3375389)) (node (node (lf 9731948684) (lf 112160655638556) (lf 9731948684) (lf 9731948684)) (node (lf 101717107859607) (lf 17180983304) (lf 101717107859607) (lf 101717107859607)) (lf 761939) (lf 3473761)) (node (node (lf 31337759285257) (lf 1008900880974118956) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 17181081620) (lf 4094074925) (lf 4094074925)) (lf 6778560549) (lf 774706001822973982))) (node (node (node (lf 11074084997) (lf 8264852992934283558928) (lf 11074084997) (lf 11074084997)) (node (lf 860199) (lf 123158993305676) (lf 860199) (lf 860199)) (node (lf 57729259986953) (lf 17181802604) (lf 57729259986953) (lf 57729259986953)) (lf 16577880279)) (node (node (lf 95118293082253) (lf 100065759117336) (lf 95118293082253) (lf 95118293082253)) (node (lf 368657) (lf 1071946881670430756) (lf 368657) (lf 368657)) (node (lf 130855441318030) (lf 127557845188688) (lf 130855441318030) (lf 130855441318030)) (lf 3408183)) (node (node (lf 46731190542357) (lf 8264925058224903012382) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 7305793433487435923464) (lf 3825655861) (lf 3825655861)) (lf 794717) (lf 3424633)) (node (node (lf 972861642219094152) (lf 864786791604420654) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309039) (lf 9002749780780306956310) (lf 4228309039) (lf 4228309039)) (lf 16040927463) (lf 1008901980485607470))) (node (node (node (lf 11208302727) (lf 7084360451406527102992) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 738675560435449868) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258756) (lf 1153030367264423972) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 208914457788476)) (node (node (lf 87420906365067) (lf 711654508668895260) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337364) (lf 1071964473856475204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12544308438262509879364) (lf 3293509)) (node (node (lf 1237015) (lf 900806792530427934) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 140746615816200) (lf 106115288719541) (lf 106115288719541)) (lf 1585320401457348688) (lf 711647910458277904)) (node (node (lf 846763051944411276) (lf 100067638165556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197728441) (lf 135250937036836) (lf 141300197728441) (lf 141300197728441)) (lf 15638233288) (lf 918844280247222339))) (node (node (node (lf 110510650499205) (lf 112159850332176) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739076749) (lf 1071941932995690510) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162635) (lf 9002893914660080746552) (lf 59928820162635) (lf 59928820162635)) (lf 3416479)) (node (node (lf 6420178585566483398790) (lf 7084360458003596869660) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 7231799291609604079624) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 135804116164807) (lf 3473749)) (node (node (lf 118208171532435) (lf 7896017206044386557996) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 9003074034455920082956) (lf 1564861) (lf 1564861)) (lf 1990885) (lf 963853888912908312)) (node (node (lf 319523) (lf 123157382692916) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 134152767569976) (lf 46734412161093) (lf 46734412161093)) (lf 130307430383788) (lf 123158389325908)))) (node (node (node (node (lf 7158066364012550996100) (lf 6641530507245635469328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 8265105220901695832128) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503794375) (lf 16509747280) (lf 15503794375) (lf 15503794375)) (lf 958549)) (node (node (lf 42334217707533) (lf 7084324427007554584600) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260774) (lf 15570526312) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062962225558880396) (lf 9076843027138708570180) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3522845)) (node (node (lf 1543675923) (lf 6420241643651337650206) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 9002749773083725561864) (lf 135801968418967) (lf 135801968418967)) (lf 778267) (lf 3195235)) (node (node (lf 1261038683667218440) (lf 6715425586424339398702) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 499757) (lf 140747421122580) (lf 499757) (lf 499757)) (lf 15638241445) (lf 107212987596830))) (node (node (node (lf 13221601413) (lf 6715389541134645952528) (lf 13221601413) (lf 13221601413)) (node (lf 466981) (lf 123159664394326) (lf 466981) (lf 466981)) (node (lf 57729796874249) (lf 972868789983297572) (lf 57729796874249) (lf 57729796874249)) (lf 16577650871)) (node (node (lf 112710479093893) (lf 8265042148516679974936) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 1044926383417786406) (lf 3691421747) (lf 3691421747)) (node (lf 53331750363153) (lf 1099008059235991632) (lf 53331750363153) (lf 53331750363153)) (lf 3440955)) (node (node (lf 86321931657363) (lf 7527082316872943042590) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825655833) (lf 9002893888271801679880) (lf 3825655833) (lf 3825655833)) (lf 6241820701) (lf 3187075)) (node (node (lf 237595) (lf 900815588623450158) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 140747555340310) (lf 12953575599) (lf 12953575599)) (lf 16577847527) (lf 98961684193332))) (node (node (node (lf 13355835527) (lf 98965710602256) (lf 13355835527) (lf 13355835527)) (node (lf 15771984011) (lf 891797947766325260) (lf 15771984011) (lf 15771984011)) (node (lf 1044953874296258696) (lf 1153049058962374692) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16577847487)) (node (node (lf 96216999387271) (lf 6641602571436743295004) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322573477) (lf 134150821412944) (lf 134702322573477) (lf 134702322573477)) (lf 12544308438262509764628) (lf 3227975)) (node (node (lf 47830836371463) (lf 112160789856286) (lf 47830836371463) (lf 47830836371463)) (node (lf 105565532897460) (lf 9003056017858387312648) (lf 105565532897460) (lf 105565532897460)) (lf 193520556802128) (lf 918813493921603600)) (node (node (lf 8117414155484147122316) (lf 8265006135112823734324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922748) (lf 11140726822) (lf 140750441922748) (lf 140750441922748)) (lf 16040943787) (lf 13423370312))) (node (node (node (lf 7379382255801213173892) (lf 123154966773776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062944631225090188) (lf 1044920335634071572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 1098997068683182136) (lf 59928820162629) (lf 59928820162629)) (lf 3383707)) (node (node (lf 44531361898509) (lf 98966515908636) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258007) (lf 9002686722688942260232) (lf 65424633258007) (lf 65424633258007)) (lf 1108004270019068054) (lf 3424599)) (node (node (lf 118209782210711) (lf 7527091331768779194412) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 9530114062) (lf 1564851) (lf 1564851)) (lf 1990887) (lf 711654507528044572)) (node (node (lf 1368227) (lf 105565330604086) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 13153992772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 201218077802542) (lf 14362001443))))))
set_option maxRecDepth 524288 in
private def p24372 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc862da841a863b0c74190838a8e3f1d0438f85709c1707fc1134e098b761114703c59d0ba5381600c80cc9c070c641134d6d834a35b239fc6990d451b4639f86d09c0307540a94dff8b7a35e26fec3cf1b0937ee6a086dc89df13bc2974df98be216143134df78a2610742874ced87da33b26fac1a900aa020a196c5c500b210a2195c32b06fe0cb26f9c033021e376a6f8c59b0ba537be1e18d1e8d1b1cc43464ded801a00240c14deb8012061217cc45501090bd617c837905e9353e20e84fa9a7f019469f4b8f879a353a0c5cbf1032e2e3a0c3c18b002a061a123c2471bd62f3c1228bf29bd709241288bc6848f2c3c5828247160133d60fe803d041d18b61aa8351115d18ae23384b08bef18b42bb862a8beb00640568cf48aeb17dc2ba85f4812712d4257809301ed37a62d582169bcf022c06241f386fa0ddc0f94de581d6007a114c3c7079608a26f1c3c50649378609081849bbf04840a84ddd811603da6edc08b019134260e28d090a5d37660ff8dd78b8e08a26eac5470ac9374e1df8d569ba315946e7c525095d37361f6854708291b061ba86cd0d81372e1f685a70829372613e828504b2031a6a8c3cb1aa107760e181dc9b8f022c0634dc58402096400f4dc3877e0f62664c0e10231106e1f3841a881b0fb42064c81999219246404dc187da00e420a4dbf85820e2a63ec64518f936f6021814c9b7707fc2e1858c9b7304a427784d29b6f114c2e74db58b86015c1124db380a636426d8c6210c3e216a39fc7410d051b6e30886ea8d031b6c39f86809b5f095c14e4dad89ae36ae3a486f58e721bd26d4c3ed08a200e42094da7983e190c60e4d9d8b1a184c2974d958aaa19aa210c5a10bde108424b85f10cb63654316838906fa09ec1748745154e2a3c3238a9e8e8b16dc2e8449186a60d0c4ff44218b4217bc21084990cba17c4248820106f6095c13784671b3919de3a286771b4b1c4c2ac4da387260f4a39bc7490c9a19e633c87369b3f14dc3294d9d893a151c335862d0c4e0f641ab857f0446364e2e8858a88030f9420046118e7e1b6a2c5c58b048608dc5e244998a4e14b424e4491884219742d085ef0be21264248458b97c608ac5e744998b4209d41c5861105be18a2248c27b074a35a433544218b4217bc2f880bb01821244057849904e2364c32e865b038e189c2bf85890b16007c2e884211b37014c02c84b08843366c2108d9d1b3e016c2584d9f8a560e1c19785031b3d367602f829d1b391086210845a9b3701746cd4da18b6e173a6cfc1c515322a4c54f8a83087228ac4ac81611401367654c8a8d14d6041414588549b3701942584d9987ca164421c84009b2f2f8411b8c229b2b168424684931b27189c307c60f0a5d364612b809101ed363e6c7810b01fa2dfa6c7cb65020a2daa6c6c1210299033e1e786648197032c00580ce99df0f1c6774d8b8c7e198a6c4c1c1077205640f34d87873e179c32b46c98e321c6c3644d85838a07c26c1c5330aad36063348d7f878619921f1c4e902ab1bfc352414f829e00340aa43e183fa00dc2d482e90429021e1f1837707c102160438009010919be021840e8cdb001c337866c8d2b1ce434a4d7d879a199a6bdc59d081935e60ff8317044d0a46048829101ed35de2cd85d09aeb0b241c54d7385820c9a6b8c04302a135be00c81849adb04840c44d6b87da07f4022801e9a6f168c24984148e531cfc3944a7794ee14ba36bc5ab008a1042355c70f0dad1aa63a086a88247048c1c546758cea1aaa04ac1c901291a8669b86a09ad3151c6b3c467093919f6353855b0cfa1c726b2c019031935666ac86a09ac708a42e185c70ccd35862e382269abf07fc1144d5d824e060a34ec5490d39356e30580f5054535663a887109aaf095c1514d55895a30326a9cd3b0ab535460e280f503e534d60e18d349a9f182c3324d4d83fe17241144d4b874e0f7a6a4c3a507b91a2636987310d11351e51b8669142d34ce0e18d328e5b1b54347c72d0d1d351630686269a87151c24e46b38cfa1aca6a0c7410da134fe2e482268df71d4437d4d3d8d321c4a69dcce70e2534e637d8d378ea21d0a380c71b0e011bfe33c86fe9a6b152c699c3a703b934c61d28d1899b7152c66d4d2f8c420e6c32a4d2d8d621ce43a44d2b84ae0a7a694c5b90b9d175e611864917e117562ea85730bad349e33d874c9a4b025c2f28d189a47339c6894d21874a0f62689c3991a25347e1ae8cde854f0e141534d1d817e077268dc20104060e2a68cc2570501345e15d88729a2b190c611467f8cfe1ad41834d138a8a188432a4d11876233ca687ccfb07a5343636286998e8e1a62685c0ef03e5342609481f08d5f1d1c3574d0787e20fcc2974d058996136a681c4cb09d134061608cff84ae0ea41c54cfd837e15140e74cfb99ce1b1267cc3ab028e076a67bc67f0df613a267ac1dd03b20eac0a84cf3857e0c1a678c5450ca933be0e2816b03e133b62d384128d5b1cfc35646cb8cfa1b2a675c121003d33a60e281f299cf1d1c3a24ce58d86338e3a886a099c3025c1404cdf87460f6266ec3a904f9336e0e180c30d3b0eb40ee467b8cf61a7266cc5850afa07140f8816d02d619020edc1c303b5335e0df85390726073a66ac1c10aa20ed40f3455f88d2126a2aec55f0a2a1572669c5e3071214ba668c46d095d) (q (ReplayFast.packedGroup 6 0xa6a75cc59f0ba13ade01e811a880713542014c5380ba314a75ac03d04253a7e0208e9e9d67002410a4e01807638026bcc0611af10bb602085a905da0852758c6fd09c93abe01f840e9d5b110c2074eab8b56011420a4ea9877a347a290c4cb0a41177e2ef82009d4f048417381509d4b16ac02284129d4713b42974ea1895214ba74fc59f05ce085274ec597080134762cb8d1c9d3711a42f14e9985820ca274bc03f1ca53a562dd84451be13a4e2dd84498892174a748c31506c91a062e482248b6b16d402480230212106c340806c9cfb0b8473e4df588aa00dc6fa4e8f8b520852746c59f089a3a2e2dd85d29d1302ec24f4e8782ce04b2742c055034e020a741c03700ae39e2740c59f042539f6139820e9cf700dc13f4e798b7a167c739ce0b044a085414c82129cc716ac10a4e218b56084a6fdc039081d316601b820e98af051c1d5854b03b5129633583d50ccd127e24f8525094931562e480e704490a6e14d85c31abd0a1609082851bc1314e14d873096f70d6c1ec42e585ca2dea138c2710bba02321edc3bd07b515b601684810ad918462ac86bd0e2515b626086ed0dd63504308856c86430134190828f1c412f4e16082ee8e57171c11245ff8a5212ca172ce6317960b942ff8e7d009a10ac5e78bcd0366041473984c48bff0b940268e7b1cc639f45e3805708562f3c2d8864708362f5c5ec86df0b8e196c3958bd30bfe0a1c1124c4f8a5a12c2625cdfb06411d462be85ee85cb39ec7318c4b189e0fd42e58e791562115c3a881b31c8a31543218c5318ae12d411382e507ae0d9a3a8c5cb0ea131462ef808d811a0802627cc5918a211546274c598896113462c4e799cf2398a685cd0b0902313273fc4750e0939ee5e28e631cf639f622a8bcc9cf708dc5e746898b260224016826b01461a242004e7988962f3273bc3c119d139d62db8e6e9ce715542874d9988fe3662738cd99189b1b4c2604c4b989a112c6254c4d989e111c6264e6f8b321742736c3c9071539ae6da856299af1a6466b430f861e0622625c451189539a632d84b49ccf151c24d4d0b805a342a201c5950805398e73185111799399616082f09cc72f342ea81b3178e09345e74e61874e076a72fc3c103d93976161812c9cb70b1c09646ef8a960762369c6ef0da539665e28bc704762f3a72bc5a31c851b6e01c80590db5395602c87189ca716742094e51878e07b2727c46b0129358e558852e9a3b1204200456d8ada1002623c0550e411d463a88c469a23170421446db885215cc20944c58b62106c36d84c49a1712046cc4c7d8a5212c23a8c24d18a11d1e052801e8e8315240ec47399c921592398c5c304491cbe1e78ce8800f1a3c0034721830a06241e38ce88e37172421447198b7610a2387c5390ab110862ed84208e1b07fc6b145d78bae309a385c64318f9073e0df81ce83c707040f141e9838207a2104c54b1a3907d60fa820883a306fc0e841d3837e074a0e6c1bf03990ff61f283fc87ff0f941ff440587ca101210ec3331a21079e0e081e683cb07040f241f783ee0872366c3cb1a151ae636686b88d4f1b34353469f8d9a1a7a35fc71b0d7d1c2638d87188ce71c3c33946e98e5e1ba2371c72f0dc51ac639c86b08d7b1d1c35e46718e8e19c2373c7470dcd1c163a887048d6b1d4435a46ef8e621bba343c7410d0d15c639085708a431c3429047078e121482382c7050a411afe38585208d7b1c1c29043758d7e0dd2338c6bd06e9001e33880068ce719cc0034df98b4237e2726c5850be10c8602683209bd315242b242f983660be2196c3ef065908a60ff82289b7307f46f443f387e636e2337c3ed0cdd35ee1df8d209a6f0fb469b469d87da35ea148c05d052109860e1869c825b071c096420184020982112c1ff0449088e0ff822283af070c0eb41d9838607620efc1c303bd085e0fe8216842b07f410a421183fa0842109c1fd042508860ff8220881f0fb4207441587da1052214c3ef08510b3610182cc89a70fcc269420f83fa083a0f7c1c503dd07b60e281ec99e30e84678441187da1042191c061064538d62e28e349bff01846ff4d8b8792362a6a6c0651a991b5e1f686d69c97058c00f428581ae007a13fc27f06f60a12724c5250965391e00c80c49c1f112c1f784f1065936d629284b09a03168c7074299878a3402113c05703fe36d42e182930532089a722c0571c05089e113830d861a0e2a721c467094135862ed8cd0864707fc1918d609c8314a42814e3f83fe0c642e382229c7b119c25745f58a9617d2701c1ff1c051bce3a386f288070f942014dd780c207fc1918dd69c7716846a24d3f83fe34fa076c0ed003d34fe18b8d3e9c07171c7014e398c1635f271bc5471c6538d61f7806309f210a2719c4670a5d1cae398872a9c2b09ac2c984851c2938660d58e189c6306bc01a80829c5f039c04246bb8ea21aec1ba4e2d87520bda2f9c5990bb617ca168c2d109aa04f22b6c56d083510661f384189c5700d403f4e2983fe34fa713c1a3010538962cd874488270fb42094e238836388606a868d0dbd387e2cd8e1d8b721742703c5bd08a6381a70dc52909f5383e1f6803f1c1d386627a82e38636061a16ec2e305ba0e2a70bc467096538562ec85e89c2716742e841f183e23772708c5810b06007a707c4970821383624a848f0a5d) (ReplayFast.packedGroup 6 0xa042fe811b108517f6241824f15b5045612081148b6b04ec4c94115822a019c56e800f0b3e1d1208ac00f0b6e041c1358eb9022916ce2428688822b314c033837d07120a042968527094204545e584831085003e3d5800f00220df41c482810a5a0e0c29383870a56334c53b829f0b660904127824b0e4616d455b8ae90bfa2b2a391c3870a56295c5328a5b0bfb167c2de8e030bf916d6293852d0f5614ac6698389070629dc14f85b30482093c12585b509460a8c1be8281020e2b3c13580e710851aae39286ab080117f62c68f850c3116d60078011070e14ac022804314ae2acc5568a7b0b7a16747018f890b1a18646f88e9508562ac42da8bca8b670e241c18a77053e149c296852b19a61eac0078011070e16cc2fe83f51f22090c11f8a51149216f42ce8e030b1a186474a84ae8bfb16cc520826b06fa0e24140838314ee0a8c29685270946292c24280e7149a210a2d9c389070629dc15180e70f5600e455285b31f22090c11f8ad3158a0be456845b387120e0c53b87ab006e299c293852d0072128c01a829f050e00841be82810b66295c242884302162f2a2d9c23f159e16ca2f4ca6905ee135416989748b67164c2ec81c311ca17a439187250e4e1ca435586750bfa10140fa85ad0b6604ec7058a7d06322a02526ca41021629327c8cf91008a00e45224f91949600dc5574f8f821a041c5304f8d862e37b27c4c1c7038a063c0cb8191155a2a1418b818294ef29dc5458f8914ee2b741208243044a16f45284f8b8aa239027c4ca550a4e14b43d5803909460df41c4828114ee299c01c8f89156a2aba7c4c039048608ac4ca848515a62ae4561c5bd044929de293852d0392071c6b584a30f5600dc1be8389050229dc520823514b208942de824f14c929de1358a77156b12144ca4a77949608d455c82250b7a093c5694a6794ee3e245334a7784ce09ac55a4a6f94de0a3c1458ac294df14b4293852b14de0a3453b4ac187de12c255dc1c703923e323d5cac106fa0e241408f8b0a5a149c25087ab14b208ac11b8a571d0229923d5c1c7039209ac3d58acf090635ac55d822b17953e3610981fd0af2007a3d6c3b507a51eae0e381c90f561eb400f4acf959e120c23f8a5c959f29842428ace95bb2b741158241148d2b76555823514892b5656a8243046e2aaa56acab304562afa560c37d07120a047c581c703922b0456a801f03fa08ac55a4ad586fa0e241408a670a5a149c1f684a315aa3e3456e8ab49f1b15e41094f8b8a5a071c29381c903fe007c1f6857909463e2c5338f8d04262ad27c6c3ed15aa2b7613387ad09022b727c5c5270a5a0fb42518f8b0a4e14b41f684a304d21eb47c68a5d08fe29827c6c3ed1f193e2e2bc83ed1f1609ac3d68f8d890a120c5674f8b8426295a7c4c26914ad3e1e0ad81e49f0b0ba41084f83814207427c0c5391de53dfe0bb817d003d126e1f683f109353df61e3817f1b093dee1e3816b03d93de60b681ee9eef05b46c24f75878e05ec0f64f738a7232427b8c53919223dbe69e85589c8307a46accd590ab1329e72084b699230e7404d81d096a332445a88431194d3db606881169ed73a8c25842a58c160a86152838105413d261d58f489b0f14d46a98d869e9b18fc7a64f698b3e085a7b3c3cd0cc93b3e7678f369ecb339c7744f638a9233e27b0c0b903b13d4e1e186691ea53d7e2e382229ebb025c0eb4f5b8a6e34ba7acc4cf02593d5e213862a9eab148c27f4f178a920e9c0ed83c30cd23c5c1ee4f5387460d741ee4f5180ba08827a7ce2909693cd679a87489e9b05cc1944f4b8d620b5216cc397040e0d2c16c4f49828e075a7a3c5a504253bee0978efa9e8b0efc68f4edd873a3b74312869f0e9e3cea7a1c6690ad134b669682d483a73cec69381d29e830afc19b82d49e7f0e9c1ee4f3d817234d279dc5e70a82196279cc5411b0d0dce233849a84cb0dcc13282d49e6f187c32646b38d661cf279ac6f509b53ca62378f289bc7087c6f14b7b877a2dea799c74f1dd13cc63108f149e5f0eb405b81d7027e05140378dc51e113cae0598f2a9e5b095c073860b079a0a8a795c0a7003d3ca606d80949e4f0b04179447588ea135a792c5a308253c8e35986f89e430afc78fc6251e053c7629e864d1d9e195278dc0bb02353c662a4826103b600ec055813f003d3c5e0d885669e2b0afc781c39b1e053c4e1118d4d0c0a12d2788c5c304453c2e1d68f0a9e1f1a7c37c4f0d99ce1952785c5491da13c2605b81d7050209ec0a28f049e0f09ec782c5a504293c0e16b86b10e921952780c3a10a8a179432b4eff828e0bca77ec3a51dc93bee30d82f29df3141c2b34ef78a0e15924f2c61f0c42279277ac53d1a5d3b661e58ed89de704d40e74ef199ce34ba777c2f7070a09f2776c3c30cd20f7a775c53d0c3e1952774c61f19e13b9e37a84d69dcb0efc1ef4ee3877e0a8a770c5491cc13b7e15f86ba9dbb0e5c29d80a11db704ec0e94ed981c633a276bc6691dab0f0c6a54ecf8cf21d220cccecf03313b4e3a486790ca112263a586e909113b4605b81dc9d9f1a643494ecd8b4609ec765c25b0bdd18a62d086290b0a17ba764c3bd06ae337a763c041041d3b1649380a111b53b0e2cf82109d8315246994ebf8a92077275ec3bd06b60f7275dc037042539562268e5499d7016c675429b80ba))) (q (q (ReplayFast.packedGroup 6 0x4ec09c8808814707f401e801e8093168c01f84970829008e5518675014611f43c082e5001e019433a80a30f020b94007847d00ba028c29684b70bb619d41c3852b08fa170c3b08d79049e090456c8a7515122acc1f3804902021694172800f14ca005c0048023011236ec10a821305ce0ba41318a7f0c32064408f8e3f050e0354345868d0d0e19b436f8685022a15bc2fc806d08e62b4c21586d68ec3093c53146758a5a19d473742e5807a0b92376c7610dda2942051c0a314851e065458249153d1d863b08abf045e2aca3b0c23d04922aaa376ca470462291236cc5a3081905ce0b981b88be7068c03e42e58b4a09dc10940a38db22a3402b82e5001e028c2f946d985ca08cc54742e585ca06cc54e456d821e003a172c52d05ca15b4029805700b2015454382370dd915b617281c7038a003c01980830db2028c3b08a83030a060c18d856c8ec32b546bc8a8504862a22051c27701451bb65448e75096d15b6295844d08aa13ea172c2e5001200cc0074021838e072401042e58ec21bb40ab852b010601f4007810f0ada2b54226845509fa2af411582e48adb14b40e381c903fe15b23b0c52d1b351bb629685a5042609dc6cd800e8d1320f405088588d030e241be81c30392031c065803d04f917e6218841a8b7b16ec2e845b5821229522d8c5450742195a293cce507a513160328680898310cc26244a3953e08dc546447d846a093c55f4007800e04f21ffc47d0e0902660078a5501fa041c5358053148500862bc857b003d003e007802107fe026473a8ada8133026426083ff094609345638e0307c22b843218ade8947128c1ffc099098207fc4c785b50d120ffc219843915990ffe34485b5098200842e18225050e295408585f9013207fc4c782190a4e2b341ff85b1009a2922293c1c9038e13040ff85bd003e00846298a55021614b42938099131e127424081170ec116f62da800f098202640ff898f004239d452a810b1a1616f2344c5b5098202640ff81c703920fbc00f803704862a2a2dec0370d1116d600784c10a5a149c04c81ff131e12740108e7518a629541c481c706fa07245698481189e0fbc00f8037006a09ec5598a7f04ce165c2da8ae48adb2b0400f40218b7a026426081ff038e07240108adb11420fbc00f80370947090c5e54021813213040ff852d038e072401080370ad9008604c84c10b7a0084296852703fe263c24e838906fa0e0c13d88a10d020a8c376868901ce128a344cad304862aba2b6c01f07de12ba010c2630146008434440a3806e2aea010c1ff131e15b4010843914ca099c559402183fe263c2b681c70392028c3c083ef003e0084376810b04ce12047388ab28ddb295c1218a648b7b14b404c84c1001e16642de86ed095d1a265308267179515b62b68a5c800b120400245f3951608fc54744c18132003c26085f311422b542cc86890ddb11342e945f38be613043ec87d50dd91e0629685270a56297c1338d628ddb14b4293852b095a358c1218ad88be70df41c484c104f6003c3768a6f0be61e041218a7505162afa3c0caab051629b22f9c52d0be6126470484b08ddb1bb41c18389053a1f641be84c104f6070c48787a50f02099c0508ab10f6a12647048ad4921f0264487898f838e07241f68039003d243e1c4837d098209ec007852d0a4e127456a85f309651bb626086ec8fb3105c26088a115aa1f56007837d0712130413d80990b321a242f98db709311bb652c822b14ad15b61338aae89832a640e481c71ad614b4293849d03fa026401b801f098229540e481c703fa00dc00f8d6b1526120421687d9151a08dc54f8455153913061f78a968147105c4504005885a00b4260856d0dda001434380a28da316646d040999482293c04c86d1001d0ffe56b83ff14e11b462968e75095d0ffe6298ab8826316f42e840998a5a071c0e18527039207145328a5115b62b640118f8f086a0f9c0248a670da2099c55981fd1ad6127422d8ad3121e1f543ec8099003e010453f81310d0601b411a824b031e064455f8a5b159104c66a0866d02620ffa368ca6514a22b6c56c8f8f14ce012421a80230a5a071c0e185270392090455981fd1ad6127422d8ad3121e263c3ec801f0082082c53f89e3026a04ec03686d107fd299e0e381c909022b4c6b582411565293e5208a9f001e166452785c90ba1293e5348a67001e16647498a4e94d3003c5338599046a3a4c55e4a679482294411a8abe94c7092c5644a5b9f1a2a22529c85510e229361558846949715f42e74a498112388a520c24f1485264e17485f6914314b42574321811203f419047ab838e070c020814c8e4f176c6dd4725838e071427981848e47082c13d46d9838e072470846898a5a19d62db85e98b7612ba251c10b0902210a007c00f1545045604480fd0145003e1be838905021eac0078115148617a401c8a930a4e14b401c84a304d62ad22dac0370b6a01dc22a884315aa03f40858c5314e516d62da898f006e070c472802115aa314c34488a1026a04dc20286d90cea17340fa8ab28d1301d46c788428b6b00dc01a85b50b6e37c22dac1c311ca0df41c382f70b6a25ca2f4ca41007200dc01a8a6714ae090c53285b70bd2298c22a8df08bd3294c52b8a5d06fa0e1c2f445fd989a100208aca550a5a149c2508115020e09ac033837d0712) (ReplayFast.packedGroup 6 0x3bee26580898aa602226aec53f1ab937b60b481ee9bc7107427e4d918a7e0e4c6aec137039d2f6e1188bda8c131824705829c955b05bc6f142df870a0b7c13e42db85762ab20f8c3a905b607c267ec1371a0931961e083dc974b0e843364b45849e08d46324b2384662c8a08ac11507862a32590c47b09ad1c361d08cfc822b045430581150e1a2b3e3358f6691532d8c1218b208e1b045438683571152095c309c60b1c72171c3094abd885e2d12454cefb02291ee6597823716c51c366bd8114870f0b041924115959e0454546835d06ae2a2c11080610e1a357208ac1151519080e1d08abc83e309bc1c54115959e0d5c1ae8115070e080c0f882b1136222a449b8159174e08ac5d241f180aa0ac40f888a884070e1c1d4835706ba0b6c10182b1136222a449b806902b22a0c57a838b00a609b46c7420380aa0ac4454820300d2290a1c3c3a906ae0d7407c87b9070e37b413d8d911b1d37b607c8f8d1abb0ac44d888a9126e01a40ac8af4870f0ea41ae83570f7203e410582db00fa0ac44d888a9126e0e1c10147b981f235746f6818300fa071c15888a9040607c60348b0304562c0208ac1150333361402d8ce8822b071456787b907520d7407c811503323e3c68d838b1b8a050c0eb81f104b23e3c07c83a911e61ee41588f7f1152143c0348b0c9f1f0ea40a580bd03ad23ce03e8f8d006a075a0cccd85159e0d741988157056222a44798069033204dc4e44203915201a41c5826d15da042c5854115959e0ea4101838505860b6c13e811504f507c60e281f103d904563dc8ce9011604523dcc2b10f71045600f8f8f0ae615f408a4f8f9cde162a7c6c03300f93e2602a81829f0f1d142e88f858b72199a7c1cd911bba0a027a6c41d095d3cbe1c2827a959f0ea45678f2e9e772bbc0868b7e9e6700cc03f4f2f87b2288a78ecf111ebe199a128c3a119fa1a7c799424580a6020411cc00b01ed08b6116824504722f12116cb03045a2c0211dc251047608e4587425197c609445814f198b7219042bb85d083330e840cc8cfc9c0336147008ce89e270ea4105814b05dd3bfe02a81889df7182c6954ef387860f72768c05b1b213a7637986929d3700340c44acf87a22b3a74ac6b50d21292e2cc8a4b0bdd0c1e0ac83069d2715042418656994f01846534e7d818639c62a58e429caf31f427e4e5187620cec1e94abd99fa33c40978abc9c970f3c3864e23858604841774e21870a0bda708c3950ca9381631f86668c0f181c6be4e0182c603c255ccab909f9379620e84589bb718bc71c4dbb872619b26dcc1ab1b0936de20e84b49b4305c421185009b37080c5604d6b82da22826b1cd270d0d2b163058ac49a3b096c1c54cd382d2392a640c053010131fe0788ce8957f030c55f4c558c36297a078c0f11bc9313e1dd81e8989b339c32b40ed81e603b2574c1c7058633fa564c66b0d1903be0778ac895cb187c78e4a7381a60eec5394ae19ea23c4a56fcd2719e12b766ee80091bb518e652f82ef041a189c2bf8639064e0ca4112c06104492b6e693868a95b3189c1794ad78286052c00f44f78386119c2a584f7095d2b561da83530a4e1d82567c7a5159d2b4e7bf8d848e1b1c3402e8ce895a30f243334acf85662742566c0970d0d2b2e1c2837b05e12b26074801e958f050400f4619858a1862562c3cd01ea355a560c2c3003d2afe2a581de957b186c17b4a7d8c7a29f255dc143003d2ae629484ae8c270a7c55882a288d311a4235820089ef35f429785c50c2613dc3204ab7807e118255ac03d1d012ace02e8e02956301747054aaf83ba076c01d8dda955b0ac44dd4aab858a0e2a552c16103c52a5e2bb85730c810a0e14182f68e53083413f45fb8e5217ea547c01903112a3615d8a229517015c1104a8981220802543c2db07152a161e7866695030b9c13f4a7f8c0e163253ec6390b1929ee12d8e9a94ef0ec46874a758d960f4a539c55303d129c61da81e894df05640f14a6d878e0e2a535c1610aa6079a38fc54519210a0e1c282828c3b187438f4a698756076a533c41d0a0129963da8f2e898304142604265872e09922fac00b0be91f6623387d894c7153c6814a4d85662932530c3c91e9916ce2a98f8681fb03f42d94a5f87563bfa52ec3991de5296e0328c54805700ac68e430f824e0c3a520c39d14811a1e1d0868694b3151c7214a5780623a72392c0630e49100e017840294ab0e7c79d4a51875a3b42527c03d1cf9190e64086430c8e31fa104c1c304111b360e286cc842f169410b4a49808a388238dc0650e35291e0228db8948b0f047bb4a418a863e0a4f1c5390732156469e8f80931f0e842a2869919ce073c77d8cf0921f14f409b83a1039d19b62a1866c91430f2c07a81ec9013171427b84288fb3395c24e47d5875a3c623dac0b71e911e963358b8e8f03153c38743e382fe3942044c3e303cd00a61c0837704f9001e0448029000d1d862a9815b03cd1b7e0728ce88d1b0f3c331468b872a3baa343c54503a11a160218f248ceb152c0ee466d813a0742249c5350ab5085e01e8277042d0c2e24684930a5d0c26185836f061108a61148d848bf300ec0ea8e051c0115be2d28275042515b602a812103460622051c1c70392028a23ec0530ad90e1e0ac8a82850f043c25841158bde03042f840d581aa203c09b881e81ab)) (q (ReplayFast.packedGroup 6 0x177e1c785de9e6b153c2ac4eb39dea189479a4223844608842b98eb28983154c7c9404d809a13022fac1c30be92a961dc8aa487130e647c0437d8712008c2f2837d05013c261d68f08850b016c1424b3187262cc2635c243045631aa82bc0e502312cee59d843916b141561cf86549a1b0e740e84c63802600240664b319a1a07420f2c14103c92c8e5918c63046a2cc2591c24b1645414e06990309a4f349c79c5051876a1d8279dc0611bc133864c78687070a33826d1c3b51b45313e79c88408bc7034c62740c580260024062410182023cea12fc25f0bc5413e2b98428a09b0e740e7504b86fe0ddc1785049890a2daa0a6c12502992c9611582411649411e755845aa08b10f46474a6d838a29b2821cad703b53aee4c787129d0f0e4c0e841e5899e079246ece8711c60acc46e4e8785720ab44764b7384d2099c5b94e358b36167c1784843908621aa6ebc39f1a761952141c04505050b7e1d482de987f14e429988248bfb11fc2c985fc964f0eac6cd82f305e207f456b4b1b987e2c9c1158b1a987f090411a8c3e978f055c82045c787764102114c5c71bae08a2577c0b5003d0b0e2d28eba83cb0b0c74341058aa235640f241018202041458540f780ba2bba005c00b001203da582ca85079e38d46c2422d845a2c141208bc69ddf0ddc3334ac780762b1a5bfc68b13852d966528cb7086e2d3a577cae10e562b42576c3a91ddd04261bf837705ed03fe2a88d5281f7042407f8b6b01f62c2a07fc0ff02062bb2084cb7f16ca042457750418aa235640f34a8794fa199a170c2e1150d39b61608e6ca07f05240a080f085070ea401f8043050540e681c8b6b020e2c2a81cc10b021a2bb2710c4290afe134a6e4c59f0b36372413f827d0076388268dc2c3028204b21c3c05b00ba0e1a421c84f0556210a5f3c5371c212b061d581c3051f346c560838a85170a3c1458be692d72b644b55025876a40e24b5d02512d60adc4264ad985762b6281ec57f0ae6189a81dc5cd0ca120ae41582bb207520ae41582af106140ee158892c8ceb02e433a5039872a0f4a817c925205e40de34583951a1d247e6738f38905340dc48f82b3105140de15582b9105540d61d581c30b0a2a24555503387620c12818c3bb1f1540be19e89209c8315441da8e40896f14a425b502d85e618342d4502b8e12157256cc2af056a20ea2d4c5a915b140a62a784e4a04f0e7c4b54a8f80262a3a812c2b105522102531cd3914c5408e072872ea0430ddc331501f87761d827f1cb8f13a20f0c1548fe31339407614080411e09406e1de83dea033056c7d48760a00f0b6c43f4ed587821b7a38fccf51d8e075a16dc71f171e3b5416d4ef38686067a4f8c62113e10a46148831c84730e9c779407f80a608e403f4183a00e060a80bc0bd202b05140eb501386c22fea808c31b06c11c7e38f8a8ca01f069c6c2471f9fe21c7a806cfc11dfd402e01b807ca01314246f150078032005407b4d9d9a0e3672802c4ad08ad400e30a82cc9db70e6429f8eda9ffb152c0a28ffc957f0eb455f5001878236127ffc207133908760ab821c9ffb02fc0ec4ffb872a195a144c289060537b60788ded003d3fe62fb8c3c9fef04e46824307857e0cd418346598736196216bc33505ad3efe7df899c98ff070c68d854b0412119c6848c7e9faf0e647eb4ff5825214ba205c40b093d3fce31a864c9fe30f0c7f14edf876e3b7a7e7c3b7057e1b063608fce9fdf3f4434349f18c3e27c27f6c617099e0b327f5c6250a7a04e47814fe9883a117a7f3cfcd1a4e3bd25c5c14f026e2e2a7f2c033018d3f8e1d283de9f8b15147e24fe18c7e38e27a5c15b03350dd67a583749c0b0f2470249978276188c16b471f923a1c7c08a89791a261d3433d8fcd132d2aee55d869a9faf348c36285df868e0f4a14ac2950bbd1c7e38f869f0e9e344c7eb4fdf84fa3f7601e8fdb8b3e08527ecc69f0e9e34ba7ebc11513ed3f562cf827e9fa7179424f4fd18d3e3f3e3a78d129f8b3f146894fcd873214fc09d81ce9e3f151409d8f1e9f970ec41e94d258742151434c8ce71a4929ae1dc8a6a9f93188456f4d258d0e349432b4fc78d32073a731c0451cc53f163a6867b14b93f06006801500f93a6e140827d17e700f47474bdb97b62fca177c03d00760bba6adc3cb1ab503267e08e9b01913f0e004814c9f83004c00480c89d6b0eac75a4a7f94fe00dc1774fad8856295a75ac1471d6a3d2208ac1151f59337e1e68cde89ef182c27b4fbf8bce28da7dec4670c1612ca7ddc25d015a393a7dcc59f0b360bd27a7c41d1cad1cf67a782a08afb16142be86408d731ae439e4fb78b8e190253fc2ef0b52084a301c60314fd3ed62be85f09f6705ec0ba801e9f6318247d7c06105393eb615b899c8c1318241514b01961e2c0c1188b008bbf02442ef4c918d3232427d5c4cf0a5d31fe6838c7e9f531a9455dc69503351fb61d581c30a96315c10485f5157629a23f4c7e90fda007a75ac5a91d6a0bba7d3c7431dd53e962878bae8b530bbc2d482f294db0b045364fa3873e3baa7d0c53d0ca53e7e2f38c368307016c0c14f9d86aa01a40d04de7807e379a7cdccfb19e13e6609b82509f2f0d540cf4f9587860f627c9c635099605842744adf95be1c7a5a2c3c11a3d08ee11d8b4516093e162db8f849a1b34341e94f918c6a) (ReplayFast.packedGroup 6 0x346612b8d5701470a7468c80a304f542961a99062a1470ed4850c353206d427e33483c30cc542763e4866913fe14f43128ef5068e1d243a786f50d9640944a583cf1b0a06647bb816314163414097813b120a1f543a089850e8e0ae4434509b99d200446c25099876a3ea67d481e6a12f0d4c1ca8794a12b18841a390588ef314fc09d8778a127056c77d46a58dea1a92848c6050c02163213ac26f04ea0e2a847c07900e6007a846c08b00760042845cce906ee0772844cc1f170a040c58a470d8a661562003c70d000e1a1a684c3cf1a11102620480bf0939421e1ca8eeb19f6161a842c4cb0a9e139a821c16502de2bba675c46d0c0212ca320ce6d0c8100460088cea950f00445434ad380222b4a81fc01120852c9e0088b269b3700446cd4fb3802240fa147c011051d2b060088ac0958f00445634ad780222b5a7bfc0111f6537b60088dec99a7004466946038022180a3f6c0110fd938060088e0081db004407640f1802203c2077c01101dd29f60088a7c8e4f004439347d580221f52795c0111efd39e60088f2a94cb0044532428580220a126e2c0111b891636008858c803f004400f4041808239e2841c4cb1d6714f475950818e560ca4110507f92f6179c4f6507d8b3217ba83cc039082541ce02b8e30a0930494684837703b518f6233860b1afa13dc70b84af0c7a18fc0798428a0570d143ca4fd3826e0732342c4a10d0a359a0e9c00f04f902861d080a103a52bbe00880a915dd1d1e00880b10e8d028e00885a50e4d003e00880a3001d37ae0068dea980b301426a8c3296072c0c587823517c52c0e12782371605138e2718c0e9ec30e4c7134f0381c63dea66bccd70e253bc61c7834507a519961e486649ac70ef46b14e5986ae35ca728c3c30ccd34ae1df8d2a9b5f02dc13d4d6386ae3a622b3c56717b13246648871297b7396411f8bda9a4f14dc6a98d2e9a0f039c1504677873e14dc33b86568b270e9c5bd402d8b2600b259bc433087e2cda592cb251795339629e84cb02723aca622c1af03b5301e1ad8d7a87b70e8c1ed4beb98be08dc6224b398af20e2255ec21504f92a4e04b811687db120423f8b6c802300440e183ed1a0d200e3358c208ffb0e9477647fb97fe412460d47f780f604623f8c39d04d607423f4c3a707b11e568288ce50f59004600887948fcf10dc59c47178dd21c5a364c6c907a51f8e29b8f348fbf143c61547c79de21c4a3e1d02b0e991e7e29f877d8c4634123bccfcd1e1e136a3b9c3470c420e546978f030e9e0dbc53a476999f61eb21edc35707b51d961e78f768ce3152c7b04627980630442188b0e8b13310c11a8b1e8b0f0e54728458185820d5c1de83248af334f42ae42f185ee06c41784567962e08bc5f5449b8e2612666738ef4890b0efc6d743f18a92159a1f6c0110b0e15e42c483ed0f2a1fec2a585ef0fe2189c30f8c07186611fc60e43ef879633a2008c3ed090a2ffc008848507e20fbc2178c1887df12141f78c0c890b004424283ef07da12645fe84331805126621684391821121600883f1885616042bc85ce87bf10f455e42f59a4e290200bc1f903f619c2008c3df05ea1fdc00b801104a21fdc2bc858909aa189c60e42f580220fc454c82f518410fc60088c1687bf00442ae83f107be0fb47e943f1802e0fc4389869919ce1a1c24285b087e300442ae43df8022157400b87131ac61f8a00bc011002d0076097870c802f0fb45ff40118fbe005c008907d07da00743fb8c0b15260bd62b08d06803b15e42c4862707da187c6034011a0fa15141f783f1002212f483b87130ab200742a8850905ea1e7c3b280e509610bd67cc877c80230bd4389873500221fea17ac3ed0d32339c83c401b87460f7a00bc7fb20e61f7c6b187130e6a00462bc85890c4e126c83e83a107da3bac7cc874d0cf61a1c04b801b09320044284877c80230944097861f1fce15141f7801700220fb400e87690f861ff422d85cb0ca2192c198862f0c6a0bd43e38e79079235ca00ec8030ab1006e00e80170022006c3f487730f0214243f3449ba0fa142c24d8f990ee51da67f38f990ed201ec3bc507d87da0fbc22b85810af2174224dc54709351da63b481150f8541ee2418c04a0f31a1c67885b1012e179424f861f0fc5200e2a78802a0ef0e8483ac69919ce3a4c3435073890211fc2ee4d638d32339c38684d519e1126e1f883ed0936127455bc5e5012e17766b185b0880b1354202431380662ada186c3130619176e2ed85dd05453bfe0d38efea0e32f341208b0c945b1734516506f889e3a92687c3a11a1e16c2836c28d139541ae0d980828be701542f94ea780823a9a834c69f1749419e2f3887688370e9c0eb4001885a11fc2c9841b00021002832c847056a21c25e2cb01049208f45e25063826e2aec6ae50618a8e15a2543c3c5150d389e19e8fca9c2b04dc3868d3d0f012fce1748bf28d57015401a8e26805b121401686ab1c2900c601881f49fff3ffc4fb4a259332179c5194873944a21cc25c8876944b12fc25e8a249f8700547e1505f817609fa569c3c115a541760ac83b920813f4e389869919ce1a1c2d880971fa5416e708864507a5416639b8e109b07187c2a084cb0a9e360c38887130de6339c26b86550ca60db423d87049f270e945bd473b87a61b242ae47018e021cea7c0c605095d)))) (q (q (ReplayFast.packedGroup 6 0x39cc2b7826f049a17245fc8c1303e20c341908a8b052e2e12016c003185e2a9c12782370486093458a8be917ae2fe401b856f044d00060018c2f0b5e302412782370486093458a8be917ae2fe40008b6f01fa00b452b8b848003011c5538a4f044e30e40008c13089630a2000cc1f000630bc2d780011811011e0238b1500db000c2fd4047800a2fa402b8003185e30a412185d9006e2f5a020c2c71eb100ae01a86ab003e049427f4005800608dc617400380062fa4703800500562c542d78c090b3e00dc7468c13185211540238b95008206cc1f080830ba630ec02985b708062e146258c388083000c0208be8808f000c5f48e9f008308cc5fc4005885600145eb859f00823a2c60940418b5e0ff2015c0031b31001630e800380062c5460f802b000a40aa015cc1f021a2c52002c003162a37fc5d980470b5e302421d800500822e54017806d0d0635042018c3b00562dbc5f9824117ad00ae2d78c090056264c5eb400580062c540208b95032e06445fc8dff1765000e5538e8317ae10040028117047e000c5fc400588022dbc5538e8317ae015c5618c1f04ce16bc604810b000a304c2268e2f185206cc17644018066015c614845520d62a9c7418bd705db08fc5fc404180822c542cb8c288083307c2d78c09154e019c013843b207e2ecc023824117ae3a7c02082ed17f2017461d81952112165403686831a82100423f8481186a0b945b7503f9bfe40ae1258bf89c0f08ac5eb461d84562fa22ecc24d0bb116be2d78bd70b5618746d48c288c3b187458a4d99846a2fa252bcc53187116be2d78243185d1b3e1218bd68c3b16bc2fdc24f185d16be2d78bd720de30a22ecd06b17f116be1158be91c0e090458a45918072111c02c808087fb30242168c1e80070be4614400188fe17642d784390b220f942fd80011b32295c1fe86dd000600bc5eb861d172a0bb461d45fb8bb217ec3674e8f8a6e188439b8d2e85d30ba47475021801a00240c44d75838e39e41be4d199aea3462784c7b51e1110262a58408978b0ee45e24fd3871e40aa753c53f1fa502862a180a08f3f04ec3cf4405805e10121efc43907bd17ce01a85f29cb30ef472c459788aa41ca0d2c1a51d4d00c62cb8030920b03a44824a7b8bd629ea064ca8f0191184e1e686129ff30eac81f430787720c1a7f5d0ab0cc53f666c290af0e5d1b2636485589b5f3f643434a75866229d25c1c3ad1b5d2df61458b83051a2df27d2c22b048631d27cdc3cd0715299e2828a669f2314142b24ef18a7a187c82c4d938a6e1da61ca83470ed234ba5b3c53717ce0a8e69d8f3484d30a8c5b6826b04d22d9a5e8cbd106de3faa5f1c2bf1fd52f3e7cd83d2978b05847c845898aa2160e29b85588af7056483141ff978a16220fec5830af607fc0fe8d92978b09041158b2c96032f145808be3045e2f3a5e8cef519f63bc231ec55302b64262164c63d0a163752151c26b04ce2f42051c3c504ae0a8c0e183ad07160b1c16480a3015602f400f4727a0ce211a14ec2a30e4e0a72772ce291a55031e0098009018d375e20e862a99e7058419b8635077233ca293c52703cd356600980091ab108e629e86bc81d303a44d98239055e27fa074c23901d21e926e9c15b20811f2607281ee83db0f2c07181ec892712f424946cd8796426a074c6cd07e203a445b8f6313ae427450440e981d228220f1c15703c51b36504823913fe1a2c3a486f50c3e14f42a480e9116e3d8c28389d714164254682862f025e076c84e902081d308e44ff868b0e9e1b2c1ca8dd310d215243e48353206e1eb415983af06de252c15c89b319d23fac4c286cd01d2275c1d6903e9ba708e44ff8f0b130a374c45b8a092146252c76c82ab1365374e5048f6313ae152484e85689ab3334c06e81ee8beb11d43824239847228242fa894b1e2e28342a885330c3e35642ac8dd7130908e62fa894b047214c42a4854b141a281450485510e1a1c4c6738f39130a356650685f512961544386871319ce3bd44eb871119c6187c7758d9f06d20f0c2f28f8b01a2356443485e3136636763058dd29ab30e9c05b81d715021fa211cc5f5129608e450685511ab221a479e8a51140a261448fc535123e15626acc5f5129622dc11c8d591416061c0ad8fa49ab308e45068d331ab212f425f8a051402119c0618f4d130a182c15689b29ab322dc11c8a0d074e076c097855d0e2a1a547ce42398cd208e46ac88b706ba28244eb86231ff135661d38d591dda28326accc2103861f246ac8869097a28142a58467078635fc3028b8f0cc618044d98d9d055a1f6406189849ab317d44a585511e7a281429a84b9140235642fa894b074e3b944d983bb1e7a281429a855103d21d840688a0b083a36d45288559130a247e48f87128beb17d485850af81ae00422faca090f9242a450685f50e26339c77a89d70a660f0430f872f20aa06646c289850fda3e3c50284bd1b06282c0bb80f0a1530e9c2a48ebf2152076a2faca09215e0e9c3e490b3140a08242fa8ad3141642d62a7870ca1673b5443484bd0ab942be5228a09141642bc2a787130e1942c676a8868a15f339c50483c10f923bd44eb8c571e9228146748d851e72022c4c28f8f19a542b631184daa15718ec31b858ca15340048468e76a14f15442f14d57878231fa352cd050d4a1d82051c2570145) (q (ReplayFast.packedGroup 6 0x179c24546f98df20f9c1f5854f09ce1bfc38a85828df31b8c1f887f48def04bc33846e397ae0fc437b86e30f411bde29e84e107e20fac1f48c4b0a1e1bdc54d854f0c211bde1f887c107e2045481187668dc7153c371870c8dd30fc435e87d08dc735d438944e582ae37f226ec21b0611110609c84dc87e31f4c22084e50f1e0fc478b851087e31e4c60f8c2f07e21f3229dc3eb07ce30e21f8d09f0c5e0fc43c68545078606fc29d8f530f7e11043f983eb07ce17dc31086e30f3a154c61c46e389ca0f9c5828cef195e1f146dc833718f114ee33484e5088214442b543f1888213943348f170a220fc2220c7d30a763b54220453b8a761e743c785070eea1f4c1f3909f0cd2362c27a84f10f8a05645d5453b983e14ea220c53b0dc6150c220878f0a0e0f941f587630e061d4a371c53b0f1e1b8c83087e10a7e0f941f585070e061dc2371c6690fa514ee617853b0dc61e2c5f490608dc73b5c3e946e18a8e3d0a29dc4410ed61f4c3c985491cc23c2c09787f907ca0fac29d84d90dea1d2479c87b288831e3c2838d590fba1be422087e11b321dc2220c6f90fba1f4c3c7850707ca0fa4371877508821b8437386e90f1a3b0404b8541090d1ba61f283e9013a150c24346e38a761b8c37b8bf28dc71be43ee87d30f1e141c1f283e90dc61ba42208487012e0274760876c8df31f746ac87d30f1e141c27283e507d21f5c3b787db0a761be45f987890dee350476047dd9ab213943ee84bb0fdd35663fc8c1f1ab1366622086e11aeb1bcc5f9c3e507d62fca6acc7930fa6151c730812f19b60f941f5853d09b21bd43a48fa30f651f4e61787d28f1f354c2b28c2f0a921e3c3c34d538cd215aa6a0c6e9012e121a3abc3eb07ce1d5a26ec62309b92c1639784ad160934ce0b08a6b02aa139a678c03f19d9334e1d682610156076c05e86cc98970f941f58ef5187718946d64c39972a3ac2220c3e507ce01ac220440d881e1034004904e8ef3188c3bc44e589ca30be35e87f898530b041ac8a608ebb0cf481b47558a4613f2275c5231bc5139627584e50eaa307c3b144e589ca3b543ae4757972a1bf427344e58eaa139460f879c8eab13943ae84eb07ca0fa43aa87570efe15247858d331e7a1e5c04b879b0a821d2e79c85e70e961ba424547558eba13ac36783c10dbe1d523aec4eb07ca0fac3ae87cd0f1e1e1c78587a90a7a0e7c30f8dad1dd51e3e60f87cc89d713ac3e946f98a8a0f941f5870289d713941f283eb07ce19a484f862f0df23d0c2b585310a921e34282877f0f1e40040ab84eb0df6187c37884d68fcb3c3c6ae46f9a13e18bc33484e51e8615ac2a385050fca055c6fe879d0f3630a483486f88fcb0fac1f387e518521f843f984eb0dfa1a645d247e587d60f9c37886f90df61a7c2758ba50fc930a62a283e507d6187c26b47038c3e1c0c4874c1f8a8a0f941f58ee90c3e36b25ebc55303820fac1f4823917ad304e6f2859d08bd30261a9902497f33e643fc4bd78dfa2f5a3bbc7051f4d1cd603d811a8d4f3d3432d8d4e89cb139435383e70e6a1af43f9841d181d1cd639a877717f219a43e64bf987ca0fac30f853d09ae1bd43a48cf11f2215245f4c6690f0d1dde33487ce8e6b1a9c2b547039dce1a6a35ec3e507d6187c29e8dad0d1513962a981c107d60f9c1f487350d7a1bf4272862f03820fa41f586bf0e9a1af436287030eee0e541da905a8eef427c3e647358a621594353c1c10a0a142c35387770eea154c381c53d17d11a9e28287350de62fe42a98bd70e061a9c8288c090a62304c7a187cc982707041f583e9047130262a981c117292fe61f283eb0fe62fce30f853d09ad1cd628286fd0e6a14545eb853d0fe51cd639a850507ca0fac5f985530fe6187c26b86f50e921a2c3e7909f0cd20f0c3178f371dd20cc479f878e97e71bf40e08bd70fe62fa61f283eb07d2187c383cee70e0d2f5e1f583e702b6139a26fc3a31b7d137626e851709bd2f4613682e097670d1c5e84b9587d20fac35e4b859dea3acc3a6851b0e121c3253bc33d06860cdc4574719872a29dc708423f80be1c6207ec0fd047d2dbe09f86aa96d300e42298e52962b16bc6c24aef859e18842fb8bf695af119c2a580f1038641242974ad3874e355a2bcc579121d2b1e8108e8495870eb40ee42a786fe0a9a553c0e3054107f60878f8c805707f40154a8b83fa35d2543c1fd1fd529f60fe8fd894af07f48464a4f83fa35624c9c1fd211d1fb60fe90428fab07f4848474783fa42aa366c1fd0d99028e0fe80a28d9f07f485446ab83fa1d1a341c1fd15dd00460fe80108c3b07f4543460383fa2b4a2fdc1fd1ff117660fe8fb28ba707f456345b783fa2b5a2d7c1fd1efd165e0fe8dec8b1b07f4669456f83fa180a240c1fd0fd9100e0fe8e0081db07f407640f183fa03c2077c1fd01dd10060fe8a7c87fb07f479543ed83fa39e2190c1fd0fa90a160fe8284861b07f42c6401f83fa007a176c27504250b0e0eb829786ee3612137c5491ded099e1d58674847f0fb45b442278172152c072908a83e302e473840fd8ff60fb483d406d869618b2023c5371aa63bd2016c3a91cd9001628585648007082c6cd4001800630bc2d78c09000210e460f400180da2c540018c2f0d9e000461a800517d2015c0168c39000630bc55382e50b4a00dc1618b6f042a) (ReplayFast.packedGroup 6 0x3c4003457181e215c2339c0f10ce51e5e1da83b312691e1646487970f091e6e723818481fb03f43fd47999f3228ba3cbca211dae1d9a3c9ceaf0cde1d023c8c3ab0ea51e366b88d688f17151452e4789876226ba3b3c7890ece1e9443e82b3139d1e263b38a2081df03bc7dd418995d20a640c447878556273a3b3c76710fa28e4287861f022a1dfe2fb8c268ecf1d9c46483c110fa1e141d3850f0efe305a3c2c91b1f3228ea3c1c34d1d1d190655586408eff12f463f8a348ef712f451a476b93ea0e2448d476790fa1d9c3b58a1f05661e944e6476b8ece1e943b5476f8dfa28623b5c76f10fa1dec1ca82b30aa21daa3bdc53720a626e23b7c87d12a60acc49a4767947e1dbc4b288c910fa14dc3bd855120ba1d9a3bdc5510ef60e9429b891b1a4a36923bdc55113363dc448d47759a5e23f23b7c87d12ca273c3b6c53720a51dae37e89c68ecf14dc1d38a0b00d215641aa87130e2a339c34a8d2f033e3e744fa8157025e0d5c1608763a05a358a3afc44b09691d6e29b87c70b111d667a8822100c2397a3abcd631e7639621f7c3ef1b0a058c07747538a923afc0ed803b078e2c540458ce88e973e3c7a4808b0b191c3e7c78cf91e92051c29180ab0b1a36141bf812d0b2d1c1e09c90ac8e0b0e9473683570802083456546ff86a61b2237eceeb1a761c32378ce490ad1122e388858287d319a45c743719d76162217dc6ab202903c624580f10a9e0fa461787cf05f60dc2078c0f10de2122a308c6970e221d0c3438e930ab50fae1e4863f09cd0fa637e80f1091614e40df83eb07d218442a78371148a20021b8c3710f451bf63bd8bf901e11be631f8d6286e30dc424546f18a7206fc5ca87130e1d1ba62ce87d48dcf179472146e5876a2cc2371c3b5206d1af620e8e3c8813152c0e184671bae102429780db01c2133c00f4519815a02fc00f43f1884e13f21f3c3cf14f90f9619987188587051c0f28f490d5605c403781b681e31e4c16180f082ef18fc70284a70a0503c6400848b06e2122c1f887a3204614dc1f283e91bfa1cbc078809701160ff405f80bd0ebe1d2c3ac40f18e5e37f40bb8f7d0eca03c429b83e70836075c1d583610a321dd43df834d15dd146635e8c4b0f750f9e1f283e7025e010c0a585f70a32187c64d84f3191114663ba87c50f7e0d3479843f189161e8c28c87f885f70bec1f8866a85f70f9c17d451987ce2fcc37987130a320bee17d8dfc8a330fc433585190ab914ee7c780f08a3312f456987ee89cf19ac331448b87e2201a243c4cf02ee050c72e43718aa21d8a1b6c3951c4d0bee34684f509f232c2161c3f107d60f9c37182c30f22153c24382fb0f0e122c3bf83c11bfa055c27383710dfa0db467386550c42347c3c1448b85860bec3c383c30382121c1f887910a9e1b8c1f583e906e2055c0b0878506b614ec382862f0e863a64697878286e30b0c24383f10f22153c3ab42fb85860fc43c8854f05f61e2c3c2848707920ed41f583e7208215641b881570e220cc437d90290c5e122a17dc2c30efe0b0c24383f10f220f3c2a783eb07ce0dc42ac83310e221bec81484e70c5e055c17d878509173a641a38782890f0b0c1f887910a661e32161c6e30ea60b0c37285190dd21dac2a7848b07ca0fa437887cb097a155c6c387130f521b9c1d68f5d090d1bc62a783eb07ce160c1b887110e261bec67390290c8a2f9a374c51907e21ba43fa451987e2201c372876b09161fbc2a7851908351b960a383f10eda051424583e507d60f9c1f4854f0c222a6c5488ead1529146625e83e507d2025c37f448b87e214dc2a087ea82df05940b786aa85871b8c3a9848b058614c428a85190a6e33e438342c3858604fc0a2812f07ca0fac37284d90de21bec0a383f10df21d9c3e046f9828e04fc0a2812f07ce42140ab876f0ee207ba372c79d0ee21cba161c3f107d60f9c37287f50f3a1f842a786f903ae0b0c1d681570f5e139c69c8f388dcb0fc43ad87eb0f421e5c05880a50f121b943e8479787e20f941f58f4903ae1f041d686250f62135c6d58a548f130fc405880a5016e16343d881ed05561eda3adc54f07d60f9c37c8f4903ae0eb43ad86fd09ce055c16187670f311d6e1f283eb0de6339c26b86250f7a3ce43d346f9812e02c405280b70df216343e446f987ca0fa43cb874b0f351b962c6900089171d4c371855303820fc41f283eb07d21d6c67c8f490f6a14c404b87050dca1be43d8848b0fd51d6e2a981c10ec61c1e1f887f50e0e1f023a9c6e307e2152c3ad80b919f219c47fe813f0f1e1e243d087530fea1f040e087068f1304bc3c4876e8f1f422c3b8c0dd01ae007a3b7c3eb0f3a3acc3cc475b8eb61b8a3b1c1c10ee11d6e3b7876318ae1d9c3ad476f8f1e1dbc3ce8cdb1ffa1ebc15c87b30f991dbe3b7878f19b6315c7fe87d30ece1eec3d987988fa714dc62582b90f4d1ece1e084028f1f1e243b7478b87d60f9c69947898382153c3b8c3e907d614dc308476f87e2315c3b6c7c10fea1d9e29e8c4a8ea7152c1f885530f421cbc2338ffd1a1203c2383c3e507d60fa429e86250e0d1c5e2c68dfc8dc71b8c3bd470381ba3dd237cc3eb07d20704308437187d60fa42ac83710e220db438246e38df2056c0ab86e31bfa1e72151c537054634ba1b8c3eb07d21b241b886108dff155c38b84868917))) (q (q (ReplayFast.packedGroup 6 0x10842524093804a0e947ca802507aa04040498013083a40e40458b9516060e945a88f85089e1744737859b0b3e09f40ff8b850d7a03041b9865b0c06148c7688502972b2c2c11a8bde81273d447be80928203004c20e8aab0a12040456180551f1a363a561c41d15852e1625e861f14652d4620e845f1bca3e147094b2f878229147be836307b1024e2628c5300ba024a009c02500262cbc00980f70baa2c0a07bcc5301ed004e01283a5020202146c780330102004c02a80590c5636d472b8c451fc92cbe1228a4501092c563238000960b0e947ca4acb9a5e23aa561c4b518fa2a5255cc41d1b6901060bc8040955712d4258865b1c352a6e69789e8952b196c28149af9fbe0a0246cc0391b9520be1cd88fe8fdf095c1d28f071a61062e0c58b0c8ea315cc3a843fd8a560ff2386c4ad1dc9176e1df8257074a34c420585db0bdd048e0e381228cb3363c063c0c71e6508866a68f511e2208847af8ca68c1f3c946b344f197362d3c0c88bbc846708cc597440b8502169413d43fd9fda0e2a178c4bd13890b5e6968658815f0afc09a82d6804b1ca401280af10e100966ca80af004a30ac20583fd05e2243450e85091f3222f21fec55d0e22338c1fe90a711da23644db440b8816365405789ae899b243450e890f11790ff646988d912a10ce63868d3d121d0bc625f8a10815f36545c780518aaa365419c8025057630fc6c583fd069e01440688e41106a1d74417405186722a5402884f10c5501466ca8a950576009461f83390aaa2aa46c5805107fa1fbc28484670752139c330837f070218140578bd905e233746f887f90c1e36d46a68fa4815f0794106820b0faa02bc266842702e2140a3f7c5550a262b0c6eb80d11c810ce654a87ef057636546c58338869f0ec41d9884a86730d945fd834f06711ca62aa87a48a37146c38646378ff21ca2205c55507fb1cbc075840b01820ff46fe440b8e5e37f407583fd079e19ac27380cf0c7618dc3ea87f9081526e62898c1691b31f0c77448318a7214cc48346dd8566272a0fac93b12a21fcc44b4051804a20c461f805103ea1b74354c5510ab101464188025187e1aa46b580510d8a217c42a88710766177a253c4a71d4520c63548a951b2a17dc61e850913ca12fc61047ef8a121fba40acea504fd200e0e38faa9003119c25787d90fa91fbe4398d9518411f7644e88db0dd33e644b146dd903220b47f38834815f1fbc057801e8d53155455540d581aa209440a813510b5009601283c90c7e1554273465f88be11642ce84148833095c7cd41f58a6e1c4c028cce7100236c47084025804a07d4284841900a2378c2918529099a1f74039841d1e9a3794374845e883307d40e183ad004a1d9428480511bc6133c20e8501200610622c7c3ad0f0a37140a281de8833378c266841d0a023d3c55c865f0faa0e2c6d98c1283eb155466d8873100501460128765137215540ab85370f4a014441a8831105e187c19e871880a341041da83bb109900c66d88bf6804b2a6c2aa8acb152a144c2158df7137214dc270866b10722ed446c8c1500a2106436e86a9160a18dc01287470faa3342012c2cf04c6163c1068bd903ea00c40128c0b08a22c5a582c5550386139c28183af0a4614a47c580d11ed52b2e54d8dfc958720d44059087105d2aae33588d8953726e40ab85550a6e19ac54a84f509ce1a341d7904110712a562aa866b18552a463378eaf03ad28e615988aa91b3362c51c88ad915a236253bc2b31271271e697893a9373155433589b919b61e9461084bd138d22b653b88ac94fb06040bc801e94ab1a2c4994a399b16404a4f7c5f70aaa20444e6c66b1879271e15989c49373336c2aa866b135f201c61048ad86a60d1c45648fd98a61fea46cca7711660d344e948118c42187c4ed4807897a285a19cc339102120064368ef510ad1f761d6814703ca1f723fdc2c1065d1fe62f685eb06191fbe3f7801e88bb3f6c731845c89b7187c26d47e796a20f7c3f38c848fd702ac3f547f59d4213f23f9c13917091fbe6e28e4e8fd702f41fe47e18a4a025225bc4b709f91f460b887d08fbb077c3c2c0ab0f091f6e1d68523099e2b0c0ed80bd02a11f5e2848da08607086c18147d39e223d7c72847d182ce007a3e7cdc507151f3613d827f0b323b2a243c4871ced14ee19a8be2890f121c29d47cb802a00240a847c79bce0dca3dec6230ca11ece00a84288f0b02f400f45e38272066a07fc87d0bc603fc3fe887d057628823bdc2bf066e3c7a07fc87d01fe178e15b899a81ff28fc2f187c70f0a21f43bd8d511e8a0e9407f810b12363fbc4fa477b90fa0ac44e745e3947e1e143e387a30f66164c2f1867384ae19ca2f1c87d19b61ef43bd89650aa2156c3888ce30bc6273a18ec31d0c2a3eda3e3c87d0f4a1f1a1f7c3cb0f6e0fba3e3c9cf056628823e2c39903a1124e8538ce30e22154424947c18aee39323dfc2f5133518a63148e9a8f7b14f42a08a2e8f77188430f89ee8f130ecc3c44403879e100c3dbc3ad202d146628c8d348f6315444b247758aa21ea207fc0ff1a4a1c4c2ae40ff8a6e236407f87748ce7182c3098d2a8ae319cc2b847af8d32338239fc73f1ee51ea61cf86fc8cfb154433e90a68f4f051c0dc47a3828a02f420d47858f0a0aec43e47a1825a007a3cec54919a503c6200868c800f) (ReplayFast.packedGroup 6 0x41614a8cd11511014608289c5020a01440058877055a265217eca5d12e5014608289c50a6e0bf408280511daa257a17ec2fd020a231217ec051020a15442ac905d0b8e1c4c502815719ce18fc6b18f5b13d90a6e4d18a5d11dd04160288535020a12f41fc826307f621cc39388550aea2a0420e82f5073e09543a1874d104e1c241d386a910720f0473b8aaf1b0a3df45508dcf01d20a6c61283b717ca13d435d82fd00010fee1fc805107f63ce476a874d12721c242c443fb85520fe608284bd07f2002c42343f98a6a01441fc88ab1daa24e42c485710e26339c7ad8ec913510fe608280511daa12e41fd8ac71322228c49383bb07f12b1e76a8535016e106c08b80d101b603842db9031113a2a564b187f312890fee3ee855107760fec1fc888d07421f0e37e88c687f3154429a855907f241743898d8b20ee24121fdc4b907f62442244c09f0a6a1222082c7c3152a04140058970952b0414158800b0e4e2a543e1c7c31e712a56005855d0e26339c6cf861f10892a0679c88469373377c0eb45799e72249a082c0511daa01442bc81050aba0f0c3f4871319ce14d479c8963124e3d6c30f80b7128a194c20d85e5150115e608280511daa15743898ce70af2226477488808af3236c2bc8962820b2f3c08284b18a6a07842b888aa820b2f3c29a85510ab61c4c67389b900a2107454a8157030205e408280d1096211bc00f807702312a566c5863f1c0a358c54a8ac70a46133c1d381dd1cc21f2c3554bcf8a6a0eec4dc83f9184120be1d0882e96733ce44514ac78a6a22ac5658b39135108963028224930b24145208984937315544dc4843924e290446d4571927241744d9434f897a205a028c571069e01444988ac70a6e0d4c1ca83d30d921b142a88ce71dd6256a028c571204601441a78842958f0d3c46241938326335a17dc00d05f518260d38ac685db169417642d1805e0b421a7c473069d0fc630480f907e102be1cc80ae82ef14a40bb47a786ba1e9a26fc3bd09bd2efe2a480048db7002c07f4595888e1b6a0fec05303f910162ca8404813303e404c425b9af6095c1df837d074a096a5dec393179d149e1da852694a70d0c7f94a1387660ec44d5493187660ed4498484387e2210a241c55111290d3e2b8834f14a6284c561855509060fac1a98ac30a6a241482e8baba06e258a241c3530a6a2cc42418d0e95870ecc1da893894a70d3c25e90230016294a509c34f0ae212e429a8a131156227446083b3158622dc5c9c33d206e231a561c3f91b15284e1a784bd2046205a44ac537112925f61a983b5012714dc0494895872a1bfa3f0c53907261b222b8c7e10ae215541f588bd0a6e20ee4aa905d01d1203637e8a128fc30d3c811800b100e294a2b8c8bd121a14767cc8a1c87f716241d090750e250fe68208f8b02ae0344561436d87f60fe42b8434f8a6e14741a7836d0aa2156c38e86cb18110db628e834f0aa2156c38e86cb0aaa19ac6c587e106da03a21a7c34f127214741a7880d076615541f58895067a40dc44c480d87662e4a386c2ab124d14762aa83eb0e1a147239dcf3912f91c3629b85510ab61c4467188bd1b1227fa28ec34f12a90e461d483650f5d0d3e2aa83eb0a3a408c005873b0e1a0d3c1c8451da046002c526873a8913361c79c85e70a3a122239dd0230e1a21c21c8c83b101a0e4439d4ba78556228a5cfc3a90f5d2e4e1ca873b86a61cea3f0c8b71ec222320a5c3ab0296075a386c00b0c12002c1f84609937a0ab44c6447199d20e043f0908a84bf11c412f43f1949a0ae44b84093872a1b22012c3bf04ae0fc427e870d0c11002e01280930016301c01286730125180e011860306f92cd666f83570ce5002e04982570016356c7f08537090d1ebe67387ae90973d6c416410182022c0a2e1c6431981092e2fb8db1184d0306637822b18b5024e0128093074a03045bd87d28183024c1258509004a0f0c060424b804a024c1e183a50baa0f646cb81b3160508ce1198c67046a2cd2119c24b046512162a886fc8127024c24242218442131471f83170a05121e40b886920ba20e206acc6b1795024e04984c5001600943e98e050c7e170c1128a951ac617dc3ed80d485f32f8411a8b0c846f306411b8bde812700941e183a507b2024c04280c105f2162c805805300aa2b0a060cbe11b2e08ac7c28eb91799024e01283c3074a0f6458185d51f0a39bc20e85d10b3e024c2ce859b03fe121c66d86bd17260dcc060865b15da148c6c68502890f166c2cf85d50662002c29b8025074a36c47648dc915da121c09788390aa21564388871519c61a545cf8157158603447c583b90776212a5cfc1e703360eec40647af9e021eba5cdcd2f10bd1f3e80187ce9727336c00580d581aa053c6d88b92972b093c11a8c74970b093c1208c5e96a32d5c5df8191173d2cbe5ad810716e92bd63e89008928315448538d8913551a061d2901a8017002c242cff10049087e6c582208147121410f80a28133008c04c86038bca1a02005c02500163f8433945a18c3e2502210caf5046a2e9a12dc2e104f50406805858a812716647ea4013870a04b46e2400b8202004c01280930016014c1d28a4500f236cc6ee8f8304f637bc782400b8202024c0298025074a15540fe807d2016002c01a827f04f60f04597838504b60f6417b85a10e8e)) (q (ReplayFast.packedGroup 6 0x21b2119c3a900a202dc11983039bfa1cbc810828503ad0bce1db8302846714d441d418981460744080853500a2062407f88230a9e1e0438887130d321bcc1ff418983120f3c0e280510466038e12b80e311c207ba119c1891c9601442aa866b0d1a033c2be8a970b7e0c34072860d0c2a07bc1d4836505e615b4119418980a23cb429a84b10a9e0c442ac83910e2504061d480510aaa0f0c08081c303ea121c3978f8f1bfa06642878a8f0022062456081d71c9609b45f0822b179907d61e183a900a2155405b87e903ae143c1738bcd0f9a090c611410183ea121c56281f5090e392c080424b8afa2a12080c3c304960664080424b87523e147378dc90ba107d676a8f2d03ea14d42a7855908f2252c0ae80510e2a1a54125894b030e0cfc0cf823515c22ee2125c1870662067c0338ae1084107d676a805103ea25920e8c0a30a6a01440e8824b0bb6153c2ac87150d2a1334430885702ba0cd443644cd899a3cb44e345db849621f425884cd816e0eb46fe9021137112c64fe853520ba254a125c53517e6153c2ac87130d32304a0e8c0a30496074412d8ac5090f14d424341d1899a307c76c85350a9e156438986990e22338c2588dd320ba16cc1b480d10bb6025c0e88904899b014446f424b814601442668c070c221554287824a8c2314d42a785590e2a1a541d283c30fd22a0405b833103ae04bc7a586a8899b01440518c07183e014460384791daa12c629a854f0ab21c4c34c8aca88f314d436484b083eb154430840a38aaa028c0fa829915522e0c33541f5814614d402881f5099a28842a785590e2621c429a8bdf016e1c14265854f00a21554287866b15ce2dd411c8479197113360fa8051099a28821ffc3ff10d91c164a886c9136d133629a854f0ab21c4c34c84cc8407339c34c820287130ea4536825907920b040e28d1d041a082c20085af150a23f40f7431191da1b24469426387920ea416081c30716096468e83571e261c145938d6300c235ca0facec9014714d4028876b04c6028c188854f0ab21c443898ce30de607d45fc885683eb2f8c06880e30b6607d2188c05113ba1fcc50c40a397b2028c43e80d10a9e1564388871319c6339c2d98ac51095098e3b580510622237c29a854f0ab21c4c34c82630712239447b43118ed60e947968603083235ec1888e3891bf3cb443e476b80a2237c3b58b9b07920cc43f4476b91be1dac54a85350a9e15643898699069a1c443798c0897ef16bc6fe4a9586620f24690476b80a22fdc3b548df80a2237c54a8b9a97f32fe44364c2b8a6a255436489bc97371554408850f0efd271e29a854f0ab21c4c67389c70d920a8c4d04a9580a2301c54a85350a9e15643898ce717352a5629a854f0ab21c5434a80b7083604bc7a5819b02ae37f454a4c078aaa143c2fb87bb184d237e02888df17ee301c60fc2a310bd304e4f0838987122432603c8df0a6a153c2ac87110e263b543798699180e302647b89db07ff06fc2658ea7026e0ffa603c5350a9e156438986f30d320e244838bf98c463fda5fbc87d1daa2fce4848fc513b9237e3b585350a9e1564389869911be2b2e46d8a5d1289237e29a8dd306d21b2429a854f0ab21c4c6738699159629746ae89a48ed71dac3d888de8ed71c4c34c876a97cb097419d4bdf816e0eb47c781d70e06050c6e28a6c97af282c82e896486070cfc18144d982ba15721ffc3ff09b12f3e42f8ce510f52a061e080b708361fa40cc89779ada3612472c9e1131a0ea469248e19f5e0622308ca0b1b12338c308891a8f7f1efc48d48c181c63ec40f644b981c212e2421cf391eb625da364c3bb1ba5178e1d883b5128d0a9629b905d13f1064e1c985390aa20ed42ac86c903264102028c2a500a223122aec0691de501460288d51054a257c15280510a6e41747f08a048ab720cc6c48862869f32442ae42fd85fa239219ac3350bc50a960288d51069e0a9444e44b980e204621a7c2a5097214d41a785510ab61c4c673800b167112e615284b90aa22f3c42144b980a212e45eb88c0908714d42ad871319ce2ce2244c5e7124d0a964708843054a002c25e8489124d238642182a51071210e42182a50016014429a8551097a156c7f0898490870a942a8800b0a6a12de2ac871319ce2a0219dc3c51b7d0a960288be5054a23842ae42a58e3a1b2c38886b5096e2f7c421805101ce38e431780e9054a0cec7e5821906d640ca25bc4b717ca25525f4c12302a12f9629a85510ab2210c5ef85510e22338c6c480e897c70f140e183ad04ae02dc68c4843896e2f3c5ef8be310861a6436288db12aa3d844a54be38a6a15445f1855897af182c5eb4be38aa2261246fc5350ab118b6019808286930d2431644b791be2f7c02883bf0fd215540738e390c160a9431d8bd71c5235e428984b697bf3f84028425b84ae096c1fc4bd99d92095c1fc4bd781ce36da12dc0b704b52616388871319c61a646c48984979f3cb40284611874214d43084b8386ae337a46fc0511e5a237c2ae858911c312e4073860b1b6e256246fc7110e26338c34c8ce71e723d6c5c188cd11be15446c48ec911c12e0e34385b11d8a41fc2a88d891d922612563c09704b52a8608b811900660332439ced31a5d1aa64a589450a76258a2e3c3d7071515c625c855687f712f442a43f9874e02dc5c1901d0835) (ReplayFast.packedGroup 6 0x16c403a858682ab13040aa8aa4853b0e14162829c8c23095c784455b86b2156a1e5c2570795178e070801e8bb7039c3fb45b18dbe1f241c0816302d216341f68f288b0f1f24072816302d20fb408843998732265a2bccedb1e1e1e7a2b6c6f50f3e286a1e5cf03079623022aec06f003d156e1608eb4844b0f246b98e99044a199a0a0c1410292007a12cc2591e5107ee265877883f307e40fd86ba89b710746e78f9089b30e6c1d08882899b132c26d44b189961dda23ac20b003d0ffe1f68e7b02350f9e7c885050a461494353856a83a307042a984cb03a10e265d388bc860708fc25941dd875629a40a186ab03b90bc6200866685bf0b0417b429b8a0a3792125c2df1d35026646588c501321ff42ba86691f3e228a04cc0991195001e08f8006813322f404c824b056a228a125cf2d04030abc4554099918a205c15c88a3040222dc1e48099113a28e40e2879d053222344588fd11b75026615c88a30a821da445882c1013233fc51c420187622e4a0fac47514b9052e28b8cf68123028c071814b0aaa01443b380910a6e3cd438a871d0d2a1b2c0fa858709b221aa0fac9f90576218a0a5c4cd0786155402880e30122052c0fa872f1bfa06642878a8f20420044560841b019209b4806907083eb028c04880e30aaa01443b381f50a6e3cd438a869509b221da0fac5371e6a1c4c67386990a9e24044318f710d0e16c44bf80970bca34c415889aa8297155402880e30ece024405181f50396241429b854f20ba052a0fac0a30122155402880e30ece153c26685371e6a1c443898ce30d32156c1788901128e3dc43438941158e25fa0a5c29b128e256c31a83431a061c0479b40e3899a0244051805101c607d4125814b079e0c0c6fe872f1db206645479021158206260c48200829714dc0a5424b940628548438a2e83eb038c0e584cd0122028c028855503ea14dc2878389120a05745d78187151e40843978ed907ce1dc4093824a81c7028c0288a3501c60d0c0ae85371e6a1c5433c86950e221ad40cf86350c9e08f418440e38146024429b83ff00a2133451a814b1e6a1c4c67386990a9e27e44808ffb06a61f8450987f101c625fa0a5c54f02960e542f186fe87ff3b5429b8051014602441c48f350e2a19e434a87110d6a0a6c1ff863506860c24327823d033d0ffe29b8f350e26339c34c8947120216c436486870bca26ac04b8d3104d625fa1c4ca0320ba12c2178d05d1e6a20cc1ff8714854b18d4747424b879e07141d3841b07160804628824a853705740ad894682970a944a7409185e20a6c1c484cd0a6e0144048814b01fe3cd43898ce7014615543d28b7f05661a2c43a42f18122028c50b414b9bfa1c0c39781750d56052c3b842ef85e2213a048c3890536070c39783a7099a0b041ab84df01222fdc177814a899b01442aa850f014614dc2fb8c270f763cd43898ce70c3e2a6a1c4c0a312be15441c480a300a2133429b8dd306d20ed440644cd92fa28521c4c29b0712121e1e483570fd10e2602880a3071214dc1b88dd306d2153c37e82a313d10e264ae875b13d50dc6151893e85fb0bf447c813912250bf609a813713d10a6e05189170a6e014405184871e6a133414d871319ce1a642d882030fe22652101c2c107120ea4101429b8a6e01440518371090e3cd4389869914ba339c4ec8ffb072a13342a786ff07661fc414d8ac505f9133629b805101460dc424383a10aaa1e9479a871119c6153c266894f12621bfa266d0510d9226d2243c79912290dc629b80a300a20dc479a8713090e0b041ab89170746263a243c53700a2028c1b88f350e261a6429b848714ba27b21b8c0ff122a12c42a889e313d60e8c1ab82c106e102261dc8635011112de74a855c89633b544ae447988f21a5a243c2a311f111e637d8d0288eb04d455d43ff8d2a1362051c0a307a20ffc811855508ea19ac5c7896a88eb028c1e883ff0aaa01448118ac50cd60abc1fd850f1971108615a892687ff028c1ff85350a9e15643888ce320a21c4c67383d10aaa19ac5c7833f14a90ffe05183d100a215541ff866b171e1e1c4cd43ff81fe0d4c7968797112a40dc2a8896086070eb405b830287230aac4cd40e3879e0714071433f87662252051c0a3097a01442aa850f182d0cd61d2838906ae2f4a188c3a507120d5c732406980d23e5a0e8c4750d7d040667289628147028c028810106220404051805103a214d42a785590e26339c79c898c8203028c08080510aaa15d42878c251daa1c9a0c4c2950495040608080a3031214d42a785590e26339c2bc80510aaa056c2878baf1d92061a0c4c189020108ce2aa87de831301442aa850f03120d5c1aa8bf0831314d45eb410181460144080818904660c4618885350a9e15643898ce72046313a188d02310f908ce11980a3020206242aa87a5185508ce0518101031201440e8c9531312154448f418980a215540c485750a1e30948118726831301440c4887d0a6a153c25b4189874e14d40c4854f0ab21c4c67381d11b86182c0738e3905420c644c2857883a314d42a785590e26339c2bc86c9054626a20c4c0510f6214d42ac871319ce210a080c0a30a6a01443df854f0ab21c4c67386990202297483f85b08203339c7ad88fe814714d402880a303a204040c4823301fe21842a785590e221bec0ae86351a06))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc03444818dfa258a1f1c0911185012e1d085511f16012c820439190821ea443642fb87520e54389871d14ea1eba0f8c54b03e202e430742c38116007a0c9c5390a66235a049c2fb01c60b0c1c885510776024c1f1891b0ffe14e40c9839309010f8e2a8890907421dba049c0e307220bec161809307c50fee2a883950dfa2462049c3bb0aa2024c29c8e410ab20344389869915263a1a049c093112a0cf44468c2912090f8e2a8890d07421bf450e4391819e259406780e30aaa19ac4aa83b31b16252c19e8baa85870b0c1f182670f6a0cd604888c885870b0c1c88a2085871554335833503ca3d2416186ab0a1201bc58b85d5049e30c21f1c7b5066b099c028430f8e1a255217dc33501fd0bde05d873481c7033c16689290aa2038c47583a10e01038e1668537019e24a417b830f05f6038c1d28b7b133e0ee405b8a65022203447c5430f859a033c494855107f6268217dc2cd05f625a217bc2cd10920f8c4b486db061e23ac29c8f350e26339c17b430f859a336c4d2830f13450fee1ca870087c70b3417dc0cf125215441cf870083cf04bc0f342ef87f60bba17cc2c10756051c7a4816f0b710b360718def019e038c17d82cd072a15441da848b19c633540f486fd0a6e0704071818f0ab2024c3898331067a1a646738017000e2f9c30d83e30756051c79389ac859b033c07182fb0aa214dc2ac871319ce0be40a382cd136e1ed455f86db109a0c3c4da42fb925a0e544998a550dfa1d3c2a786cb126a389c17d448189161bf46718cd503d2012e00386990e26160a003c04b000e073a0f3c35d0746079c0f4815701a206d42dc806f00ea0e147278d9a866b002c4b542fb985224aa071c9a9019e038c455833501220bec79e85510a6e1564389905d0746120217dcf3d05f50cd619a809111550cd619a83a3127222ac29b858920ba1c4c240c9b305820d5c4c788f4866b0cd436d8abf0a9e14dc09785590e221c4c67186f319ce1204535848309ba133445344dd8a6e374c1b486550c36098a241c4cd135912062668932866b22ac49c85510aaa14dc82e855913661c4467183110ece1d841b486fe8623070c26f8e0518a234d2119d0810b01038e06780e304650bee4678f9912650be64768ee9136d038e17c80e311550be62aa866b05f60be444888a70aa20e5437e42f985f224cc1ca8353210e1bf481b892b1b16153c3cb42fb914a24b42c4871319ce0bec05d89b71f32187c4768d9f0a961b9a17dc2cd127222ac17cc3b509050b364968551136e409c37e40cf85f6033c16689a9168a26f2166c0cf059a26a217bcee913490b3616680cf115602441d18d5711ea3e644e542cd819e0bec4de40cfa046033a14ac97b1e7227b2067c0cf0562217a114c6170599026e04e809b12e5080e47f81899f3227ca098c61f11f5033e1e786df019d041e39783cf15120a5466c8a84819f041c1e78d1f03120bec083876501fe1c3c067882319de04c2067c7650aaa0ea41e781c50cd6139c06786050c820e141018f7b06b217648164203879e07141d484e7019e18143208385152e351439785d9205a0bdc6dc900f17a22cba098c86110da18d427281308313041c1e78d1f12d5041e81181068263298c774410784660624083813107461b6c10182c106ae0cd4188812f0c361c0a101cdfd0016392c80685550a1e0be2098c72f01d60f3c0cc8dfd00160e8c2aa8f8f0b6e23cc2878ac10b5e106c725826d1635041e08383a304060f3c63f8090820f1b6c1e781991bfa002c1d180910902041c1ab8335044a04c42f982290475041e29b8dfd0aaa40342878b0d1e6a1c4c38a86990cf2041c3438596840730fc36d8f350e261bcc26e8335062204bc30d8d050406209226ec6db187e3cd438886fb0d6a153c3938e1510ca05741a1863509b91c9e41088250e0b132c27447038a9e14dc2ac87130de6263c682888889d3057431a84e88b2f2464482861f14a506261198597102e06244138f9910f5165e11981890e0a08cc38181898e5e03ac1e78199074611c42db859706ae0622382c88d118e187c56f88a28e070ab44748f9913311afe413833910f508ce4b5800b0aaa08ca31bc73b13f1165e1e087e888e3355c028430f897a360a17dd023061d05a619e86be81cb039436f87c906ee058c0b486ab05f611c42cb43e38dfa23c20c4c3cf033237f48108d9b0e5e0eac81a81890b5105fe1e783e31c0a18fc0bf88fc861b18dc18641ef99f23d2405880a503dd1c0637e89a4861f0c3c56c86db0a9e0e5437fc6fd13951afe31a8ef0861f0ecc52686db0a9e0d4404942338cd608ca0c4c1c5061e06241c546b999e61ae47f946b3874e1c7a204c075035a1e82124cf290227178c089423d8a961022118c231163e317411e8c4280bb017425a418d801a00240c642318d6608c41248b2c8d6731cc1178b5e8d532cec5a7469180c60612346c07700e2007a342c9f1190519fe0908dbc864b4204192456f94460abc4e842a181ce15bc150464f837206d403d850c8ba71f44281437f8d661ef20f7c58d0a4636140f7837f01ba1dc42e9812c8b7329fc0da419b90061a0a0a5c1350336052c0fa413186ae0b0471a85d1026216e472c414b82961a4230ac36b0cfd16c60ac834320c50e663cf8f230731161e0738fbc89830d4c31e44098172119c2048684858b) (q (ReplayFast.packedGroup 6 0x3bac4f9449b91aa3f9c4ab448b87361bf2124c249003a27ba1cbc55106ff0e5c37e42d98c460d2c2e6837f05b1121e31183370d7112061cb82071e81092624082b504911206072842088d730ec79c440b8dba21ea1b8c37112b90e6631783c909cd0e461a582d4849309243628ce7003a25ec77a899884930ed42ef801d12f507c633a837b0ce204fc7fe80b91e5209244c981f0866b3f8407f432f803a217a14ec3c9065d039614e8cef0eca354406780e501fe0a0407440ef9ffa22840b180ef0b190be60978eb281cb039414ec01d20460a746a880cf066a0be41c88a45120e261c7e88f728723408c6a882d1019d0cd66a8829d20460cd442282ab10a10cd615c82b312d90be642d886d148a0b4615180fe853b0a746a880cf054b3f3434c87130a361de214ec2a52046291414e8d5111ba208a14ed023054a29146a888dd05390a966a880cf204603fc24d90b4853b206c155881c85030cdc15241f9857e0cdc1cc41e7831a318c6b280cc80971cdc82a401d859e0a74051854f019e0b3406c801d03ce07e4205828107660aac414804b205d07e646b87a91199079e29b81e705a20b3c14e82cd07760074051854f01b21564820871302c2339c0fc81470ce2012c31b82ab05f107e60fc82ab121907e6473868b11c5079e29b82cf01b20a7416680a305a207e41ac82c1003a153c82981e70722297c30d8b6685a30b4416780d90a6e0a7416683bb003a028c2a784e10aaa3e2c2ac904101a21c4c0ab81610de612040978147066a0e8c75e8d630b0213147344335899a240a168c537059e03641ae829d059a0eec00e80a30a9e13842aa8f8b20a6410406881e702ae051c67c87a7066a14342258db483f307e4299808910ca0acc4fd41f98776410482981f902c20aac430401d859e0a74051854f019e0b3400e87810e26339c16882ab0502102e6f780d885a33ba4492401d803a0e74167829d0a72028c3c087130d32339c3f88656803b0b3c14e82cd08d6072c167829d0146138416887130d320b341dd85392082055c20580d90aaa0074240c35d0c9d11ae157898c88170b3c14e80a30a9e033c205846b073a3dc437e883488d70b3c14e80cf124d102e29c82cf053a028c2a782cd01b20eec20582c106b211ac240878120821c4c0ab8699209a0aac097839107461d8a240c73f14e511ae29c81cb05a2414c3898f651089102e1dd853908161e04820871302c2339c7748864881714e482941f98776414c8208161107d001e34c8ce3038207a40fc8006866b2f1c0da42f98d16260214ec29d01b1012e1ac82f8802f15442ac871303820e8437e801700950b463c090b511cd0a767a28728850325443d4892284bb254477488d283bf0b045568141039307245f241938b9a192a06fc4050e5a0b4206cc2cf01862e3c6ca80d9059e2cd4061409581b20b3c0618091012a002c2aa80df0532143c54e4095879a2ba41d480bb012a0df420c40df859e030c2aa81df0f4902561d48257017602540c982810816037c00f41df81b20b3c33980c281b31204048853701b23cd43898ce703bd03660288334812b097406c846b0152025206fc0df0539120616780c30b0e0b3c0618b8f059e030c3058555090e1af4240850f1c72182c3358ec90e7a3c645598d96890f144c04285d5161a093c6114481859e030c2aa8cdf0cd50f8e7d28bea87133f1c3894339886a32b2188cb8511510c365ca87b884c72e5c0cb8b16839f090c60c419384ae0ea439140c381c6064c06181cf019e121c44e83bb06ae0b041d185372082055c2c08d63205a3f0c39541df967223120e7c0c30146038c067889d077614dc8208161116d0226535816119c61c4479a85170111030e051819301c6033c0e780910746153c29b8f350e261bcc188833905820d5c4c781df11b60b041e183a309c2070c55f80c304c634743ab903d0c1a0c320efc2c1124a233426681c30a9604bc0ef8e6c867314dc79a87110df613842aa850f0122061c19c8389129205745d743898a9e132c70a84e911a10ce62a785371e6a1c4437d831119b62494382892086230e7c24041df83be16a4187c58501190a2e37e89508327028c07180cf0516064c15788bc83270c4418781cf0766064c79a82fb11b50c4618788310d92234c70a8950861f336c048428b8146038c067830f0712073e29b86c88147038c06780930516073c6f780a312ca0f8c29b86db01760eec7b68f8a839f024c14581cf1bde028e23980a31191073e06780e301260a2c4b28311146a0eec2a8833901fe14dc4cd891b039e1562188c0cf01260a2c188896486733cf407f431187c60c442a888c9067228ea188c0ff1e7a246a16ecf6f1481079e16e8824839f1c4c34c871119c60e7468681cf012e079a17fc1e5028e3d2405280b10d561f4403781b48517024c6f7828a85bb1ea440d428b85fe0a2c04980e30776014479e85370aa21564820871302ae339c37c82dd118e3ba444642dd8aa24174482833914110a2e04980e300a20f0c00583bb074614dc24581c30a9634d418881db0fa60f6416e8c5105163e2a245c5370aa2414c35f881685ff024c6f782fe890701d42ae41bb94ae06ea17fc09301c6033c17f80511e7a1f7217fc7dd0016249c005805106220e7c12a889d1072258c4a58eeb0dfa0edc1a187430e92147c35d8ae50d2a) (ReplayFast.packedGroup 6 0x80e68a800080a30144053cd51011101460288089069a029a028c3290406011c02842038406022415180ff1fc213da101c2030522014602882d085230ca40234203840622741018551059e13643e142038112011c0e9c257074a367471c860b01e634ac53d86130c3a0a442f681d28123245c41388f50926236a044c089031e024406182ef1e7a080c1778ed505b90bbe044809105de033c5698fc50fe62462177c2dd01c602240c780c30a6e217c829894485bb0224152c7f31eb61d34384858912c505b67e288268113022476a8089019e0ca41524089854a0b741bd800b01fe0224061816c85bb022406188b1111a3f9c4634089854a024c00580ff0a9e022466d82dd01c60bbc69342dd99b614dc049800b01fe0e24829896312be0b746c1438999b614dc049800b01fe153c2ac87110e261bcc2a7883910ee21ec0e08d830996187c2fa4089854a022407180930653002c168408981120ca43b688da8653022404982a5001603fc3b6853705463cd44a2871306ba2e7a044c093054a0e2440c83bb0126002c07f82a3103e0d7429b83a507863cd404487131042410437982c102ae0ca48168825025e0d3a1c4c093054a002c07f8389054620b41ae85371e6a2e7c389438981260a9400580ff059b0eec1518016854b0a940678047003a15541c482cd0a1e17dc3108c2687130a940678047114622347e48ed5102d0a9602382a5072e0e244554397808e22721c4c047003a22c41bd88171eb61a8485342a58712011c00e82a511250e26023801d09b20dfe2a887c286f73cf406c42a591020a9444c42a7840e0a9a17dc0c51e650bce12a8ede80ab01540c242dd897a257a162c4b705e50af61fb846a83b333d476381d88503119c15e819a84bb161c06c41e99b2622020e8c8910556225a06cc09301220144464809301b202440b6c2a31161044e06c88b0814f376c74740938126176c049807b014e044c071816d07761fdc068855103d21a8c34c8acd023505b6089804703a205b41e18d1f128905b608980e3008e0744053853902da24ec0518f350e26339c12e416d855e038a089c093014e01ec29c811b012e36ba06ec16d036d024e0238f2d01ba029c04981130786347c4f38551014e14e415289bf0776344c3a1874d19c619ec0f487c504b303445494113831e044c07183bb002f14e400b4007800e1b12089c2a51b26283a06ec093008e044c1d283c307b22564023872f1bfa03740b181a702770fb408d4113808e024c053853902260744071893d129a028c1d982fb1e69044e0498281129a044c4974093808e3cb404980a70a72063c09d837b014e024c1bf813b808e0f0c68f813b03a2251209dc0a70c42344c3a486790275024e0538539031e0b14167809304b21e043898ce705ba097602382cf03a2029c0e582af04b90b16053818f20460e2416289e1014e0dfe29c837e858b14e42a885590e3a1b2c162438992aa2b0c088894486ff1544274437b85ba038a162c3930f5a0ed41a3801685030b140234113876604462ef8cfb1eb5029e0238113074a044402381131f2624141d285370786347c47f882f057e0a043108f5b12361d0c3a4874d148a1ac438488db1e8207042a883b9040a1aec12983fd04f602ec05980a7122e2bd42b889108223299405b81d70f46044409f82490bc50dc62678af482270dc402380b7075a075c09f87b714ca09240894371921a0dc48118d9311b50dc61fd804703a2236a0efc35903bd092e1c2824a869f14f4266431d8a7a3c8216cc53f19f90b361d38470857b03847ab429581c6269a04ac18f0129030e16780c281470b3c0514229825608a212cc2cf0599092605382588123063c048402b9c6200aa103c385063907461e580ce81cb2dcc5e54047808e26640728551008e0074245897a837b0a546e1413b869640ea072c0e5124e011e12484dd0396011c0e8801d13e614dc69782a30e92081c07f40478eea0924272813b03a2039400e85f70c3e251441c804701fe142461340478a9e420c023812f097a39842a5895e8277039400e813b12b215441bf89e6827706f409d8551097e14cc2ab871319ce3e8a09dc01d0bee06f425f8249027603944a2862305b204bc730841b0a963abc64983f712bd06f600e81d101ca20e41cb885e8277039400e813b073e12140de413b827614cc25f834f01ca007415e8551008e23fa15ec4bf069e236a09dc1d101ca0074413839d1072217c299813b06e106f624d893c837706ec0de429586f60a520e8c24903a213740e58f3d057a3d6c3a482078d62081a15ec01d01ca41fc4a285510ced081e310839f040e0d2c24082d5120a0af41ad8a6086e315441c4855885bb0eec00b429581ce3b8a0e8c37108e6092400e857505ba07442fb86b30bce18841038c6083a30dc429a847301ca00744a28551052a27d46c387490e9a1bd44f9861f03a10b761b880e5003a137c27381c10aa20b7448c85351b0e1434265891a8a1b3ce43a18e7f08d5139e46d8edd12c5137e4a288ff05bb154429a82dc86e3092426e8f3d06e228d41248f3d003a137c5198249090e164c07444df9e7a27b21b8c24909ba3cf4072801d06e1137600e853701ca137426f855109ce13a62ac8d230e25139e48c84e581ca007426e839709bf258c15288da89bb14dc4a2855111fe0e742ac871319ce))) (q (q (ReplayFast.packedGroup 6 0x25631085a080a3014404a40ab8b86186c38586431985025600589f10bee2732044c6a9011232dc21d8c98811310fc8224073801617dc342405d9a9a01746af4025802e1e8c00a80ff075a01cc12b83bf0b260ff43f780ab0fa2009400a80ff0a0e040a039c0171dae002c0838089014e17dc4f8801501fe18fc00b83c31e3a1e8c1d681c300e61f3c00c837080e7025403981fe820f005407f81038a12029e00585f713e2029a071cc1d021a2c4a044c00b002e005407f83c30bee27c42c980a70a121f5c0448d4e814f002c51685d518590256211807308b902261d68523099e163c1fe4017802e01462a480151dee03fa00bc0cf001603644374015812a354400580151ec6045400a8f6300a2156c00b4051801600547b183ab012a095c1f78051022a005e16780e3020d005605380150592025200ac017014e025400a808910be1e4c2fb907f0aea051c60d89f3180a2e440a2813f035e03b458881031701051e83f85751849030e29e82bc81132efc0534015802a3b5c0534015814e030c0a38095002a05a40744015802a02220e8cddb009507263118ccb0362320a061c1470186029c04a8cef068e005415c89270dc626620a3c0c3014e152450e9083025e076c1d682b7131903be2a981c10a7a12c2061d065002f029c04a801589c2070c1d683210f6e106400a8016814f002c4fb80c3012a0e9c053871f028e058c0e880ef056e07220e8c00b13e217dc2ba8fbf1ffe31820e4c00b10ce21e42438836814f025406184e107de029a0b1c00b1339051e2c980c38f4a025604a80c3028e3d8c4d4414781863b5c0a382b3018602547b189e0828f030c7b1809510ae0e540a382ab1079051e0618f63012a15241d68cdb03b621646d8885b025e150432a8dab069d030e005809501860a5408888528187025406183cf028e347c089414781861cbc6fe81470e9625aa0a3c00b0186025442e8403055a25e2061c00b018628f2088c00b0229041e0058878818702540718107012a030c2c981108227002c4fb40c38386030c1d58147058239b41ac85a90b0a02347a441118016262c156886e820f0254071800b0792041c061859313bd041e1d6814705820d6431c40c38016030a071c0e30016045441b8bc510cd038e00589d5178a250a061c2b310b9025606180e3012903c61bb8aae81c71b3c201896a812b002c04a89c90a7a18940618cef1362100c31a8337009625ba04ac0d90016030c16781c319de37f41e78163012a033c56983a701c6100c0838fbf0aea0e2c80186351869038e00582ad0806260a04ac00b19de21bc433863515a60cdc04a8ecf10f1033e0058a8c8187038c2a480c308160f4406740e38016030c0718937056620da071c0c30016038c07882b3139103c629e876881c7002c1e88879068e121c778839910cd036600583d10cd6401a061c0c31dae030c4b58a1d0a920eb40ed812f2105033e841812f03b60eb44b540c38016030c4dd89371392121c2c989b08187002c049896700160b6c069866b0786030c1d382cf09c2070c2c980cf0a9634d47198e61045204fc1c5830f09a5033e00582cf0cd617dc1d386211f7e02542ba87430e922e2467186f5155e2b7455285310836281c0978d048187336c04a874319c62a942c980a38016283204ac00b1a5e3bd42a08a308127002c43f409180163f8a028c1c30675011e53e84fe803b0ea41ac81c903be0b045e98aad08e9005e076801c8017005c0058728803b38e430582a6802f014400b80930186033c4a2805101c6028c00b8093018600742a8833e803b024c4584017802e0254051805101c60acc42f401780a2005c05180cf14ee014400b80cf1071005e02880e301460ecc00e804719b60acc00b8826808f038c00e86db0fc6038c00e86db008e044c1d980cf0e22338c5398a6b10d2005c5b383590582315404840478a6e036200ec01d008e0acc40740d9a0a6217a051c05101c6033c00585550146024c061893b115e0364364905d13ba0fac4e940d980a2002c29989da8147014400580a3012a2782051c05101c6033c00580a30a9e03641d082cd0515028e028800b01461b6c02388ae81b30364005890d00a2336c14840d980160144067853701b102fe05f8ad681b321c44aa89bd100e19f2044c87b05722662028c051001615543c1862f15920a94028c05101e2022466d80d881e302240e881d30546014406c80bb073614dc00585550c423d6c3b48111068e0f943a483af06de1ac416a820504fe19ac2f685eb150e226c07888b483a7002c4438fe71171074604980898652014604480d90a6e01440e886f70ee507467ad87430546014404480d90736011c005889f1176161c06c800b0aaa0744113889683a307041f581d28113011c0058555059e0a8c07f83eb03d10146023800b0aaa14dc0288887054607444458621068e2b2431f8719110901460448d510112002c12e804700a2081c6c9862115be202a103cfc91025022604490230112011c167800b05a23df40f4c361115a2bba0e9c8a505e622ca0e8c1e9110d0226023800b073601441bf81d080a3011c44780471b26227a005c08904ba01440448ac500a2022400580a7874a38e430581d31a56180c103841880a3029c0288291065e14dc00e8089128a162482e871513ae1a54034815b06690a46023801d1161) (ReplayFast.packedGroup 6 0x19a413881130c4209d440b834d012220e40088827026a15140508f1510d1028613881130c4209d440b80911072004441381350782024c800909f06360f741d288470142088a13ac27504e2044a13ac091107233bc4348a4510fa004441381f910f5088e83088768123024c048827d04463f9c43d409190e20ed4048881704460b3c0288fd7104d0246111827510fa056c13c8871068a024213cc27510fa056c2a9822301263b5c84f88270c5e0a8a13ac09304f221c413a827d9dae209a13ac27504f221c4049827b8cd2362a048c621072a409429380910d8909e61a983b5049509d64348343074215ec43d42238226088c138887084470ed408980930446209c7b1881706a6092a138c09304ab0e8c776425187563afc114872f14ae37f2125d03710f509261da8fd68447088c36283511b45088e6738ee910f50516527854916de05143c7421d8db220520ddc39320c506661c990a483172b9430a87328313043c0dd417b95de044a0bac12f063905c62a387c714b105762b98fb481eb151c1b940eb8912257a064c8e90bce245a059c15b02ba252a053ca791486064454140918a2a3c32008c3c10dbe0044367809280230f040088199148a0e9c07c88f3002202441e08d850fd640e2048c6cf01220ab40b140919cee1b3c07a82da806b00d4019841a80233b5407f8015014e4004547809101d60e9c56980c90022075a048c3c1074e0f641e08d85074e0f0405380b31daa03fc00a8d510d9e39dc02d8785012209b43ac88f30a1e2c6a075c0a71daa03fc00a83c120423612059c1990165029e1e08d851daa03fc00a817502f61c8476a80ff002a05d40bd851901321b3c075841b0f0a37cc053413b97ea2c440cb8b90814f143c0c58357014d03ae0bd8ed501fe005436780eb0b6e029a059c97703ad00461e08e7700223612053c50f06de1dfa048c3c1074e070c6c28127071501d612a837480830d4c187400387520e2c1478003016609ea015cf2d005638fc0058f9301223c44252402b808200ac03d80a680572c0c020802b0b36167c1b781fe80571754020802b0ba21d1470e841f1b9e294410e84a5012101061ae8f2d001500ae0158171034e059c09d402b80ea00ac124811b023202cc05b80e701c2007c54581e506e2133c0c482511eb2004c10a83790082092c4d7822306de0dfc5af823518e5094626781b10a9a1fd210ac4cf1eb2004c1bc827c831301d408c80e7023609c413c827701660924070801f06e2133c0f2802b04421754314836f046101d603d85d506fe0622015c24905ee3c6c0378075090608542bb8585059609443e88f590e8e00aa128c2491e36120c10a84d104ea01bc165838903e22c1410e421585ee094478d807505ee02ec2b982150826359a13dc3791e5d085678d807504ea15cc10a806f017607c423382490a460b3410e83a504f60e141c083d90713069c20442cd884a174c2df84ae84a31fe405d8251093d09d605d811b049202ec08b80e101ce0ea41be846700f601d424182cd1b363c9424e85231a363a14711827505eb0f0c00542cd8176127c39a82519d4a417a013c02704a10b26229907884a310ec2fe41898366308a0b9c18f03962e2a089c25113ea044c0b98945031223fc36789e1072a27cc29e81690c3e3bac4eb8749078e1d4c37a8dfd03320eb4682817512f604bc3a086ab0572217a128c9f30592094445882cd11fe053c09b85f70c3e2e8a166c173128a3df4164825102261b3c2fb88ad06c2187c64142c984a222c40b98945022619a44f089f31efa421c4eb418984a20624458425182e62514128885f059a0b244f042cd85ea05cc4a282cd13c20f041c48db9010d0e262b58112859b05cc4a2825110be0e244fa8d6b05990e260b9894513e633bc0b489d684a305cc811894482e705cc12882f58cd2044a128c38912f6044c12888ff20c20bd44f643898ffa044a005c00b0add0266005809886ff002c516437b80163ffa1b7c00b13e10cfe0058fbe809b002c026433b8016351a19bc00b10090cd600584c6865f002c5134329801628fa190c00b12cd0c3e0058a2285e7002c46542ef801622fa16ec00b09850b6e00589d085ab002c51b42d1801628f2128c00b13ee3b5c12842c99aa20b320b9c17304a30b4416a89e082e727cc4f082d1076a0b2400588ff13c227dc81b82511f320cc409788b1022a141c0b942d5801627dc2a48a51056a25ea168c9e10576217a166c2b313510b264f083b513ae0cf481b89f28407080c613426384c62fea15ecb1703222e5a0b6c16d10bd0a9e045810f1fc90a962a48cf900a10a8e1a6814a808f18fc02342958c76181a148c5051ba90a2e2a9815b21261a943228fa8851312ac333425f80b210a212ec4a91d4508a62a48a68843b002c08a890b143e002c4ef8d130ada1d22103c2551f9d0816005891c822b0ad408a41e989c600020efc07b0ba9045608a81df068e0e3c48d81bf1a261d0c3a786b50d96368c4b28cef1db237f45058789139e055c15f82891dbd077e08a81df1a261d2437a879f0e861ad40f48cef141237f431a821c83d30d1c0ef8d130e9e1b2c6d187490dea1e7c4b141df91d23cb40e9c2af11e9051e81b8007876a15141c98da30a4e001c3614115a04625141da89f3020f0d4481b40f1802a03fc7bc80f11eed040e32d825f0e8d)) (q (ReplayFast.packedGroup 6 0xc3c1ca803501460ec415f8333037a081405b816300e61d0c3a486b105560b6c76c832103821aec132862505a102de01a80a3016e0eb40eb817505a106f618782cf0396151408a87650ed20c820bbc03501460f0c3f482050742348468f8113057e344c31087490d62092a06cc11300e73bd4168404188de29f40bb4035806a01040898073061e0d1c5774035806a0bcc06c85930409036602081131fce0b42020c041022202441798c29065203640d2c007061d036601a8ea905e502be1a6811280e701cc187835b006a0bca050c6c50d323f34168407381b2028419083d1015e0694179866b1b160ca40398114834b02841908331072a0f443ca83eb065102be0508321072a0f441ac866b05e62b546c58328814337f41e8831b1591010601a830f019e01040508321076a40dc1684035806a044c049c1110122024c0fc82048127072c008826701260c8201ac34d15de00d40de82d0806b07ec7e2820500220c841d382cf07a2063c060867505b60cec2a08d2f0e86338c80f83290c7e02bc1fc80b70fb60e1420d8221053a069401a41fb877a352c7e2820483f33e6416841bd8122044408981391f3a1264349418980de0e220c0cb6503f207ec5a341798a161cd403d8189023103060bc808702f238e477e8ec90632083c62c83e30baa115406041799c72196c0bc83191a0d05e671c865b037900d61d3835b062e05e40c086ab03ae17dc1b78ddf006a07fa101c5f70405083e1868ec30acd00de1078cf5006e046a125c37b0721052e0898135029509266e78568813f027404f88e8848714ec16842238646314c333421b97822d8c0c88ba083f710cc5ac41f9887e0ce20fac5230ac907c61d482de83a33e4420941c9889e17520ccc3c905e1064e31387e707be2cda0bfcbb102fe2c42053c725014d05fe0c88b9082fb3a8c710417b800e28ea06bc72f01ae1c5a0b6c5250ad105a608a881082bf14942b241479eaa3bda0a1c50701872434003891a81273b241aa820505a2187c00d8541031e078448281590126030c12d81d102c5030e1d182db0fa6086c05780b70836050c17582e717761f347c48230815f0aa40b1409387861fa200dc01b0126044a00dc147142e0cec1e1801a8127051c50b82d51dae245c06180990f161a6c3588093140a02bc3128a328127051c50b82d502be40040ab8ed7122e427c31780c3013209ec51a834d0125057e16a8147142e3b5c48b909f0c5e030c04c895f02be044c3c586970d6a0c1c502827b146a154c0ad82a282bf030c04c82d5028e285c76b891712be0e8419d83db140a16c4519414782be27140a382b30121057e1ca815f146a030c04c8ad51aa2257a0afc15f140a030c04c835314662ecc81b8113076a05fc4af4165818602647cc8a32828f28cc0618099028e428c4af414782ca030c04c82d51efa37f43978a0502ae05f406b8199122e14ec2a485fb0225030e0a382d501863d4c089414782da28d450b8351028e28140b48a32828f0b5406181131ec6245c0c78cef12be0ed42a9814682db030c0898a17185228140afc3b1067a40dc51940c3859e030c0af4165800e28d20afc2d5142e05ec167816d02be05920bdced7122d05b61a5811282bf030c50b835b02f5030e08982d502be030c48b8549000e3bdc51a415f85aa057c677895f076a0f441528fd7122d057e0af8a3505aa0f441528917140a07e45194165940a1dec519415f85aa0f4404882a5122e0acc4e283cd1eee09244af40c38226072c08a8fd7075e0ed47bb895e803b15141c983210dd22274283850b12ca258c4ac84cb1dd6187c0b4874912961bd433c81fb09ae1944089843906b22fba003c01d0aa6057c0c780ef000e14fc1c98eeb0e861d34671867b14e20964743400782be063c00e80c301de138408a82cf0aa60d44003415f803a030c07c815f07262b5400e83b5020f041c463415f8202223200ed023018605b40998963003a05a44a5401d91b6138408a83c90c3e0e4c77587490cf21bd41a7812f02be05941ac81930c5e089400e842083270d44778415f86b206e474c850b0c5e064c4ac41338186408c44e896311b6364409b869b0dea0d3a061c1c902da072409980f9039604040f8850b0186408c4b140c3899603e40e5810102be044c78581f52046249c4ac80c312bd07d617c867083e3408c44e41c981f2072c08080ee826704cc6f4816da0460c82099c0f9039604046f4813281df03bc1a8816b876a40dc48c40ef8266057c0b58f0b072a044c1a381f10aea18842fb816d0996420c29e868b01de04bc3a487410dea19e426b865119ea0ad44ca847b048631820b6c2b5133105ae0af8113013219c40979083118d057e7b18267013104ce1e8820505e619ac03987b502c60aac5c782da80e70e541e8866b066e044c1a3862105a201cc2fb84cb21063bc429e868b026603bc0e48ccb0c6218cc3a4867103561bd416a8bc309ae1194231815f06d904060508101212e0c82080c0a1012205ac78585490202076c09784c1084104061d581131fa604020b5d09711b5052e08981391231028681180908127052c28a81f481230284438809110d20cf41d8824a8123024430f887a8123024441c8dfd02d6205c7be887d012605b44138791179d05b6050887106a6024441c81c5039605b45de83b310aa0a6483240a18126) (ReplayFast.packedGroup 6 0x3c409f874103b602c4052858d052d00c6003825104fa408c04c80110bee0d9c0a28030844b043c07ec49f01f9066e24a819a841b09ac00d420b8c4221ca029c2c11e5a0ea41e4837d0236045c7368d1d00a60b44106820b033210046e282250faa0ba4268861885a30ea408b8f2d05a21f3407b858a85a3151c0868dd4859b291c7b48ea102c505de22c81650b3a05da15aced71442152452882b513350a4e1578293160e099458742938486300c1338292859715240ee42c98592092c12d8b4285932d341338c8c851f0a3c6548b5304aa324a15fc4290b8a1982147c28f1912096c59f428f84ce0a3a15bc25d16150ac64c685e700350abe1498b0a826b04d447442ad998a090c65c42ab993a32e41338b5a855330841338b16854b302c610824b18290a8e6058c3104ca308214cceaf1bf6046a10cc2191845080610082991806092c608429984ca09645fe4201981a2ffc1298c18820f151c08c811b00b61a0c23381c71fe903ce08380f3000d041e083889d117a35441004107917a0ed408388bc84af095c1e2829917d104366b387d91b52046a013c10d004d0a7e56d890e800300045f8864718450a762858006802b005407f42959682092c5a542939832028c5ff428f9692092c5a941f79c1e07da13ec27d1aa207ba13ecd5104ea0ac415b897084eb1ff40034203857628720fbc71b065507a635681f6834f27fc0ac89548313151c0b88373088618aa062cdeb018a1e6a076c469011a128203cc1b3000e354c03c81e9036608cc6114079800e069c0d9827d00f607a40c481a7036603fc03c80011bfa080c1ac8635129501e60d38dfd00f601e40c48007034e06cc0d6815f0ad607d432d8275096603b441541e98312001c0d381b30baa01ec22681f509fa03fc0f48f191c3e0d646778095184d06260c481b30baa308c0038189036637546fd82199802099460b418980f60244149818900f60a3c07f8a1d04322f141ac89fe85270cc40d9800703120a4c6ea83b50aca14c40508b3085270aec486428f800e069c0d9827d89d6159213ccab90ac909d668d8e5b06bd062600382a5035a15240ed83790e8206cc05281f5031109c62158334814710f4051426b8976028a133c43b0145099621c80a284bb10dc051425b886a028a12cc4330145095621880a284a710bc051424b885a028a121c43f014508ce2e680a2806b0d5c01a41478a0e051a110c4391a150876757821c828b063c1a4413f827e051210fc3951a1e0f4c47786c50a82313210cca1d02263f9c48641e983d22eba035c06b014507466e681d0841f3a94755820783f2081622181fb8aca001a0fcc547000d027e12e84288137026c04f41ef85760ac44de40898112118405141ed84ba38820ebc95502b628820bdc17b143906fe4aa8a2106d2406207ec0fd003506f612e8510834b11fc00d41939d4204620c5c06f199106062d18da8826b04d409b897482ef0b2420a80b9023505d61aa8351068222ca0b2c45f0302028a0b1c45b0326028a067c3f70147033c051416188f23572079c6e10131033e0798255019e24440b082ef1f320cba0b0c0071ea603ce07785f713ca30f2077c669000d0366233860b1c7238f425980f31011033e05b80a38146284205bced7000d028e05182af1381028e15a89911e5a345a050c09d02c9027e40f809f11f1026e04d868881270d0c30f818b0c9901d6785801680e7354c003406180e60c5c03080751abe37646a68e1b1f0101d6039831700c20a5470540739a7e37fc03a845f00e60c5c10c8157066228ac500863506121ad43998a2b140218d479b8a2880eb0c5c0d38eff030e408c7e040739bfe0c5c2158609030100d616083bd046500ae31081128017017c0a08aec80072a2c0014007801600d4051800704860bca005c1130016001c04982f280170c3c00382f3006a028c84382d0800f001c048807300160d740158025056e058a015c035014601cc005835d02260afc19882051e3e0b42005c007012201cc198803501460c3c1d88111022601441c783d301420812003c0350146002c08982bf00ea08141d081bf0056001c05b8aa706420f341dc829f04a61b0205bc07305b6033c01a80a30016044c03a8205074206fc103400b80e60d74335802b1ece002a03ac07300ea044c1ae87b5061e0ad40b1407585a201cc19880d9016e01d206cc00b0056184456780758c4a14f41cd803501460afc167807306623cf41bd833f05ad00ae30582db00e600ac32d807502260d740054075859e01cc01a835f05523fc40b1402b81b2408c01a80a305b601cc335835d022618841cd82bf076e0cc419081c10056058c1bd807481b30bd433140cf8056058a003c00700e600d471f8f11019e0ca4252821e819f069401a87d3000f00d4039800701463b6419083b904320cc4067862f0f4a0d7408982bf060a1adc3578ce7006a028c08982bf07361884689824b0c220812067c2951af238a41e686631afa140c33583d705260d741fe400784320ca40678073066200d40518635000e0c2418786b706ba339c06c40cf806a028c0ab816103da0c82039c177019e024407782050a8a01cc0898177061e0e5401a80a3076205d47138d0f16621b141358b9f02c505d60bb830f006a0cf405140ef80e6044c0bb830f031e072c17f81ef065203bc190407382ee)))) (q (q (ReplayFast.packedGroup 6 0x2a8c077852f02760d841e481230bc2039c046413b83da02bc5fa401f83da013408d8209042a0134551829d023204ec0bf808b06c2404402d801f062a04a461b8281051214ba10ac04d05aa0a740778ed505f204640bf81070116061c34080cc8413013416a829d20ae37ac0bf41ed853a03ca026c45508a207b422585f7005601320f6c10f0bee00ac07c8cbf199e328c1108b76809b32fc65a8ccf009a2e220f2c00708ce07e475181d083b713b418b41d184a20c5c01f84130aee15cc3d984d2837b15d404c814f02962e420d6c4511bf504b602c826a82570a54133825b191503866598243169903561b387fb06c9029e0d682610531023e0338b510486086a009c0a7096a046402c84b3022e023c019801f0bfe010406a80cd01c2026416b81af035210a40968d1b002615cc1bc8abc81c312d408c8059022e00cc0c7808281ab029c25a811900b2383c71881d0814f029c2ea82990401029e09580e1050212a406a8ea108fa003c05382d70e360c0c2c540a7814e026206ac12b01aa036c0708281008214ac404809f0ae606f4006841103a20334112811a83a30a0477781da837b0a0429580e103d904ae0708281025614a4295812502fa12ba095c66f05020104112866f01b6038408d803b003e071c09540d581b6038414080411516074400f81e501aa19bc092812b9d42085206ac04101c207940e880d501b6007c54582810256082475581bd042b17540b14209842a1442095c04103ca0744545828105ae06d4207812b005217540b18ea11012199a095c5d5023609cc136828102c6006c38d8ea102560e2c1ea817b019e08245ff8243160d082659e823518d10796087827f1d5603f20e8c00d07fd03560708a8b01b60a04020801f02523a8406a85d5043a058a06ac10f04fe37d4755820080ab06a429784ef0252311c3b88054817b2bec57b826515f9010636c80410baa080202ecd6120fa058a020c7510aea17540e8804101e2017416b825f03c9017602080f10baa0744140805d017a0eb40ed8d0104ee082438d80d48413109c71582ae80bb010407885d503a20a0454c805d013f017c04f405d81e233ac2f785a3055e1964048404181de105c0e882810bca0bbc01182091e5a045c08c803304be014470784ed0a5e129c3338041075e01740ba8b7d043e26f210cc02b02962e72104c0e1013d079636c82ae83a31b6452582188373395411f811883470b5c039405185ae068c0dc8051089a303a0dcc2d7034606b62ea82188347068c16b81df0b2201e45f641a385ae077c2c88b69195a098446c8649195d05de5838bdd045e2f220a4c2710da63eb20a3c177048208ac59541038baa107400082d703ea0bd427d81f91c3e040c5b48eab01ea02fc01f8283207209a4423410385ae051c0818fb900f20482081c2d703ea13ec16881e50002040c2ea899308b1051e16b814903ea13f40d180f50243116410440f58b3a0742055c3b10eb9000617a81f903e60bd4000832f05ae02240d681a3028e38ec16b85d680a30b5c028400185ea07e40f980ab05ae0ccc03c8e3b000102ae199807905ae06e417a81f9024207cc055845701e902ae27c80aa86670b5c17a81f906661b647f4833305ea168c0fc86d905ae07d42228e1d09f50cce16b82f503f202242cc87511bca173a197c0431a6d094e39a808b023103d607a8c8f190e096464c40f581ea32941298cb681eb092c1328cac800f03d4003405380a6001a15ac2b5000d0b2e1658006865339ac00343258de2001a0c4c189000d041e083800685230a4400343239cce001a190c6e1000d0c766e8800684df09bc00343179c6e001a0bcc179000d0926124800682e305c40034147828e001a13dc27b000d07460e8800682db05b400341f583ea001a0afc15f000d050e0a18006861f3be400342298452001a14dc29b000d0c361f38006800b0014003430987d2001a183ca67000d0c1684f800685ff418400342f99dc2001a17bcf63000d0bd677b800685e73d0c00342f19dda001a177cf0b000d0bae39c800685d337a400342df9b02001a16dcd69000d0b5e283800685ab141400342d18ad6001a14bc563000d0a062b0800684f3152400341df83be001c6ea807b053208620dbc1b900f206da130cdd5000d095e135805904ad04fe0038467027e0982135c0071baa04346b48257021e344470b4261800e151c7c88d43094202fc792423d800e02e408d86710a8e359c6ea823d0219095e00385471ace043c315410d800e151c2ca862b021e043212ac25504ae2d541328b6084af028c1338cba84ab327c5a082431929094652c800680a3014400342278ad2001a012c007075a152401281da817b09840034025800e009405e8260804b001c785802503860eb412b4209961a303c12a8c0083e71d4473741e3823602ec55a405780ae1cc20bbcb1d046a3102088c58b09462f4205fc039017d038e76b81110bee0dbc03380e2828b0eec0f1413f8a8e0a02090c5a31b8103c61068090817f00fc08d40b1877229ba056c1591de500967b18024814b0b1c1924075823602c408c81b716de017c0bb405184f2401426d4031800e00c4008822700ea315c02840758062089c66d854b002201d41048ebf03b602b4366896a80eb00c40f980bf06ee36141d580310dde04843c64031802200c400380750a92) (q (ReplayFast.packedGroup 6 0xbd4148800102ce09bc081853107da17dc00e88110562331a00ec5f70012027c19880a70e6a025c00e80950dca038200ec009013e0cc40538735012e007437280c91865007600480eb198d004e004815f002635dc71285e88027002404f801306b20bdc053873503be046452b81fb03f202fc0f9818d03ce2bb432f859f0b79004e00481df013e01840538735002a0d7c7ee816f02d207fa004c29d0baa007414e801305ae0034149840d00122a641218a42803b0a7400982d7183200740788a9f001a002414940138352004c14e82d7008200c40d680390b2a32043154031853a080402c829d05ae004c0d9808100660b6c078804e802701340ef807b00de0b5c13580311a22004a018c07b03be17540188200809b2e3c02681df003a3082026c2271bfa013416881f9053a06b403c404d85ae014418784170ea9005600a804c80f3008c2ea82450402097c2e08324809f2fbc72a832d162a3062011c5d5052500561828073053a01e41ad835d004600540d1857d152e0bcc13a85f1042207e407880cb01c9008e039804f0099005603981a3002a0be479e81af0045039681c80e5108d03863108130813f05e4053408b856a03fa031c511014d0086031829d0041018e03182d51d2e022a031c04900c5022e16a809e80c7022c01f851100c6169c20380e114ae0462070c187045207c406fc0cd18c635ba045c03f038a0464045805b14ae1dc416581291c1a03346e58aec80c737ac06f40038236063c2888deb0006411c05d82128007063c28881871bd6110c03187250d220b2c6f080190252001c066826d00060c540c9828104c5037e0838414813f14442798163013e3aba060c09903da098205fc29d03be415a05ec0cb0076094c066400d801a02f2054c5d50c5638f40068c19056e3552043ccab19660994646400d810e096c1218c10801307e40e8830b1e4a02a4006800902f902f660682b7183102e65a18243194102ce0598a0b02b2259205ac16d050d02a624686d8804300fc209857707e63abc08c805b00420c5a04fc48f0232016c0cd4087961e09645844071810e0384038825b16c5021e65e8cab04ba2d5a038c25901c101b66468259194100be08c811700b218b200ec29d0baa00bc00e829d00da01bc0388ea51b5215cc7058bda80e30a7416b806d00e2089414e82d700da01bc04382011a22004c192408785ae0a7412b407180e21d4412f820080e304b4100406d853a0b5c08d811900da058c02f8d1108521714330866700260e0c05d815d03c901b614e801d005e04640368573156208ea036c0bf082500be14e85d5003a00bc026c0ef010d00be00e829d005e3a9414c80bf19da00c408d8119012e02e405487ed009a06d48258387028100c614e8030805f007401782d7053a01b40d481f7040101b616b829d02c61c6c591401d853a007414c81b302320b5c2ea816300be12b400982be809f00740d98023853a0a6408c85d502c612b416f401d864206cc08d80b501760a7400e8ea51e8e001a00ec1b3023602ec0fc8119053a00742f28d01004617540b1815d013d00760d9811b036219c404b8007003a013616b811502f6050c08985791441007614e81b3023633c40d886710232034404b81ab06620b5c1ac81091b0a05ec0a180370a7e1b9400e403782f627fc510815512a900be14e82d7005e00dc132824b1822010614e85d4806f09941fa81b90e36062c0038d11085215fc2b9801b054211fc0678c7120da3332017c29d04ca099c1fa82d701f21794011803708e607e4020811b023200bc0dc871b00be34442148ea116521a0c5ae85ad0b8a0a340948255017a0b74180804f03d21baa017c041023600dc239829d04ce092c1fa818f009a0a3c0368af3005e101426a86d50d1e01c40d58af9023e04f416782d3042e2c62038caf30232046c239818f036a2ccc02d80df023a1a0a036c29d00820fd4026828f04ce092c0d88b3307ea058c2cc8d290c8a04aa026c041006e046c05d8df8808300dc14e83f505ae095a01bc29d0082099413383f505ae00dc5b181b9059100de14e804105ae00dc026875104bd0136132824b196500de14e804105ae06e43688248806337ec09f810c805704fc288401f83da044c1a6829d05aa040403381ed006200ac2fb845100e2007c01b8363009a006c06082ef029e052c03640c180360ef401585f70226289409c80ef1a96053c036c21908fe2e62026c0c1077a07e424f8e890646157c34182ff01da14b416385c6806f03e463b8c7b009a11fc624801b1d1200da018c36700da05ec018853d024900c60bd803102e6030a092c11302f604e40928a2103ae067474e877c824b044c09c81250c7a0ad40b9891a824b04cc4b24101853a03cc00f82d50236046409d8101029e00ec1428279056a0bbc05c81d9053a053c01885f7005603ac0ad8241176d040609d829d01e6007c16a810101e609042fb81250056398c5ea413b853a03cc00f82d50276046408d829d01e6007c16a814f00760a1415a82ef017200c42fb802b01d6056c57f413b8202052c5784125829617dc10c802b004e2e62091c119029e054409287ab04f20bbc166410181f2072c15a82f905de19c408082b0811b2e340cb8bee809b11fc0a4401f853a007c0a78279044e007c14e87cb029e013408d86ab024a075408c82ef04f2) (ReplayFast.packedGroup 6 0x11e00080ca808b0acc0074039952200e201ec27d001d006600c82608073033c5ff40139aa2004a00cc001000e119c00481f9062e3a8c7b580d900fe0062013c343004d00ce270801e80632aac194402f85aa378a015c2d51a9d00a6045891a802f000400a8016804f024c1b48ae480433f1416780e10bee03bc61e401f81662ed200cc2d50151004e0f7800f80020242005c03f0585000e2a9815b026e14fc14583690062418c32281608003004c015800b00660b44000844f1d560c42000c013001600cc08d811900021994256800f0042000a007c04900b90006811800100260264013801f001600cc08d80290922003a005c0270002004c04c902301de00e400c817506ca002a00cc02f07923e1c2ce859f0032046407380f7002607cc5928177034a051a01cc0270032046407380f7005e046c077801f0002004c01584b92046061c6f58de1030a037c1e481271f0e166c2cf8e2d06ce08b2017c0190232039c07b8b028033009c07780010026026400c802f07920d9401c402f807a00bc01580e701ee036c346810f003203bc0008013008a0d941b380530aea03f4755858a808b009c0008013013200ac25c80a5007100f6017802b021e004c22981f301f900be00c802701de00040098099005e182c32e865b00ae03541958039a04600040ba800a803300ac01380ef003e000400984b92046061c6f0818507920b1c00c81c70072045c0178aa10c16196c02b832706ce2f447168e25022100e60138001005612e48118185038e061c1e48077021e088c01c828108aa114402a846d0956066456880fd0b4a38645ed40398056009c8118001030e0f24111810f097206140e382c700ee00f401c844d095a2b4402380fd05da2f6a01ec02b004e408c00081870792088c08780e7097206140e382c701de004c18e865b064e0d9c0298575020a0b8401e845301f900f601390230002061c1e482230b15009e186802a80432c5c6058027186d007e009802b097209e417782e903ba15d400f401383f20bcc11e802b04c20144148817b1f32030a007c0b30025000e60b8003161600ac22a800f049a3062007c02b17de11540e78c19046e2f2c72283e11b4d000e0158067009a013c02f80450232046c02c800f02c6000c02481c503d604040108bd11491003e033811900b6046c0008dff00c200f47408fdd001e2f441ea8e9080c3019c592405980b22eb2022c059175a013403381650242019c030859d164a0114002841480bf017c11a8c6c80bf0164026805f1bfe2ed202fc24f1979000e015804902020b5401085ab00050136000804d00b22eb403381190236295c046405980b2013c0ca8bee80b3019c1208bcb1d6e017c1208bcb00ce01440c8805880bf09045e5815700ce00040b28e9f09e2078c04c405980022e34173812280a307b4015404f80020136060802a805f0464015875f05d500ae2ea80a7009a00cc140800700560004100802f09da11f4750404d852600ae14c80a7000200aa023c4f905c500ce1688c21008e112c05a804708a211546188b710066302a023c03b009e011c1fa8c21049601340434047984200ec02785d5008e01b2027c00109e6018a026c3f505a21154152403b80761754151403b8076011e17f8dfa80830af45da403b807601042e58071162e00242e580a30486325c571804d0012011a026c1db0a2101060208b6305fe1a741548b4280833084020804d04ce302a026c2ff0d390106133803b001202e40208047813219bc0474041807600242888aeb03b601c201dc2ab00760ab45ad403b852e07e434e4037802a03ca019c10b044100c63f282d8802705ec06181bb20c604dc0df400b81662ea2003c0090a21001601880071c1207e4102800b0062001c002846703f207ec00985111d4a1bb4751401380b200e2003c03103f2359c00380590066004c22581fa8027020c0008080800f001c00280131601001e0fc8007006216ec2cc844903f500c671e800b006e001c73a8030806f09840e482610c56002c01b8005160500de0fc81fd0302390a018c62b03f2359c0fe8162800b00c400284c500ca380c71c400580620014704800500621724003859908920982002c037006201940fc82470072359c019803b00fa0014040403b83f200c403280391ace00cc00082610896020a01cc591088e00e40008082806f00c41078012806318ac6298e3c80530bc41d183a50bf22e5c1138279002a026409a82fd0bce06f200ececd04fd004e00382e505b5002e0048260800300240ef8119014e1cd4000816501120c4c174825303ea00540fd81f91d56372c0058013008e296c0b482308027002400a81fb03f2002c1af809e80170024053873503be0464000816501120c4c1748253019a372c75580490015000600481df014e094c08c8735000206dc01d80130282017c130865e802700240538735000206dc01d80d7002604bc0ef8075012e005408a801d0bca001429881690ca61d3433d81cd120e23dc8418908803b002400081b703be029c03a87350076054c0e381f5003a0c5c05e401d802600240ef80a7000201d408a809f036e3a7c39a803b0232005405d80290bee05a432f84ad0cce007418c81fe803b00240ef811901a2005401b40138012029c0af81f50d4e0b42000c00903be029c08c8735002a295c02d801301ba))) (q (q (ReplayFast.packedGroup 5 0xc0798015002e24340e98017002a243471c83510c5e005400b890d1de22462001c0010006001c002818f03c20c24077830504f60c3447a803b009e13d40318b86800f0014014815b06120c1447a862f07763bec48c4005921a0d4c0b5400380060ed41a990972142409403786c70d2a001403580ad01d23f8402289ca800b0d4c81286c519ce1b0c671909700de0ed485081c303c2107416a80190036150479c87691332044c00280e9016203440184005801600b2001c0b7143a14f430f80050e861d2400186950dea19e40378007075a0eac4c68113015e012c09c84410e0e082c0d0862f099200ac051400799c628740f080190036002416a80070922069c0cf865100ce172c7f440079fc218fc4de8307009e0512002c0b7143a187c29e81c3038207847d18eeb1dea3e844c6838d0226179473e801b000e0024016800b0116154c00284cb0d4608e43798b208017107416a863f09f631f402e85008013021c01c4007816e2874775836b03c203a40d380270c5e38e403b89bc800b000c84b8a6b0b66016c4ff80d1137a182c0128e17131a3ce400d400382b61d2434a8068800300040e58003000a0024003826100090026130846703f2200c004801d004602a42138ea300c2290c54c800b00ad00760fc807d1c86060416d40058396011c03f808716d5000e00081cb00060014023801d00f2385c3058074803b2adc002c30d00de001412885530742070400d8543009a01645b58b6d0d3e11dc2908a24800b1f042ba81f905b6081c4004003800607e400a81cb03c203bc6bf830d05a218040378037010a17c40ad87d901062ed2001c0150132006c0268305061a18bc037808d144a1772000c1e1000a000400e8015074a02640018f991f8a0c240778305061a01bc4e189e902b6016c5da86a3030e0c7c18d898e800701b434b830919c6005404c830d00de000c02d89ca803b001400e4001800a000400ec071003601b434f874f07423bac50e4001802a02641d281cb00a61b5c04480010039022603580871615014e011801500a5018631582610046018424b808903c902360ad855321260da40b04089948601ac079401983860a4400c400f81c6003a000c001018d021e106800e80d301a4007408580020622041c00101890206101800e80ff0284007407d80020bea035c06b001d01ee000809a80f300040b84077858a003a03ac3f1001d01c615d800e80df000407f406d974a003a032d039001d018e000818280c303ec007405f8002403202ec0011da1016e539800e80b319b400740578b6a003a02ac0011b8d014e000808480a30ae4007404f81a6003a026c09d001d) (ReplayFast.packedGroup 3 0x2600380030012002e0078b1680130024005806f00060d5c0c78fc31ada4004019400b831e000c1d18c6500123f0c6f08cdf006a007a004c00900d6001c2ea823316c50026003818f001219fc14d4009800e0024021829a8013063c0a6802e800f000c05b8001000e258c00080071f32236a003c0030782400473b8011031e03bc182800509ea089c0fc82a70042017c1ed831b1a9203bc00883210aea41fc03d8b78800b01cc001c0010006004c4b18009000e236c00281c30756428402882c11586106449340098002004c4b180071766044a003c00100262552002c00112aa02ac48240038a3a0a7c04040018002)) (q (ReplayFast.packedGroup 2 0xbe40c78005001a39dc800800705aa4084007832100a9001e2ea823300d6001c587400d801e0014003801105aa01ac0118a43007e03d4024808903ca0032008c00b0012001c001818f030e03bc020400f800e0192005c00b0006002417c80210225002e76480028013000c077818f0012053c003800b0005) (ReplayFast.packedGroup 0 0x3d000600040388954800700dc00580030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24372 : (runProg 6 (evenMask 217) (s24372,get4 s24372 0) p24372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h24 h44 h56 h60 h62 h64 h80 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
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
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4679 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5668 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R (R (R Z7446 u16 16) u44 44) u80 80),Z1735,Z1735⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨(R Z190 u84 84),Z4904,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1145 u88 88),Z6226,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1937,(R Z7716 u44 44),Z1937,Z1937⟩,Z3351⟩,⟨⟨(R u24 Z359 24),Z5129,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1380,(R (R Z6779 u16 16) u80 80),Z1380,Z1380⟩,(R Z2240 u111 111),Z3722⟩,⟨⟨Z558,(R Z5447 u106 106),Z558,Z558⟩,⟨(R u93 Z1490 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2513 113),Z4134⟩⟩,⟨⟨⟨Z35,Z4756,Z35,Z35⟩,⟨(R Z983 u84 84),(R (R Z5739 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1798 103),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z267,Z4957,Z267,Z267⟩,⟨(R Z1197 u88 88),(R (R Z6329 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1974 u104 104),(R Z7758 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3460⟩,⟨⟨(R u65 Z434 65),Z5210,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z6805 u64 64),Z1404,Z1404⟩,(R (R u45 Z2312 45) u61 61),Z3773⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5510,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z7282 u64 64),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2553 113),Z4235⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4802,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z5954,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R Z1840 u44 44),Z7496,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R Z3049 u124 124)⟩,⟨⟨Z292,(R (R Z5017 u56 56) u120 120),Z292,Z292⟩,⟨(R u93 Z1281 93),Z6430,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z7820 u44 44),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3596⟩,⟨⟨Z488,(R Z5240 u106 106),Z488,Z488⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6846,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u62 (R u45 Z2337 45) 62),Z3868⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5547 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),(R Z7387 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2613 113),Z4451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4838,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,(R Z6070 u104 104),Z1091,Z1091⟩,⟨(R Z1870 u104 104),Z7558,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R u103 Z333 103),Z5090,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1344,(R Z6622 u104 104),Z1344,Z1344⟩,Z2189,Z3653⟩,⟨⟨Z531,(R Z5292 u106 106),Z531,Z531⟩,⟨(R Z1462 u124 124),Z6872,(R Z1462 u124 124),(R Z1462 u124 124)⟩,Z2473,Z4016⟩,⟨⟨Z724,(R (R Z5604 u56 56) u120 120),Z724,Z724⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z7416 u16 16) u44 44) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2726 113),(R Z4595 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R (R (R Z5689 u56 56) u106 106) u120 120),Z908,Z908⟩,⟨Z1751,(R (R Z7451 u16 16) u80 80),Z1751,Z1751⟩,(R u103 Z2832 103)⟩,⟨⟨(R u1 Z195 1),(R Z4914 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1149 24),Z6270,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1948,Z7738,Z1948,Z1948⟩,Z3375⟩,⟨⟨Z366,Z5142,Z366,Z366⟩,⟨Z1384,(R (R Z6784 u16 16) u80 80),Z1384,Z1384⟩,Z2277,Z3737⟩,⟨⟨Z562,Z5458,Z562,Z562⟩,⟨(R u93 Z1496 93),Z7164,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2518 113),Z4151⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R (R (R Z5770 u56 56) u106 106) u120 120),Z988,Z988⟩,⟨Z1815,(R (R (R Z7472 u16 16) u44 44) u80 80),Z1815,Z1815⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z277,Z4974,Z277,Z277⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u103 Z2016 103),(R Z7773 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3489⟩,⟨⟨(R u65 Z447 65),Z5222,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z6812,Z1409,Z1409⟩,(R u109 Z2322 109),Z3818⟩,⟨⟨Z600,(R (R Z5517 u56 56) u120 120),Z600,Z600⟩,⟨(R u93 Z1531 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2557 113),Z4327⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1005 20),Z5986,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1852,Z7519,Z1852,Z1852⟩,(R u60 Z3067 60)⟩,⟨⟨Z296,(R (R Z5043 u56 56) u120 120),Z296,Z296⟩,⟨(R u93 Z1293 93),Z6510,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R Z7830 u44 44),Z2083,Z2083⟩,Z3618⟩,⟨⟨Z499,(R Z5251 u106 106),Z499,Z499⟩,⟨(R u20 Z1427 20),Z6853,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u109 Z2359 109),Z3876⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5567 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7401 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2617 113),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4845 u56 56) u120 120),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u24 Z1108 24),Z6090,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1905 109),Z7591,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u127 Z3300 127)⟩,⟨⟨Z340,(R (R Z5098 u56 56) u120 120),Z340,Z340⟩,⟨Z1348,Z6658,Z1348,Z1348⟩,(R Z2212 u44 44),Z3675⟩,⟨⟨Z543,Z5418,Z543,Z543⟩,⟨(R u29 Z1468 29),(R (R Z6936 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R Z2485 u80 80) u104 104) u111 111),Z4032⟩,⟨⟨(R Z748 u16 16),(R Z5618 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7421 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2757 u56 56),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z931 u84 84),(R (R Z5713 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1761,(R (R Z7455 u16 16) u80 80),Z1761,Z1761⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z232 65),Z4923,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,(R (R Z6309 u16 16) u80 80),Z1186,Z1186⟩,⟨Z1960,(R Z7742 u104 104),Z1960,Z1960⟩,Z3432⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5153 u56 56) u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1390,(R (R Z6788 u16 16) u80 80),Z1390,Z1390⟩,(R (R Z2292 u106 106) u124 124),Z3758⟩,⟨⟨Z567,(R (R Z5469 u56 56) u120 120),Z567,Z567⟩,⟨(R u29 Z1502 29),(R (R Z7197 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2525 49),Z4171⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z993 20),(R Z5797 u106 106),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1822,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1822,Z1822⟩,(R u60 Z3002 60)⟩,⟨⟨Z284,(R (R Z4987 u56 56) u120 120),Z284,Z284⟩,⟨(R u24 (R u20 Z1207 20) 24),Z6366,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R Z7781 u44 44) u64 64),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,Z3566⟩,⟨⟨Z466,Z5226,Z466,Z466⟩,⟨Z1413,Z6829,Z1413,Z1413⟩,Z2329,Z3854⟩,⟨⟨Z607,Z5527,Z607,Z607⟩,⟨(R u29 Z1554 29),(R (R Z7302 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2578 49),Z4351⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4819 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1009 20),Z6006,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1859,Z7533,Z1859,Z1859⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z300,Z5061,Z300,Z300⟩,⟨Z1323,(R Z6542 u44 44),Z1323,Z1323⟩,(R u109 Z2128 109),Z3633⟩,⟨⟨(R Z509 u106 106),(R Z5261 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z6857 u104 104),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u45 Z2386 45),Z3881⟩,⟨⟨(R Z695 u16 16),(R (R Z5577 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,(R (R Z7406 u16 16) u80 80),Z1606,Z1606⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z4535⟩⟩,⟨⟨⟨Z174,(R (R Z4855 u56 56) u120 120),Z174,Z174⟩,⟨Z1131,Z6130,Z1131,Z1131⟩,⟨(R u109 Z1917 109),Z7618,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3323⟩,⟨⟨(R u103 Z344 103),(R Z5108 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1355,(R (R Z6749 u16 16) u80 80),Z1355,Z1355⟩,Z2223,Z3707⟩,⟨⟨Z547,(R (R Z5427 u56 56) u120 120),Z547,Z547⟩,⟨(R u29 Z1475 29),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2505 49),Z4087⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5633 u106 106),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4608 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4751,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R Z5732 u106 106),Z936,Z936⟩,⟨(R Z1787 u39 39),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2942 u125 125)⟩,⟨⟨Z255,(R Z4930 u106 106),Z255,Z255⟩,⟨Z1192,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1192,Z1192⟩,⟨Z1970,(R Z7748 u44 44),Z1970,Z1970⟩,Z3452⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z5174 u56 56) u106 106) u120 120),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1395,Z6797,Z1395,Z1395⟩,(R u45 Z2301 45),Z3762⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5490 u56 56) u106 106) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1506 29),Z7254,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2549 113),Z4203⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4780 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z997 20),(R Z5838 u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1830,(R (R Z7484 u16 16) u80 80),Z1830,Z1830⟩,(R u127 Z3038 127)⟩,⟨⟨Z288,(R Z5005 u106 106),Z288,Z288⟩,⟨(R u24 Z1215 24),Z6410,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2041,(R (R (R Z7802 u44 44) u64 64) u104 104),Z2041,Z2041⟩,Z3579⟩,⟨⟨Z475,(R (R Z5231 u56 56) u120 120),Z475,Z475⟩,⟨(R u20 Z1418 20),(R Z6840 u104 104),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u45 Z2333 45),Z3861⟩,⟨⟨(R Z614 u80 80),Z5536,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1565 29),Z7321,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2603 113),Z4404⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),Z6050,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u104 104),(R Z7546 u44 44),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z329,Z5067,Z329,Z329⟩,⟨Z1333,Z6578,Z1333,Z1333⟩,(R Z2158 u44 44),Z3641⟩,⟨⟨Z518,(R (R Z5273 u56 56) u120 120),Z518,Z518⟩,⟨Z1442,(R Z6863 u44 44),Z1442,Z1442⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3991⟩,⟨⟨(R Z719 u80 80),Z5599,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2682 49),Z4556⟩⟩,⟨⟨⟨Z182,(R Z4884 u106 106),Z182,Z182⟩,⟨Z1141,(R (R Z6174 u16 16) u80 80),Z1141,Z1141⟩,⟨Z1928,Z7702,Z1928,Z1928⟩,Z3333⟩,⟨⟨Z353,Z5118,Z353,Z353⟩,⟨Z1359,Z6770,Z1359,Z1359⟩,Z2235,Z3715⟩,⟨⟨Z554,Z5438,Z554,Z554⟩,⟨(R u93 Z1485 93),(R Z7030 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2509 113),Z4104⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5654,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,(R (R Z7442 u16 16) u80 80),Z1729,Z1729⟩,Z2787,(R (R (R Z4659 u56 56) u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4680 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5674,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R (R Z7447 u16 16) u80 80),Z1736,Z1736⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z191 u84 84),Z4908,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1146,(R (R Z6234 u16 16) u80 80),Z1146,Z1146⟩,⟨Z1940,(R Z7731 u64 64),Z1940,Z1940⟩,Z3352⟩,⟨⟨Z360,(R Z5131 u106 106),Z360,Z360⟩,⟨Z1381,(R (R Z6780 u16 16) u80 80),Z1381,Z1381⟩,(R Z2241 u111 111),Z3724⟩,⟨⟨Z559,Z5449,Z559,Z559⟩,⟨(R u93 Z1491 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2514 113),Z4139⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z984 u84 84),(R (R Z5743 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,(R (R (R Z7468 u16 16) u44 44) u80 80),Z1800,Z1800⟩,(R u60 Z2962 60)⟩,⟨⟨Z270,(R (R Z4962 u56 56) u120 120),Z270,Z270⟩,⟨(R Z1198 u88 88),(R (R Z6330 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,Z7760,Z1975,Z1975⟩,Z3462⟩,⟨⟨(R u65 Z440 65),Z5211,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z6808,Z1406,Z1406⟩,(R u109 Z2314 109),Z3810⟩,⟨⟨Z593,Z5512,Z593,Z593⟩,⟨(R u93 Z1527 93),(R Z7291 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2554 113),(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4804,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R (R Z5970 u16 16) u80 80),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1846,Z7498,Z1846,Z1846⟩,(R u60 Z3054 60)⟩,⟨⟨Z293,Z5023,Z293,Z293⟩,⟨(R u93 Z1286 93),Z6434,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z7821 u44 44),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,Z3614⟩,⟨⟨Z491,Z5242,Z491,Z491⟩,⟨(R u60 Z1423 60),(R Z6847 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2338 45),Z3873⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5552 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z7396 u64 64),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2614 113),Z4452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4840,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R Z6074 u44 44),Z1095,Z1095⟩,⟨(R u45 Z1879 45),Z7578,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z334,Z5091,Z334,Z334⟩,⟨Z1345,(R (R Z6626 u64 64) u104 104),Z1345,Z1345⟩,Z2209,Z3656⟩,⟨⟨Z539,(R (R (R Z5294 u56 56) u106 106) u120 120),Z539,Z539⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6873 u64 64),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R (R Z2482 u104 104) u111 111),(R Z4023 u106 106)⟩,⟨⟨(R Z745 u16 16),Z5608,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7417 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R Z2731 u125 125),(R Z4596 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4734,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5694 u56 56) u120 120),Z926,Z926⟩,⟨Z1757,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1757,Z1757⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨(R u65 Z221 65),Z4915,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1154 24),(R (R Z6294 u16 16) u80 80),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1949,Z7739,Z1949,Z1949⟩,Z3384⟩,⟨⟨(R u24 Z369 24),Z5143,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1385,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1385,Z1385⟩,Z2286,Z3739⟩,⟨⟨Z563,Z5459,Z563,Z563⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7191 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2519 113),Z4155⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4770,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z5775 u56 56) u120 120),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1818,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z1818,Z1818⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z281,(R (R Z4975 u56 56) u120 120),Z281,Z281⟩,⟨(R u24 Z1203 24),Z6350,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2019 103),(R (R Z7775 u64 64) u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3496⟩,⟨⟨(R u65 Z452 65),Z5223,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,Z6813,Z1410,Z1410⟩,(R u109 Z2324 109),Z3821⟩,⟨⟨Z601,Z5523,Z601,Z601⟩,⟨(R u93 Z1532 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2558 113),Z4334⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4814,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z5990,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1853,Z7522,Z1853,Z1853⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z297,(R (R Z5047 u56 56) u120 120),Z297,Z297⟩,⟨(R u93 Z1299 93),Z6518,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),(R (R Z7831 u44 44) u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3619⟩,⟨⟨Z502,(R (R Z5254 u56 56) u120 120),Z502,Z502⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6854,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u109 Z2364 109),Z3877⟩,⟨⟨Z671,(R (R (R Z5568 u56 56) u106 106) u120 120),Z671,Z671⟩,⟨(R u93 Z1593 93),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2628,Z4519⟩⟩,⟨⟨⟨Z159,Z4850,Z159,Z159⟩,⟨(R u24 Z1111 24),(R (R Z6110 u16 16) u80 80),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1906 109),(R Z7606 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R u103 Z341 103),Z5102,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1349,(R Z6670 u64 64),Z1349,Z1349⟩,(R Z2213 u44 44),Z3689⟩,⟨⟨Z544,Z5420,Z544,Z544⟩,⟨(R u29 Z1469 29),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R Z4035 u56 56) u120 120)⟩,⟨⟨Z767,Z5619,Z767,Z767⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2770,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4740,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),(R Z5718 u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1762 u106 106),(R (R Z7459 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z233 65),Z4924,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,(R (R Z6310 u16 16) u80 80),Z1187,Z1187⟩,⟨Z1967,(R Z7745 u104 104),Z1967,Z1967⟩,Z3433⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5158 u106 106),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1391,(R (R Z6790 u16 16) u80 80),Z1391,Z1391⟩,(R (R Z2294 u106 106) u124 124),Z3759⟩,⟨⟨Z568,(R Z5474 u106 106),Z568,Z568⟩,⟨(R u29 Z1503 29),(R (R Z7199 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2528 49),(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4775,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R (R Z5798 u56 56) u106 106) u120 120),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1824,(R (R Z7480 u16 16) u80 80),Z1824,Z1824⟩,(R u60 Z3007 60)⟩,⟨⟨Z285,Z4991,Z285,Z285⟩,⟨(R u24 Z1209 24),Z6378,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z7786 u64 64),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,Z3570⟩,⟨⟨Z469,(R Z5228 u106 106),Z469,Z469⟩,⟨Z1414,Z6830,Z1414,Z1414⟩,(R u45 Z2330 45),Z3858⟩,⟨⟨Z611,(R (R Z5528 u56 56) u120 120),Z611,Z611⟩,⟨(R u29 Z1555 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2586 49),(R (R Z4355 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4821,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,Z6034,Z1042,Z1042⟩,⟨Z1860,Z7536,Z1860,Z1860⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z308,Z5062,Z308,Z308⟩,⟨Z1327,Z6546,Z1327,Z1327⟩,(R Z2133 u106 106),Z3635⟩,⟨⟨(R Z510 u106 106),Z5262,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1432 60),(R Z6860 u104 104),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2395 45),Z3975⟩,⟨⟨Z696,Z5587,Z696,Z696⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7407 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R Z2678 u84 84) u124 124),(R (R Z4539 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,(R (R Z4864 u56 56) u120 120),Z176,Z176⟩,⟨Z1138,(R Z6138 u104 104),Z1138,Z1138⟩,⟨Z1924,Z7620,Z1924,Z1924⟩,Z3325⟩,⟨⟨(R u103 Z345 103),Z5110,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1356,Z6755,Z1356,Z1356⟩,Z2224,Z3708⟩,⟨⟨Z548,Z5434,Z548,Z548⟩,⟨(R u29 Z1477 29),(R Z7011 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2506 113),Z4088⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (R Z5634 u56 56) u106 106) u120 120),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7438 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2783 u120 120),(R Z4651 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4753,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z941 20),(R Z5733 u106 106),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1788 u39 39),(R (R (R Z7463 u16 16) u80 80) u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2946⟩,⟨⟨Z261,Z4931,Z261,Z261⟩,⟨Z1193,(R (R (R Z6321 u16 16) u44 44) u80 80),Z1193,Z1193⟩,⟨(R Z1971 u104 104),(R Z7751 u44 44),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3454⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5179 u56 56) u120 120),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1396,(R Z6799 u44 44),Z1396,Z1396⟩,(R u45 Z2302 45),Z3763⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5495 u56 56) u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7265 u44 44) u104 104),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2550 113),Z4219⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z998 20),(R (R (R Z5839 u56 56) u106 106) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1831,(R (R Z7486 u16 16) u80 80),Z1831,Z1831⟩,(R u127 Z3042 127)⟩,⟨⟨Z289,Z5006,Z289,Z289⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z6418 u104 104),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2043,(R Z7806 u104 104),Z2043,Z2043⟩,Z3589⟩,⟨⟨Z478,Z5236,Z478,Z478⟩,⟨Z1419,(R Z6841 u44 44),Z1419,Z1419⟩,(R u45 Z2334 45),Z3863⟩,⟨⟨(R Z616 u80 80),Z5537,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1567 29),Z7329,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2604 113),Z4427⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4831 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z6058,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1867 u104 104),(R (R Z7551 u44 44) u64 64),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u103 Z330 103),(R (R Z5069 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1335,(R Z6606 u104 104),Z1335,Z1335⟩,(R Z2159 u44 44),Z3642⟩,⟨⟨Z519,(R Z5278 u106 106),Z519,Z519⟩,⟨Z1445,(R (R Z6868 u44 44) u64 64),Z1445,Z1445⟩,(R (R Z2459 u16 16) u64 64),Z3999⟩,⟨⟨(R Z720 u80 80),(R Z5601 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z7412 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2708 113),(R Z4563 u106 106)⟩⟩,⟨⟨⟨Z185,(R (R (R Z4885 u56 56) u106 106) u120 120),Z185,Z185⟩,⟨(R Z1142 u88 88),Z6178,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1930,(R Z7709 u104 104),Z1930,Z1930⟩,Z3337⟩,⟨⟨Z354,(R Z5120 u106 106),Z354,Z354⟩,⟨Z1370,(R Z6771 u104 104),Z1370,Z1370⟩,(R Z2236 u111 111),Z3716⟩,⟨⟨Z555,(R (R Z5439 u56 56) u120 120),Z555,Z555⟩,⟨(R u93 Z1486 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2510 113),(R (R Z4107 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5656 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1730,Z1730⟩,(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z4660 u56 56) u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4693 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,(R (R Z5676 u56 56) u120 120),Z883,Z883⟩,⟨Z1737,(R (R Z7448 u16 16) u80 80),Z1737,Z1737⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨(R Z192 u84 84),Z4909,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1147 u88 88),Z6238,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1943,(R Z7733 u104 104),Z1943,Z1943⟩,Z3353⟩,⟨⟨(R u24 Z363 24),(R (R Z5134 u56 56) u120 120),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1382,(R (R Z6782 u16 16) u80 80),Z1382,Z1382⟩,Z2273,Z3733⟩,⟨⟨Z560,(R (R Z5450 u56 56) u120 120),Z560,Z560⟩,⟨(R u93 Z1493 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2515 113),Z4143⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4761 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z985 u84 84),(R (R Z5757 u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1808 103),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u62 Z2965 62)⟩,⟨⟨Z275,Z4968,Z275,Z275⟩,⟨(R Z1199 u88 88),(R (R Z6334 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1976 u104 104),(R (R Z7769 u44 44) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3463⟩,⟨⟨(R u65 Z441 65),(R Z5215 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R Z6810 u104 104),Z1407,Z1407⟩,(R u109 Z2315 109),Z3816⟩,⟨⟨Z594,(R Z5514 u106 106),Z594,Z594⟩,⟨(R u93 Z1528 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2555 113),Z4314⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4806 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1003 20),Z5974,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1847,(R Z7500 u64 64),Z1847,Z1847⟩,(R u60 Z3056 60)⟩,⟨⟨Z294,(R (R Z5025 u56 56) u120 120),Z294,Z294⟩,⟨(R u93 Z1287 93),Z6494,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z7822 u44 44) u64 64),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3615⟩,⟨⟨Z496,(R (R Z5243 u56 56) u120 120),Z496,Z496⟩,⟨Z1425,(R Z6848 u104 104),Z1425,Z1425⟩,(R u62 (R u45 Z2339 45) 62),Z3874⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5555 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2615 113),(R Z4487 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4842 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1096 24),Z6078,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z1880 45),Z7582,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u103 Z335 103),Z5093,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1346,(R Z6630 u44 44),Z1346,Z1346⟩,(R Z2210 u44 44),Z3671⟩,⟨⟨Z541,(R (R Z5299 u56 56) u120 120),Z541,Z541⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z6886 u16 16) u80 80),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R (R (R Z2483 u80 80) u104 104) u111 111),(R Z4024 u106 106)⟩,⟨⟨(R Z746 u16 16),(R Z5610 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7418 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2734,Z4599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z5698 u56 56) u120 120),Z927,Z927⟩,⟨(R Z1759 u106 106),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4917 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1155 24),(R (R Z6298 u16 16) u80 80),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1956,(R Z7740 u64 64),Z1956,Z1956⟩,Z3385⟩,⟨⟨(R u24 Z372 24),(R (R Z5144 u56 56) u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1388,(R (R (R Z6786 u16 16) u44 44) u80 80),Z1388,Z1388⟩,(R (R Z2289 u106 106) u124 124),Z3741⟩,⟨⟨Z564,(R (R Z5460 u56 56) u120 120),Z564,Z564⟩,⟨Z1500,(R (R (R Z7194 u16 16) u80 80) u104 104),Z1500,Z1500⟩,(R u113 Z2521 113),(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4771,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z991 20),(R (R Z5779 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1819,(R (R Z7476 u16 16) u80 80),Z1819,Z1819⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z282,Z4979,Z282,Z282⟩,⟨(R u24 Z1204 24),Z6358,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 Z2022 103),(R Z7776 u44 44),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3498⟩,⟨⟨Z455,Z5224,Z455,Z455⟩,⟨Z1411,Z6815,Z1411,Z1411⟩,(R u109 Z2326 109),Z3823⟩,⟨⟨Z605,(R Z5525 u106 106),Z605,Z605⟩,⟨(R u93 Z1534 93),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2575,Z4336⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4815,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R Z5998 u104 104),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1854,(R Z7524 u44 44),Z1854,Z1854⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z298,Z5058,Z298,Z298⟩,⟨Z1304,Z6534,Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z7833,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3620⟩,⟨⟨(R Z507 u106 106),Z5258,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1429 60),(R Z6855 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R Z2381 u106 106) u126 126),Z3878⟩,⟨⟨(R Z693 u16 16),Z5572,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u60 (R u20 Z2648 20) 60),(R Z4527 u106 106)⟩⟩,⟨⟨⟨Z163,(R Z4852 u106 106),Z163,Z163⟩,⟨Z1127,Z6114,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7611 u64 64) u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3319⟩,⟨⟨(R u103 Z342 103),Z5104,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1353,(R (R Z6716 u16 16) u80 80),Z1353,Z1353⟩,Z2217,Z3690⟩,⟨⟨Z545,(R Z5424 u106 106),Z545,Z545⟩,⟨(R u29 Z1471 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2490 49),Z4051⟩,⟨⟨(R Z771 u80 80),(R (R Z5621 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7435 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2779,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4744 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z933 u84 84),Z5719,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1763 u106 106),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2934 113)⟩,⟨⟨Z244,Z4925,Z244,Z244⟩,⟨Z1190,(R (R Z6313 u16 16) u80 80),Z1190,Z1190⟩,⟨Z1968,(R Z7746 u104 104),Z1968,Z1968⟩,Z3434⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5159,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1392,(R (R Z6791 u16 16) u80 80),Z1392,Z1392⟩,(R u45 Z2297 45),Z3760⟩,⟨⟨Z573,(R (R Z5477 u56 56) u120 120),Z573,Z573⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7200 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2530 49),(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4777 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z995 20) 24),(R (R Z5803 u56 56) u120 120),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1825,(R (R Z7481 u16 16) u80 80),Z1825,Z1825⟩,(R u60 Z3009 60)⟩,⟨⟨Z286,Z4996,Z286,Z286⟩,⟨(R u24 (R u20 Z1212 20) 24),Z6382,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z7788,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,Z3572⟩,⟨⟨Z471,Z5229,Z471,Z471⟩,⟨Z1416,(R Z6838 u64 64),Z1416,Z1416⟩,(R u45 Z2331 45),Z3859⟩,⟨⟨(R Z612 u80 80),Z5533,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2587 49),Z4386⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4822 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,Z7537,Z1864,Z1864⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R Z323 u39 39),Z5063,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1329,Z6550,Z1329,Z1329⟩,Z2156,Z3637⟩,⟨⟨(R Z511 u106 106),(R (R Z5264 u56 56) u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6861 u104 104),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,Z2435,Z3979⟩,⟨⟨Z714,Z5593,Z714,Z714⟩,⟨Z1639,(R (R Z7408 u16 16) u80 80),Z1639,Z1639⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z4553⟩⟩,⟨⟨⟨Z178,(R Z4869 u106 106),Z178,Z178⟩,⟨Z1139,Z6146,Z1139,Z1139⟩,⟨Z1925,(R Z7622 u64 64),Z1925,Z1925⟩,Z3328⟩,⟨⟨(R u103 Z346 103),(R (R Z5111 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1357,(R (R Z6764 u16 16) u80 80),Z1357,Z1357⟩,Z2225,Z3710⟩,⟨⟨Z550,(R Z5436 u106 106),Z550,Z550⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7021 u44 44) u64 64),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2507 113),(R Z4095 u106 106)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5639 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R (R Z7439 u16 16) u80 80),Z1712,Z1712⟩,(R (R Z2784 u120 120) u126 126),(R Z4655 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,(R (R (R Z5734 u56 56) u106 106) u120 120),Z962,Z962⟩,⟨(R u103 Z1796 103),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u62 Z2952 62)⟩,⟨⟨Z262,(R (R Z4933 u56 56) u120 120),Z262,Z262⟩,⟨(R Z1195 u88 88),(R (R (R Z6322 u16 16) u44 44) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1972 u104 104),(R (R Z7753 u44 44) u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3456⟩,⟨⟨Z406,(R (R Z5183 u56 56) u120 120),Z406,Z406⟩,⟨Z1401,Z6801,Z1401,Z1401⟩,(R u45 Z2303 45),Z3764⟩,⟨⟨(R Z589 u44 44),(R (R Z5499 u56 56) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1508 29),(R Z7269 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2551 113),(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z999 20),(R (R (R Z5843 u56 56) u106 106) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1834,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1834,Z1834⟩,(R u127 Z3043 127)⟩,⟨⟨Z290,(R (R Z5008 u56 56) u120 120),Z290,Z290⟩,⟨Z1254,(R Z6422 u44 44),Z1254,Z1254⟩,⟨Z2045,(R (R Z7807 u64 64) u104 104),Z2045,Z2045⟩,Z3591⟩,⟨⟨Z483,Z5237,Z483,Z483⟩,⟨(R u60 Z1420 60),Z6842,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u62 (R u45 Z2335 45) 62),Z3864⟩,⟨⟨(R Z617 u80 80),(R (R Z5538 u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z7370 u44 44) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2605 113),Z4435⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4833,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z6062,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1868,Z7554,Z1868,Z1868⟩,(R u127 Z3246 127)⟩,⟨⟨Z331,Z5088,Z331,Z331⟩,⟨Z1336,(R Z6610 u104 104),Z1336,Z1336⟩,(R Z2160 u44 44),Z3644⟩,⟨⟨Z522,Z5279,Z522,Z522⟩,⟨Z1451,Z6870,Z1451,Z1451⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z4007⟩,⟨⟨(R Z721 u80 80),Z5602,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z7413 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2714 113),(R (R Z4575 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4890 u56 56) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1143 u88 88),Z6190,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1931,(R Z7712 u44 44),Z1931,Z1931⟩,Z3339⟩,⟨⟨(R u24 Z356 24),Z5121,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1375,Z6773,Z1375,Z1375⟩,(R Z2237 u111 111),Z3718⟩,⟨⟨Z556,Z5443,Z556,Z556⟩,⟨(R u93 Z1487 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2511 113),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5657,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,(R (R Z7444 u16 16) u80 80),Z1733,Z1733⟩,(R (R Z2810 u39 39) u56 56),Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4695 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z894 20),(R Z5688 u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1750,(R (R Z7450 u16 16) u80 80),Z1750,Z1750⟩,(R u127 Z2831 127)⟩,⟨⟨(R Z193 u84 84),Z4910,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1148,Z6242,Z1148,Z1148⟩,⟨Z1946,(R Z7734 u44 44),Z1946,Z1946⟩,Z3373⟩,⟨⟨(R u24 Z365 24),(R Z5141 u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1383,(R (R Z6783 u16 16) u80 80),Z1383,Z1383⟩,Z2275,Z3735⟩,⟨⟨Z561,(R Z5457 u106 106),Z561,Z561⟩,⟨(R u93 Z1494 93),(R (R Z7157 u44 44) u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2516 113),Z4147⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4764 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z986 u84 84),(R Z5769 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1809 103),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z276,(R Z4972 u106 106),Z276,Z276⟩,⟨Z1200,(R (R Z6342 u16 16) u80 80),Z1200,Z1200⟩,⟨(R u103 Z2015 103),(R Z7770 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3467⟩,⟨⟨(R u65 Z446 65),(R (R Z5218 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R Z6811 u44 44),Z1408,Z1408⟩,(R u109 Z2317 109),Z3817⟩,⟨⟨Z599,Z5516,Z599,Z599⟩,⟨(R u93 Z1529 93),(R (R Z7294 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2556 113),Z4319⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4809 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1004 20),Z5978,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1848,Z7513,Z1848,Z1848⟩,(R u60 Z3061 60)⟩,⟨⟨Z295,(R (R (R Z5038 u56 56) u106 106) u120 120),Z295,Z295⟩,⟨(R u93 Z1292 93),(R Z6502 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2056 u56 56),(R Z7824 u44 44),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3616⟩,⟨⟨Z497,Z5249,Z497,Z497⟩,⟨(R u60 Z1426 60),(R Z6849 u44 44),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2357 109),Z3875⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5566 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2616 113),Z4496⟩⟩,⟨⟨⟨Z141,Z4844,Z141,Z141⟩,⟨(R u24 Z1107 24),Z6082,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7587 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u103 Z336 103),(R Z5095 u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1347,(R (R Z6649 u44 44) u64 64),Z1347,Z1347⟩,(R Z2211 u44 44),Z3672⟩,⟨⟨Z542,(R (R Z5303 u56 56) u120 120),Z542,Z542⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z6932 u16 16) u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R (R Z2484 u80 80) u111 111),Z4031⟩,⟨⟨(R Z747 u16 16),(R (R Z5613 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7419 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u62 Z2754 62),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z930 u84 84),(R Z5710 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1760 u106 106),(R (R (R Z7454 u16 16) u44 44) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z227 65),Z4922,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1158 24),(R (R Z6306 u16 16) u80 80),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1957,(R (R Z7741 u44 44) u104 104),Z1957,Z1957⟩,Z3417⟩,⟨⟨Z380,Z5148,Z380,Z380⟩,⟨Z1389,(R (R Z6787 u16 16) u80 80),Z1389,Z1389⟩,(R (R Z2291 u106 106) u124 124),Z3756⟩,⟨⟨Z565,Z5464,Z565,Z565⟩,⟨(R u29 Z1501 29),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2522,Z4167⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4772,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z992 20),(R Z5796 u106 106),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1821,(R (R Z7477 u16 16) u80 80),Z1821,Z1821⟩,Z2999⟩,⟨⟨Z283,Z4980,Z283,Z283⟩,⟨(R u24 (R u20 Z1206 20) 24),Z6362,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z7779 u44 44),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,Z3564⟩,⟨⟨Z459,Z5225,Z459,Z459⟩,⟨Z1412,(R Z6817 u64 64),Z1412,Z1412⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3830⟩,⟨⟨Z606,Z5526,Z606,Z606⟩,⟨Z1553,(R (R (R Z7300 u16 16) u44 44) u80 80),Z1553,Z1553⟩,(R u49 Z2576 49),(R Z4343 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4817,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R Z6002 u44 44),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1858,(R Z7532 u44 44),Z1858,Z1858⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z299,Z5059,Z299,Z299⟩,⟨Z1307,(R Z6538 u104 104),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z7834,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3632⟩,⟨⟨(R Z508 u106 106),Z5259,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u20 Z1430 20),(R (R Z6856 u44 44) u104 104),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u45 Z2383 45),Z3879⟩,⟨⟨(R Z694 u16 16),(R (R Z5573 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7405 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R (R Z2675 u120 120) u124 124),Z4531⟩⟩,⟨⟨⟨Z172,Z4854,Z172,Z172⟩,⟨Z1128,Z6118,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7617 u44 44) u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3320⟩,⟨⟨Z343,Z5106,Z343,Z343⟩,⟨Z1354,(R (R Z6733 u16 16) u80 80),Z1354,Z1354⟩,Z2219,Z3691⟩,⟨⟨Z546,Z5426,Z546,Z546⟩,⟨(R u29 Z1473 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2498 49),Z4083⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5632 u106 106),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2781 u120 120) u126 126),(R (R Z4607 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4747 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,(R (R Z5721 u56 56) u120 120),Z934,Z934⟩,⟨Z1765,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u104 104),Z1765,Z1765⟩,(R u113 Z2939 113)⟩,⟨⟨Z247,Z4926,Z247,Z247⟩,⟨Z1191,(R (R Z6314 u16 16) u80 80),Z1191,Z1191⟩,⟨Z1969,(R (R Z7747 u64 64) u104 104),Z1969,Z1969⟩,Z3451⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5161 u56 56) u120 120),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1394,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1394,Z1394⟩,(R u45 Z2298 45),Z3761⟩,⟨⟨Z579,(R Z5489 u106 106),Z579,Z579⟩,⟨(R u29 Z1505 29),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2532 49),Z4195⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4779,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u20 Z996 20) 24),(R (R Z5807 u56 56) u120 120),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1828,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1828,Z1828⟩,(R u127 Z3037 127)⟩,⟨⟨Z287,(R (R Z4998 u56 56) u120 120),Z287,Z287⟩,⟨(R u24 (R u20 Z1213 20) 24),Z6386,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7797 u44 44) u104 104),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z3574⟩,⟨⟨Z472,Z5230,Z472,Z472⟩,⟨(R u60 Z1417 60),Z6839,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u62 (R u45 Z2332 45) 62),Z3860⟩,⟨⟨(R Z613 u80 80),(R Z5535 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1564 29),Z7317,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2602 113),Z4403⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4827,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),Z6046,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u104 104),(R Z7538 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z328,(R Z5066 u106 106),Z328,Z328⟩,⟨Z1330,Z6554,Z1330,Z1330⟩,(R Z2157 u44 44),Z3639⟩,⟨⟨Z512,(R Z5270 u106 106),Z512,Z512⟩,⟨Z1440,(R (R Z6862 u64 64) u104 104),Z1440,Z1440⟩,(R (R Z2456 u44 44) u64 64),Z3983⟩,⟨⟨(R Z718 u80 80),(R (R Z5594 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1645,(R (R Z7409 u16 16) u80 80),Z1645,Z1645⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z4555⟩⟩,⟨⟨⟨Z180,(R (R Z4872 u56 56) u120 120),Z180,Z180⟩,⟨Z1140,Z6154,Z1140,Z1140⟩,⟨Z1927,Z7694,Z1927,Z1927⟩,Z3331⟩,⟨⟨Z347,Z5116,Z347,Z347⟩,⟨Z1358,Z6769,Z1358,Z1358⟩,Z2229,Z3712⟩,⟨⟨Z551,Z5437,Z551,Z551⟩,⟨(R u93 Z1484 93),Z7028,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2508 113),Z4099⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5643 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R Z7441 u16 16) u80 80),Z1723,Z1723⟩,(R (R Z2786 u120 120) u126 126),(R Z4656 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4755,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,Z5738,Z979,Z979⟩,⟨(R u103 Z1797 103),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z263,Z4955,Z263,Z263⟩,⟨(R Z1196 u88 88),(R (R Z6326 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1973 u104 104),Z7757,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3458⟩,⟨⟨(R u1 Z408 1),Z5208,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,Z6803,Z1402,Z1402⟩,(R u45 Z2305 45),Z3767⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5509,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7271 u64 64) u104 104),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2552 113),(R Z4228 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4801,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R Z5853 u56 56) u120 120),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1837,(R Z7494 u44 44),Z1837,Z1837⟩,(R u127 Z3044 127)⟩,⟨⟨Z291,Z5016,Z291,Z291⟩,⟨(R u29 Z1255 29),Z6426,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2048,(R Z7809 u104 104),Z2048,Z2048⟩,Z3593⟩,⟨⟨Z486,Z5238,Z486,Z486⟩,⟨(R u20 Z1421 20),Z6845,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u45 Z2336 45),Z3866⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5544 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),(R (R Z7376 u64 64) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2612 113),(R Z4443 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4834 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1088 93),Z6066,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1869 u104 104),(R Z7556 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u127 Z3255 127)⟩,⟨⟨Z332,Z5089,Z332,Z332⟩,⟨Z1342,(R Z6618 u104 104),Z1342,Z1342⟩,(R Z2162 u44 44),Z3645⟩,⟨⟨Z530,(R (R Z5281 u56 56) u120 120),Z530,Z530⟩,⟨(R (R Z1461 u84 84) u124 124),Z6871,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z4015⟩,⟨⟨Z722,Z5603,Z722,Z722⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2720 113),(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨Z189,(R (R Z4894 u56 56) u120 120),Z189,Z189⟩,⟨(R Z1144 u88 88),Z6210,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1936,(R Z7715 u44 44),Z1936,Z1936⟩,Z3341⟩,⟨⟨Z357,(R (R Z5123 u56 56) u120 120),Z357,Z357⟩,⟨Z1376,Z6776,Z1376,Z1376⟩,(R Z2238 u111 111),Z3719⟩,⟨⟨Z557,Z5445,Z557,Z557⟩,⟨(R u93 Z1489 93),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2512 113),Z4123⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5659 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,(R (R (R Z7445 u16 16) u80 80) u104 104),Z1734,Z1734⟩,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R Z4677 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24372 ok24372)
