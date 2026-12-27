import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s21541 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 963875879145463872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 8265042163909842763828) (lf 61026049777679) (lf 61026049777679)) (lf 12544308438262711230546) (lf 2097388)) (node (node (lf 13758734481) (lf 7084369458605781860368) (lf 13758734481) (lf 13758734481)) (node (lf 93696104730989123407855638) (lf 82472499068936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709622395033) (lf 3375413)) (node (node (lf 118208171548823) (lf 7379562404179991855128) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292335) (lf 11812519974) (lf 12819292335) (lf 12819292335)) (lf 1990851) (lf 3162467)) (node (node (lf 125906229502117) (lf 7084360466799689891884) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 882806693846089784) (lf 119310502125765) (lf 119310502125765)) (lf 15906676909) (lf 774708756708950046))) (node (node (node (lf 2617319431) (lf 123156241842254) (lf 2617319431) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 900819986267308086) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 65426780905495) (lf 3187075)) (node (node (lf 96217938927759) (lf 954842291477528592) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 936856483759947784) (lf 3825655861) (lf 3825655861)) (lf 1827027) (lf 3440961)) (node (node (lf 7896026205551422750854) (lf 7896161310237346398232) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1153027620231119024) (lf 15973351534) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906676901) (lf 3187075)) (node (node (lf 11879637157) (lf 8265006130714777223212) (lf 11879637157) (lf 11879637157)) (node (lf 8560262142083443753096) (lf 1071975470382039128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16577896691) (lf 954849988058832926))) (node (node (node (lf 13356032135) (lf 7822104113566684741648) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 8265060184905422045248) (lf 3691421747) (lf 3691421747)) (lf 8191327264458147414166) (lf 3408145)) (node (node (lf 114910844559503) (lf 8264852997332330070040) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622745) (lf 118756785979406) (lf 12416622745) (lf 12416622745)) (lf 15101321375) (lf 3391821)) (node (node (lf 119309428007049) (lf 810734799580200990) (lf 119309428007049) (lf 119309428007049)) (node (lf 117111747322053) (lf 118760409858116) (lf 117111747322053) (lf 117111747322053)) (lf 16040911015) (lf 878307490117713936)) (node (node (lf 1044931881714614408) (lf 7822230230848925761582) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027432133) (lf 140751448621126) (lf 14027432133) (lf 14027432133)) (lf 1103514964915290292) (lf 918829992434565166))) (node (node (node (lf 13490135177) (lf 7822194185559232315408) (lf 13490135177) (lf 13490135177)) (node (lf 11363716799950966136882) (lf 8265096220299510841420) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 53332287332377) (lf 3227941)) (node (node (lf 1745077) (lf 7822203197156533583896) (lf 1745077) (lf 1745077)) (node (lf 1466539) (lf 118757322850326) (lf 1466539) (lf 1466539)) (lf 140752589668560) (lf 3424599)) (node (node (lf 319523) (lf 7822320294045380313118) (lf 319523) (lf 319523)) (node (lf 963880284776317062) (lf 2097360) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906726091) (lf 878301993096364056)) (node (node (lf 1417261) (lf 954858784151945262) (lf 1417261) (lf 1417261)) (lf 123159329734800) (lf 7986815065) (lf 100066497511478)))) (node (node (node (node (lf 1597575) (lf 1008913531800387648) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594819598) (lf 954862082686828596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 119311307530437) (lf 17249001663)) (node (node (lf 43431850270731) (lf 8264961079325340647440) (lf 43431850270731) (lf 43431850270731)) (node (lf 135802102669463) (lf 11812274184) (lf 135802102669463) (lf 135802102669463)) (lf 1008925627905540248) (lf 3522869)) (node (node (lf 100615985488019) (lf 7896071238244798824472) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564847) (lf 13960003622) (lf 1564847) (lf 1564847)) (lf 7047258181) (lf 3342701)) (node (node (lf 10847144907794593103878) (lf 7822230229749414133804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595147913) (lf 1044936280431722552) (lf 128106595147913) (lf 128106595147913)) (lf 7449960495) (lf 878300893987373086))) (node (node (node (lf 2617434119) (lf 963886881576763476) (lf 2617434119) (lf 2617434119)) (node (lf 11879702701) (lf 954863182198456374) (lf 11879702701) (lf 11879702701)) (lf 119311441748167) (lf 3326211)) (node (node (lf 711647915559436422) (lf 8265096187314162008080) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737953542169) (lf 8560181037701221892104) (lf 35737953542169) (lf 35737953542169)) (lf 6510321749) (lf 3547567)) (node (node (lf 48932092846103) (lf 7084324430306089467934) (lf 48932092846103) (lf 48932092846103)) (node (lf 565315) (lf 107764488110136) (lf 565315) (lf 565315)) (lf 7047274567) (lf 734170311808974864)) (node (node (lf 15637880999) (lf 7822338316140471222316) (lf 15637880999) (lf 15637880999)) (node (lf 15772262603) (lf 1044949475108126776) (lf 15772262603) (lf 15772262603)) (lf 16577880243) (lf 1008893184392585246))) (node (node (node (lf 40133852274697) (lf 6420178585559972954128) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282405043) (lf 7896161332227578953792) (lf 12282405043) (lf 12282405043)) (lf 9076798001593970114710) (lf 3391763)) (node (node (lf 10109185075051814371347) (lf 7084324427007554584600) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 499755) (lf 135249460641806) (lf 499755) (lf 499755)) (lf 1843297) (lf 3539277)) (node (node (lf 1302559) (lf 7084369466302363254814) (lf 1302559) (lf 1302559)) (node (lf 954875284611965122) (lf 13960265798) (lf 954875284611965122) (lf 954875284611965122)) (lf 9076870068535266164902) (lf 963849490866397200)) (node (node (lf 1400875) (lf 7379517380278345973806) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 1153049061244076102) (lf 61028197523471) (lf 61028197523471)) (lf 7986798647) (lf 1008913530592428078))) (node (node (node (lf 1400971) (lf 6715398548333900709904) (lf 1400971) (lf 1400971)) (node (lf 16443154611) (lf 1008923970718318670) (lf 16443154611) (lf 16443154611)) (lf 6510288969) (lf 3211559)) (node (node (lf 30238650343447) (lf 7084360455804573614104) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074925) (lf 7305658333195195957270) (lf 4094074925) (lf 4094074925)) (lf 1892581) (lf 3440987)) (node (node (lf 1400995) (lf 8265060166213724373022) (lf 1400995) (lf 1400995)) (node (lf 48933166964805) (lf 134154915053656) (lf 48933166964805) (lf 48933166964805)) (lf 1071986469458493610) (lf 900803493190197272)) (node (node (lf 1351139264859291684) (lf 8265105211006091182126) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 5839167571) (lf 7852597305) (lf 1008906383028650038)))) (node (node (node (node (lf 1335443) (lf 1008916274136809539) (lf 1335443) (lf 1335443)) (node (lf 105015240155303) (lf 8265105214304626065460) (lf 105015240155303) (lf 105015240155303)) (lf 134704738771141) (lf 140753999085758)) (node (node (lf 43432789811215) (lf 7822284257551779889168) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653869361651925158) (lf 118756383326216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761931) (lf 3522871)) (node (node (lf 118208171532423) (lf 8265042148516679974936) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441187619047702584) (lf 17181229094) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564549) (lf 3506547)) (node (node (lf 15503581351) (lf 7379517379178834346028) (lf 15503581351) (lf 15503581351)) (node (lf 128106595131529) (lf 972886382975057990) (lf 128106595131529) (lf 128106595131529)) (lf 16040911023) (lf 864777994168983582))) (node (node (node (lf 10134560903) (lf 5829855753602429288464) (lf 10134560903) (lf 10134560903)) (node (lf 11879702673) (lf 7527172407557188288576) (lf 11879702673) (lf 11879702673)) (lf 135804250415303) (lf 3514795)) (node (node (lf 783713206178758790) (lf 6641539518842936737816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106115288719541) (lf 8707908112678497615880) (lf 106115288719541) (lf 106115288719541)) (lf 6510338135) (lf 3342661)) (node (node (lf 10268893321) (lf 6641611579735509680158) (lf 10268893321) (lf 10268893321)) (node (lf 1614019) (lf 127555697705016) (lf 1614019) (lf 1614019)) (lf 7986798663) (lf 878288798419763216)) (node (node (lf 15637815461) (lf 963864884029276204) (lf 15637815461) (lf 15637815461)) (node (lf 1679437) (lf 8560181070686570725444) (lf 1679437) (lf 1679437)) (lf 7852679253) (lf 94568939372588))) (node (node (node (lf 9740205143286557491204) (lf 711647911196475408) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308953267) (lf 954873077803106376) (lf 16308953267) (lf 16308953267)) (lf 5973401685) (lf 3359007)) (node (node (lf 12013723795) (lf 7895981166252251250712) (lf 12013723795) (lf 12013723795)) (node (lf 516139) (lf 1153022669206519822) (lf 516139) (lf 516139)) (lf 193520556818524) (lf 3375445)) (node (node (lf 10551960982613777399822) (lf 7896026205547059920926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 135253218738246) (lf 1630279) (lf 1630279)) (lf 860233) (lf 1008913528579162128)) (node (node (lf 7181033515) (lf 864786791201767470) (lf 7181033515) (lf 7181033515)) (node (lf 12322920488879339945998) (lf 140753461969006) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577880247) (lf 878307492533633076))) (node (node (node (lf 13624500363) (lf 8264925050528321617936) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 13154345028) (lf 1499191) (lf 1499191)) (lf 123709622509781) (lf 3440941)) (node (node (lf 30238650327059) (lf 7896017195049270280216) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592287) (lf 140751448227862) (lf 4362592287) (lf 4362592287)) (lf 1876131) (lf 3318163)) (node (node (lf 55528894341157) (lf 7896161313535881281566) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 134155988795496) (lf 48933166964745) (lf 48933166964745)) (lf 59930564993069) (lf 89620398850072)) (node (node (lf 130304007577771) (lf 819754093462863924) (lf 130304007577771) (lf 130304007577771)) (lf 14430150867) (lf 1693418338862694456) (lf 900827140743299136)))) (node (node (node (node (lf 4630585349) (lf 116559171977294) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971431) (lf 7822284278442500816950) (lf 131403384971431) (lf 131403384971431)) (lf 1098997070630109380) (lf 2105569)) (node (node (lf 81605370723237347941498886) (lf 8265042144118633463824) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076653868811560468630) (lf 17180983304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 778315) (lf 3522875)) (node (node (lf 7895918115861830975622) (lf 8265060162915189489688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 175926223011896) (lf 1704112) (lf 175926223011896) (lf 175926223011896)) (lf 16443580645) (lf 3309943)) (node (node (lf 100617059360903) (lf 7527136367765052981292) (lf 100617059360903) (lf 100617059360903)) (node (lf 7969930299079227113608) (lf 129756332163180) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 24696963180) (lf 918821190502998046))) (node (node (node (lf 11208351879) (lf 7084234350616960499728) (lf 11208351879) (lf 11208351879)) (node (lf 106114751766673) (lf 8265042170506912530496) (lf 106114751766673) (lf 106114751766673)) (lf 118211661586583) (lf 3293449)) (node (node (lf 18253750280) (lf 7526983234382605828120) (lf 18253750280) (lf 18253750280)) (node (lf 106115288719513) (lf 11812323342) (lf 106115288719513) (lf 106115288719513)) (lf 6376054815) (lf 3293511)) (node (node (lf 119309428007063) (lf 8264925058224903012382) (lf 119309428007063) (lf 119309428007063)) (node (lf 46734412161093) (lf 135252279214136) (lf 46734412161093) (lf 46734412161093)) (lf 15638257863) (lf 819744752043212816)) (node (node (lf 15637815433) (lf 8265105209906579554348) (lf 15637815433) (lf 15637815433)) (node (lf 1495254456089550916) (lf 8560262135479863541828) (lf 1495254456089550916) (lf 1495254456089550916)) (lf 16443662517) (lf 1008900880973979692))) (node (node (node (lf 13490004103) (lf 6641602564839673528336) (lf 13490004103) (lf 13490004103)) (node (lf 33538930286629) (lf 954875276826361932) (lf 33538930286629) (lf 33538930286629)) (lf 5973401673) (lf 3490079)) (node (node (lf 1745043) (lf 7084333434206809341976) (lf 1745043) (lf 1745043)) (node (lf 1007659) (lf 140751448162318) (lf 1007659) (lf 1007659)) (lf 141302345490641) (lf 3490133)) (node (node (lf 122058542669974) (lf 864777995108745246) (lf 122058542669974) (lf 122058542669974)) (node (lf 127008023060679) (lf 15839395948) (lf 127008023060679) (lf 127008023060679)) (lf 1925227) (lf 783715955561054232)) (node (node (lf 11745452171) (lf 8265042160611307880494) (lf 11745452171) (lf 11745452171)) (lf 123709085556881) (lf 1112522164304265398) (lf 1008905279020490804))) (node (node (node (lf 1417355) (lf 810727102998806544) (lf 1417355) (lf 1417355)) (node (lf 65424767508503) (lf 16509788278) (lf 65424767508503) (lf 65424767508503)) (lf 123709622509721) (lf 3359023)) (node (node (lf 100615582834835) (lf 7527091320773662916632) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953575607) (lf 13959987236) (lf 12953575607) (lf 12953575607)) (lf 1892515) (lf 3473761)) (node (node (lf 10773348927598900822020) (lf 7084333445201925619756) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 135255903092846) (lf 57729259970569) (lf 57729259970569)) (lf 13429720636300764741676) (lf 963853888912908312)) (node (node (lf 1062946280693907620) (lf 864790089736650804) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 8929188018558074372242) (lf 1007723) (lf 107215269249088))))) (node (node (node (node (node (lf 1138823) (lf 963877535526600768) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852390) (lf 7822338320538517733428) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 12544308436063486623812) (lf 1999084)) (node (node (lf 1679533) (lf 7379517363785671557136) (lf 1679533) (lf 1679533)) (node (lf 135802102669491) (lf 6124994647185017716744) (lf 135802102669491) (lf 135802102669491)) (lf 1008925627905638600) (lf 3391797)) (node (node (lf 100615582834823) (lf 7527136356769936703512) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819292319) (lf 101166210285606) (lf 12819292319) (lf 12819292319)) (lf 1990819) (lf 3309923)) (node (node (lf 1026919682631049378) (lf 7379508371979579588652) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 119311039013063) (lf 891813893100847160) (lf 119311039013063) (lf 119311039013063)) (lf 15906480301) (lf 783715955963707422))) (node (node (node (lf 4764803079) (lf 123151745400899) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715651726) (lf 8265042165009354391606) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 103367511432038939215151174) (lf 3195139)) (node (node (lf 96217938911371) (lf 963849490866487312) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953558553) (lf 7969876220142187741192) (lf 35737953558553) (lf 35737953558553)) (lf 1827019) (lf 3473729)) (node (node (lf 1253401) (lf 8265096191712208519192) (lf 1253401) (lf 1253401)) (node (lf 140750441922744) (lf 16376004724) (lf 140750441922744) (lf 140750441922744)) (lf 16443547845) (lf 3219847)) (node (node (lf 12416589991) (lf 7822320301741961707564) (lf 12416589991) (lf 12416589991)) (node (lf 5302231115) (lf 1108004267401068632) (lf 5302231115) (lf 5302231115)) (lf 16443662547) (lf 963857187447791646))) (node (node (node (lf 7305658333200028598407) (lf 7895891089861657165840) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3557187603) (lf 954868679756595264) (lf 3557187603) (lf 3557187603)) (lf 9076798002144061571222) (lf 3457297)) (node (node (lf 14027202705) (lf 6420241640352802766872) (lf 14027202705) (lf 14027202705)) (node (lf 12953526425) (lf 127552879132686) (lf 12953526425) (lf 12953526425)) (lf 1827031) (lf 3440973)) (node (node (lf 972878684850667656) (lf 7822230222052832739358) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 125907840344261) (lf 127556503011396) (lf 125907840344261) (lf 125907840344261)) (lf 16577781959) (lf 918823943845543952)) (node (node (lf 1044936279761125512) (lf 7896017207143898185774) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15906513101) (lf 8560262136579375169606) (lf 15906513101) (lf 15906513101)) (lf 2023543) (lf 107214061289518))) (node (node (node (lf 900803498022609030) (lf 7895981161854204739600) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11363716799950966136868) (lf 8265105227498765598796) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 5973385289) (lf 3309861)) (node (node (lf 116560313385106) (lf 7895990173451506008088) (lf 116560313385106) (lf 116560313385106)) (node (lf 12752142506) (lf 127553416003606) (lf 12752142506) (lf 12752142506)) (lf 140752589619408) (lf 3539287)) (node (node (lf 352291) (lf 8265042151815214858270) (lf 352291) (lf 352291)) (node (lf 1035937878814244998) (lf 127557845188696) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906726059) (lf 864780748853870616)) (node (node (lf 59926403964965) (lf 963865983540903982) (lf 59926403964965) (lf 59926403964965)) (lf 123159329702032) (lf 7986815033) (lf 954863182198366262)))) (node (node (node (node (lf 1204363) (lf 918844288233209928) (lf 1204363) (lf 1204363)) (node (lf 97318524510375) (lf 963869282075787316) (lf 97318524510375) (lf 97318524510375)) (lf 134704738771155) (lf 17248936159)) (node (node (lf 17043571204103) (lf 7379562399781945344016) (lf 17043571204103) (lf 17043571204103)) (node (lf 100617327796375) (lf 101164197019656) (lf 100617327796375) (lf 100617327796375)) (lf 1008925627771322520) (lf 3359031)) (node (node (lf 118208171532435) (lf 8265006119719660945432) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564831) (lf 118758396592166) (lf 1564831) (lf 1564831)) (lf 7047258149) (lf 3375473)) (node (node (lf 10847144912192639614982) (lf 7896017206044386557996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311039013061) (lf 1107986675215024184) (lf 119311039013061) (lf 119311039013061)) (lf 7449927727) (lf 819744752982736926))) (node (node (node (lf 4764917767) (lf 1008922871206674499) (lf 4764917767) (lf 4764917767)) (node (lf 106114751783085) (lf 963870381587415094) (lf 106114751783085) (lf 106114751783085)) (lf 135804250415315) (lf 3350935)) (node (node (lf 783705509597364358) (lf 8265105194513416765456) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362543157) (lf 972891877848842248) (lf 4362543157) (lf 4362543157)) (lf 6510321741) (lf 3178821)) (node (node (lf 48932092846089) (lf 7527046288075924013086) (lf 48932092846089) (lf 48932092846089)) (node (lf 581699) (lf 108863999754296) (lf 581699) (lf 581699)) (lf 7047274535) (lf 878285499884830736)) (node (node (lf 15637733513) (lf 7896125292435443646508) (lf 15637733513) (lf 15637733513)) (node (lf 13758980235) (lf 1098992670636671032) (lf 13758980235) (lf 13758980235)) (lf 16309182643) (lf 1008913529518686238))) (node (node (node (lf 9739988966106397196292) (lf 6641539514444890226704) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148170899) (lf 8265096213702441074752) (lf 12148170899) (lf 12148170899)) (lf 1777753) (lf 3375385)) (node (node (lf 1237139) (lf 7527046284777389129752) (lf 1237139) (lf 1237139)) (node (lf 499739) (lf 17181032462) (lf 499739) (lf 499739)) (lf 1585320401457348696) (lf 3359055)) (node (node (lf 10551816850382935736334) (lf 7379517371482252951582) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026932878649893058) (lf 118760544075846) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1908841) (lf 963877532305375248)) (node (node (lf 3154485291) (lf 8264961095818015064110) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879339946054) (lf 1153056757825585222) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 7986667575) (lf 819754092724666420))) (node (node (node (lf 1663115) (lf 7084333429808762830864) (lf 1663115) (lf 1663115)) (node (lf 16443187381) (lf 8265105231896812109908) (lf 16443187381) (lf 16443187381)) (lf 53332287234073) (lf 3309863)) (node (node (lf 47830836387863) (lf 7527082313574408159256) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 140749300744214) (lf 1564735) (lf 1564735)) (lf 1925349) (lf 3473755)) (node (node (lf 1466531) (lf 954849988058923038) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 135254426697816) (lf 57729259987013) (lf 57729259987013)) (lf 1941613) (lf 900827138058944536)) (node (node (lf 1351139265865949226) (lf 7084369478396991160372) (lf 1351139265865949226) (lf 1351139265865949226)) (lf 7718215763) (lf 7852466233) (lf 1008906378532118582)))) (node (node (node (node (lf 1597587) (lf 954875276826345539) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 7379562420672666271798) (lf 97318524477583) (lf 97318524477583)) (lf 14564368581) (lf 140753998954686)) (node (node (lf 43433863553039) (lf 7896071233846752313360) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653869361651925142) (lf 127552476479496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1007709) (lf 3359035)) (node (node (lf 118209782210711) (lf 918817892102406168) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702584) (lf 12349472824) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564517) (lf 3539315)) (node (node (lf 12282290311) (lf 7527091331768779194412) (lf 12282290311) (lf 12282290311)) (node (lf 128107668971721) (lf 1044943977013116998) (lf 128107668971721) (lf 128107668971721)) (lf 131407344877742) (lf 864780749256523806))) (node (node (node (lf 11208302727) (lf 6420151563962208682000) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783057) (lf 900825483825446976) (lf 106114751783057) (lf 106114751783057)) (lf 119311441649815) (lf 3547567)) (node (node (lf 1187857) (lf 6715326495137909162008) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 1153049057083326472) (lf 12416639157) (lf 12416639157)) (lf 6510338127) (lf 3162439)) (node (node (lf 12416393367) (lf 7084333437505344225310) (lf 12416393367) (lf 12416393367)) (node (lf 1630403) (lf 129754720993336) (lf 1630403) (lf 1630403)) (lf 6912794663) (lf 878296495001272336)) (node (node (lf 15637880997) (lf 1008900880974069804) (lf 15637880997) (lf 15637880997)) (node (lf 1495245658989871172) (lf 1153030369411907652) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 7852679221) (lf 107213927071788))) (node (node (node (lf 84122371432583) (lf 7822131135164449013776) (lf 84122371432583) (lf 84122371432583)) (node (lf 8929043885775664726162) (lf 1008916274136858696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 48934106603545) (lf 3408159)) (node (node (lf 1253523) (lf 8264916047727113371672) (lf 1253523) (lf 1253523)) (node (lf 516123) (lf 972891878251495438) (lf 516123) (lf 516123)) (lf 193520556818520) (lf 3391829)) (node (node (lf 86441664369572064459407374) (lf 8264961087021922041886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 47834058006599) (lf 17181491270) (lf 47834058006599) (lf 47834058006599)) (lf 15638257865) (lf 734173610880778264)) (node (node (lf 11745468587) (lf 7822284274044454305838) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879339913230) (lf 8707908156658962727000) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16577781975) (lf 954862082686738484))) (node (node (node (lf 1187979) (lf 6715425569931664982032) (lf 1187979) (lf 1187979)) (node (lf 34638441930791) (lf 13288562758) (lf 34638441930791) (lf 34638441930791)) (lf 119311441764553) (lf 3457325)) (node (node (lf 30238650327047) (lf 8264952076524132401176) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228309039) (lf 1153040261929697302) (lf 4228309039) (lf 4228309039)) (lf 1925351) (lf 3375457)) (node (node (lf 10773132750418740527108) (lf 8265096195010743402526) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 135255500439656) (lf 57729259986953) (lf 57729259986953)) (lf 7315693645) (lf 83568118751256)) (node (node (lf 15906218155) (lf 8264961099116549947444) (lf 15906218155) (lf 15906218155)) (lf 16309199059) (lf 1693418338057388088) (lf 918839882200670272)))) (node (node (node (node (lf 4630814725) (lf 116553870327875) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 7896071254737473241142) (lf 131403384971407) (lf 131403384971407)) (lf 1761367) (lf 2105537)) (node (node (lf 87420906365067) (lf 7822338300747308433424) (lf 87420906365067) (lf 87420906365067)) (node (lf 1515577) (lf 7305658325498614562824) (lf 1515577) (lf 1515577)) (lf 1007711) (lf 3350935)) (node (node (lf 7896026205551489900690) (lf 954846689524039704) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 141300197744817) (lf 14496956504) (lf 141300197744817) (lf 141300197744817)) (lf 15638241477) (lf 3424633)) (node (node (lf 127005875364007) (lf 864785691690139692) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560226109437932765320) (lf 130855843790958) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 24696963176) (lf 89620801503262))) (node (node (node (lf 13355835527) (lf 7379382255796850196496) (lf 13355835527) (lf 13355835527)) (node (lf 12953460881) (lf 918839882334961728) (lf 12953460881) (lf 12953460881)) (lf 135804116164759) (lf 3326217)) (node (node (lf 11879456911) (lf 711652309242986520) (lf 11879456911) (lf 11879456911)) (node (lf 12416639129) (lf 101164599672846) (lf 12416639129) (lf 12416639129)) (lf 6375989279) (lf 3342663)) (node (node (lf 12416393353) (lf 6715425577628246376478) (lf 12416393353) (lf 12416393353)) (node (lf 46734412128261) (lf 17181376568) (lf 46734412128261) (lf 46734412128261)) (lf 15638257831) (lf 864770297587589136)) (node (node (lf 15637880969) (lf 6715425586424339398702) (lf 15637880969) (lf 15637880969)) (node (lf 114912724082885) (lf 1153040265016705092) (lf 114912724082885) (lf 114912724082885)) (lf 16443547861) (lf 1008913530458210348))) (node (node (node (lf 10268844169) (lf 6715389541134645952528) (lf 10268844169) (lf 10268844169)) (node (lf 64325255864357) (lf 963882476215320652) (lf 64325255864357) (lf 64325255864357)) (lf 5973401625) (lf 3522847)) (node (node (lf 14295670931) (lf 7379481339386699038744) (lf 14295670931) (lf 14295670931)) (node (lf 94905178124558540946620442) (lf 11812388886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 141302345441489) (lf 3539285)) (node (node (lf 122058542669966) (lf 7822284265248361283614) (lf 122058542669966) (lf 122058542669966)) (node (lf 118210990497927) (lf 15973613678) (lf 118210990497927) (lf 118210990497927)) (lf 7449976939) (lf 810731500307120152)) (node (node (lf 15772016811) (lf 7822338317239982850094) (lf 15772016811) (lf 15772016811)) (lf 123709085524113) (lf 7986913385) (lf 1008913530995081268))) (node (node (node (lf 1679499) (lf 7822230214356251344912) (lf 1679499) (lf 1679499)) (node (lf 65424633159703) (lf 101166881374235) (lf 65424633159703) (lf 65424633159703)) (lf 119311441666201) (lf 3457327)) (node (node (lf 118207768879251) (lf 819738700300075032) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953575599) (lf 118758262374436) (lf 12953575599) (lf 12953575599)) (lf 1990891) (lf 3490145)) (node (node (lf 12148121765) (lf 7527055302971760164908) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745161) (lf 17181818990) (lf 57730333745161) (lf 57730333745161)) (lf 15906726093) (lf 963877532842246168)) (node (node (lf 1433647) (lf 7822284277342989189172) (lf 1433647) (lf 1433647)) (lf 1744981) (lf 17248985325) (lf 954868679756505152))))) (node (node (node (node (node (lf 1204359) (lf 1008911880586788928) (lf 1204359) (lf 1204359)) (node (lf 11142328842320922066958) (lf 7896125296833490157620) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 12544308438262509879364) (lf 17249001711)) (node (node (lf 112161729937546) (lf 7822239221555506102288) (lf 112161729937546) (lf 112161729937546)) (node (lf 105015777091735) (lf 7305586267904576503816) (lf 105015777091735) (lf 105015777091735)) (lf 1008925627905638552) (lf 3424565)) (node (node (lf 118207768879239) (lf 864774696573861912) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564855) (lf 107763280150566) (lf 1564855) (lf 1564855)) (lf 8929278100447367282850) (lf 3391851)) (node (node (lf 1368103) (lf 7527082324569524437036) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 114361558761528) (lf 128107132035271) (lf 128107132035271)) (lf 1067481769849749676) (lf 783713201077731358))) (node (node (node (lf 2617368583) (lf 123158389325902) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 7896125297933001785398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 103366625961301253300994070) (lf 3219847)) (node (node (lf 96217938911367) (lf 1008885487811280912) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362543159) (lf 8560172030501967134728) (lf 4362543159) (lf 4362543159)) (lf 1728715) (lf 3506497)) (node (node (lf 31337759301641) (lf 8265105198911463276568) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441922736) (lf 16510222454) (lf 140750441922736) (lf 140750441922736)) (lf 16443547813) (lf 3416479)) (node (node (lf 11879637129) (lf 8265042159511796252716) (lf 11879637129) (lf 11879637129)) (node (lf 5167996939) (lf 1108013063494090856) (lf 5167996939) (lf 5167996939)) (lf 16443662515) (lf 963877533244899358))) (node (node (node (lf 1122313) (lf 8264825971336519286800) (lf 1122313) (lf 1122313)) (node (lf 7717953587) (lf 963875879145553984) (lf 7717953587) (lf 7717953587)) (lf 9076770979996205891734) (lf 3490065)) (node (node (lf 114910844559497) (lf 6641602569237720039448) (lf 114910844559497) (lf 114910844559497)) (node (lf 864792845495992472) (lf 130851414065166) (lf 864792845495992472) (lf 864792845495992472)) (lf 14967038111) (lf 3457357)) (node (node (lf 253979) (lf 7896017198347805163550) (lf 253979) (lf 253979)) (node (lf 125908377215173) (lf 135253084520516) (lf 125908377215173) (lf 125908377215173)) (lf 16577781927) (lf 107212048023568)) (node (node (lf 1044936280432230536) (lf 8264952088618760306734) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15906480325) (lf 1153040265150922822) (lf 15906480325) (lf 15906480325)) (lf 7986896951) (lf 963865983540813870))) (node (node (node (lf 1138699) (lf 8264916043329066860560) (lf 1138699) (lf 1138699)) (node (lf 12416622771) (lf 963886874261880910) (lf 12416622771) (lf 12416622771)) (lf 48933972287513) (lf 3326245)) (node (node (lf 1237015) (lf 8264925054926368129048) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 135249997512726) (lf 4362575925) (lf 4362575925)) (lf 942181) (lf 3359067)) (node (node (lf 1351843) (lf 7822338308443889827870) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 129756868477016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943819) (lf 864774695835664408)) (node (node (lf 1351112876580225060) (lf 1008901980485697582) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 1008921229187940496) (lf 7986683961) (lf 963870381587324982)))) (node (node (node (node (lf 1335435) (lf 954873077803057219) (lf 1335435) (lf 1335435)) (node (lf 97318524510351) (lf 1008905279020580916) (lf 97318524510351) (lf 97318524510351)) (lf 14564368595) (lf 17248936127)) (node (node (lf 43431850270727) (lf 7527136352371890192400) (lf 43431850270727) (lf 43431850270727)) (node (lf 135801968418967) (lf 107761266884616) (lf 135801968418967) (lf 135801968418967)) (lf 778333) (lf 3424567)) (node (node (lf 118209782145171) (lf 7822320290746845429784) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 130853024677926) (lf 1581121) (lf 1581121)) (lf 7315693637) (lf 3457393)) (node (node (lf 12282355879) (lf 8264952087519248678956) (lf 12282355879) (lf 12282355879)) (node (lf 128107132035269) (lf 140749837828152) (lf 128107132035269) (lf 128107132035269)) (lf 7449731119) (lf 819741998096760862))) (node (node (node (lf 4765048839) (lf 1008923970718318659) (lf 4765048839) (lf 4765048839)) (node (lf 97318524526737) (lf 1008906378532208694) (lf 97318524526737) (lf 97318524526737)) (lf 119311441748119) (lf 3449251)) (node (node (lf 783713206245908618) (lf 6346391613663047041048) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825639449) (lf 1044949471886901256) (lf 3825639449) (lf 3825639449)) (lf 6241820749) (lf 3195205)) (node (node (lf 1261056277933662230) (lf 7822194193255813709854) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 614467) (lf 13960151096) (lf 614467) (lf 614467)) (lf 7449927751) (lf 734173610343907344)) (node (node (lf 12416589989) (lf 8265060173910305767468) (lf 12416589989) (lf 12416589989)) (node (lf 15772246155) (lf 936857587298123844) (lf 15772246155) (lf 15772246155)) (lf 1108019665060905138) (lf 819749701120606252))) (node (node (node (lf 79791760533807327459983364) (lf 6715326490739862650896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16308936883) (lf 8265105220901695832128) (lf 16308936883) (lf 16308936883)) (lf 53332287348821) (lf 3408153)) (node (node (lf 1466515) (lf 774702704026288152) (lf 1466515) (lf 1466515)) (node (lf 1007677) (lf 972874286065451022) (lf 1007677) (lf 1007677)) (lf 1585320401457348696) (lf 3457359)) (node (node (lf 10551960965571011592206) (lf 7527091324072197799966) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026937276696404162) (lf 127556637229126) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 860263) (lf 1008895936393117712)) (node (node (lf 3020251147) (lf 7379562416274619760686) (lf 3020251147) (lf 3020251147)) (node (lf 12322848423038629232654) (lf 1044953874765250648) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 13798700558169410289718) (lf 864790095440904244))) (node (node (node (lf 11476787339) (lf 7822203192758487072784) (lf 11476787339) (lf 11476787339)) (node (lf 16443154597) (lf 9530466318) (lf 16443154597) (lf 16443154597)) (lf 6510288921) (lf 3326247)) (node (node (lf 47830433718279) (lf 810731501045317656) (lf 47830433718279) (lf 47830433718279)) (node (lf 4362592311) (lf 7231952421693516349462) (lf 4362592311) (lf 4362592311)) (lf 1990885) (lf 3490139)) (node (node (lf 1351717) (lf 963857187447881758) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 17181638744) (lf 40136939708425) (lf 40136939708425)) (lf 7315742797) (lf 918817891968114712)) (node (node (lf 1351139265865949220) (lf 7379517383576880857140) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 5704933395) (lf 7047159865) (lf 1008913531129298998)))) (node (node (node (node (lf 873787397950750854) (lf 963882476215304259) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 131403519221927) (lf 7527136373262611120182) (lf 131403519221927) (lf 131403519221927)) (lf 16443449557) (lf 140753462083774)) (node (node (lf 43432789794827) (lf 8265006115321614434320) (lf 43432789794827) (lf 43432789794827)) (node (lf 9076626847213796245654) (lf 130851011411976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 761883) (lf 3391803)) (node (node (lf 118209782145159) (lf 7822338305145354944536) (lf 118209782145159) (lf 118209782145159)) (node (lf 175926223028284) (lf 13154779204) (lf 175926223028284) (lf 175926223028284)) (lf 6778560549) (lf 3162487)) (node (node (lf 15503646887) (lf 8264961094718503436332) (lf 15503646887) (lf 15503646887)) (node (lf 119311039013001) (lf 118761215885400) (lf 119311039013001) (lf 119311039013001)) (lf 7449976937) (lf 864777994370547742))) (node (node (node (lf 13355786375) (lf 6641512492847125954576) (lf 13355786375) (lf 13355786375)) (node (lf 12953460909) (lf 7822320312737077985344) (lf 12953460909) (lf 12953460909)) (lf 135804250415255) (lf 3178761)) (node (node (lf 18253750286) (lf 7084261376612771282968) (lf 18253750286) (lf 18253750286)) (node (lf 101717107974297) (lf 82472901722126) (lf 101717107974297) (lf 101717107974297)) (lf 6510338079) (lf 3211591)) (node (node (lf 101715094462601) (lf 7822203200455068467230) (lf 101715094462601) (lf 101715094462601)) (node (lf 1663171) (lf 130854232637496) (lf 1663171) (lf 1663171)) (lf 16040927463) (lf 783715955024183312)) (node (node (lf 12416589961) (lf 7896161321232462676012) (lf 12416589961) (lf 12416589961)) (node (lf 1495254455082893380) (lf 972891881875374148) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 7852433461) (lf 963864884029186092))) (node (node (node (lf 10268778631) (lf 7895918111459421437968) (lf 10268778631) (lf 10268778631)) (node (lf 1482805) (lf 8265096218100487585864) (lf 1482805) (lf 1482805)) (lf 6510288983) (lf 3440927)) (node (node (lf 14295441555) (lf 6641611576436974796824) (lf 14295441555) (lf 14295441555)) (node (lf 1007679) (lf 1071971070053826574) (lf 1007679) (lf 1007679)) (lf 193520556802136) (lf 3424597)) (node (node (lf 104464276177038) (lf 7379562407478526738462) (lf 104464276177038) (lf 104464276177038)) (node (lf 98531217785703672605851654) (lf 14497218648) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15638241481) (lf 711652308504789016)) (node (node (lf 11611234443) (lf 7896071250339426730030) (lf 11611234443) (lf 11611234443)) (lf 123709085556937) (lf 16577781943) (lf 963869282075697204))) (node (node (node (lf 11611021451) (lf 7084360451406527102992) (lf 11611021451) (lf 11611021451)) (node (lf 31339772698647) (lf 14496522328) (lf 31339772698647) (lf 31339772698647)) (lf 119311441764505) (lf 3506477)) (node (node (lf 47832447049751) (lf 7084369463003828371480) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 11812503588) (lf 4228309023) (lf 4228309023)) (lf 1990887) (lf 3408225)) (node (node (lf 10773348927599370608674) (lf 8265105202209998159902) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57730333745221) (lf 17181769832) (lf 57730333745221) (lf 57730333745221)) (lf 7315693613) (lf 107212584894488)) (node (node (lf 11879686309) (lf 7379562419573154644020) (lf 11879686309) (lf 11879686309)) (lf 16309215443) (lf 1693417238545760312) (lf 105564055650368)))) (node (node (node (node (lf 1006706695) (lf 117653516173379) (lf 1006706695) (lf 1006706695)) (node (lf 7010555477762724118670) (lf 8265006136212335362102) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 65426915254343) (lf 17248821441)) (node (node (lf 96216999387275) (lf 7896125277042280857616) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737953558581) (lf 1044931879700856840) (lf 35737953558581) (lf 35737953558581)) (lf 680011) (lf 3375425)) (node (node (lf 7896026202252887867526) (lf 963853888912998424) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 141300197695665) (lf 15570698344) (lf 141300197695665) (lf 141300197695665)) (lf 16443613413) (lf 3449251)) (node (node (lf 127005875298439) (lf 7822284272944942678060) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262138234951729288) (lf 1044953872617767000) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 24696946792) (lf 86866653634590))) (node (node (node (lf 11208417415) (lf 7526956208386795044880) (lf 11208417415) (lf 11208417415)) (node (lf 864788446912544912) (lf 7822338327135587500096) (lf 864788446912544912) (lf 864788446912544912)) (lf 135804653068487) (lf 3244303)) (node (node (lf 14026940559) (lf 7822131139562495524888) (lf 14026940559) (lf 14026940559)) (node (lf 12953526453) (lf 108861181181966) (lf 12953526453) (lf 12953526453)) (lf 15101321431) (lf 3457353)) (node (node (lf 14563877001) (lf 7084360459103108497438) (lf 14563877001) (lf 14563877001)) (node (lf 97926681079912863791333380) (lf 108864805060676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577847527) (lf 864780748316999696)) (node (node (lf 828759099600830600) (lf 7084360467899201519662) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027432139) (lf 1153049061109858372) (lf 14027432139) (lf 14027432139)) (lf 16443547829) (lf 819750800632234030))) (node (node (node (lf 110511187435657) (lf 7084324422609508073488) (lf 110511187435657) (lf 110511187435657)) (node (lf 11363464596172608782372) (lf 1008918473160114252) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 53332287332425) (lf 3178789)) (node (node (lf 1482905) (lf 7527055291976643887128) (lf 1482905) (lf 1482905)) (node (lf 1564851) (lf 101165136543766) (lf 1564851) (lf 1564851)) (lf 123709958062288) (lf 3359063)) (node (node (lf 999903581552427150) (lf 7896071241543333707806) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 127008023044231) (lf 16376266868) (lf 127008023044231) (lf 127008023044231)) (lf 109412288176133265261412394) (lf 878300893584719896)) (node (node (lf 15771984011) (lf 7896125293534955274286) (lf 15771984011) (lf 15771984011)) (lf 123159329734856) (lf 7986913369) (lf 864791194952532022))) (node (node (node (lf 1417361) (lf 7896017190651223769104) (lf 1417361) (lf 1417361)) (node (lf 93694038668630720082395158) (lf 101166881923128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 123709622493385) (lf 3506479)) (node (node (lf 87421443301511) (lf 7896026202248525037592) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953575583) (lf 135250937036836) (lf 12953575583) (lf 12953575583)) (lf 1925315) (lf 3514795)) (node (node (lf 15369347237) (lf 783720898397323308) (lf 15369347237) (lf 15369347237)) (node (lf 12101532535098123534404) (lf 135256305746036) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 15906726061) (lf 1008889885857701912)) (node (node (lf 25841409253391) (lf 7896071253637961613364) (lf 25841409253391) (lf 25841409253391)) (lf 102762974726248130400632900) (lf 17181868268) (lf 954870336271843392))))) (node (node (node (node (node (lf 1335431) (lf 1008911876090257472) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852366) (lf 8265060178308352278580) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 12544308438262711230532) (lf 17249001695)) (node (node (lf 1171471) (lf 7896026197850478526480) (lf 1171471) (lf 1171471)) (node (lf 135802505339063) (lf 91268592222216) (lf 135802505339063) (lf 135802505339063)) (lf 977398781112287384) (lf 3473717)) (node (node (lf 118209782161559) (lf 7822284261949826400280) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226783) (lf 108862791794726) (lf 12819226783) (lf 12819226783)) (lf 7315726437) (lf 3244397)) (node (node (lf 10846928735012479320070) (lf 810742496161595436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107668906183) (lf 972878686393663544) (lf 128107668906183) (lf 128107668906183)) (lf 1957999) (lf 810734798842003486))) (node (node (node (lf 4764852231) (lf 963886874261880899) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 8265060179407863906358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 103367511432038939215151126) (lf 3293443)) (node (node (lf 6420178585566483398790) (lf 7896161305839299887120) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825655833) (lf 7969885227341442498568) (lf 3825655833) (lf 3825655833)) (lf 14899888330) (lf 3522881)) (node (node (lf 48929945346057) (lf 6641602572536254922782) (lf 48929945346057) (lf 48929945346057)) (node (lf 140750441873584) (lf 2097328) (lf 140750441873584) (lf 140750441873584)) (lf 7986815079) (lf 3383707)) (node (node (lf 15637815463) (lf 918828887218683948) (lf 15637815463) (lf 15637815463)) (node (lf 7181295691) (lf 972891881070067768) (lf 7181295691) (lf 7181295691)) (lf 16577880275) (lf 1008895937332641822))) (node (node (node (lf 13745036271623) (lf 6346391609265000529936) (lf 13745036271623) (lf 13745036271623)) (node (lf 7717969971) (lf 1008911876090347584) (lf 7717969971) (lf 7717969971)) (lf 9076798002144061472918) (lf 3522833)) (node (node (lf 936845489248256136) (lf 6715389545532692463640) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 516157) (lf 134149948997646) (lf 516157) (lf 516157)) (lf 1826975) (lf 3490125)) (node (node (lf 221203) (lf 8264952079822667284510) (lf 221203) (lf 221203)) (node (lf 125908377247941) (lf 17181474884) (lf 125908377247941) (lf 125908377247941)) (lf 15503777959) (lf 954842291477438480)) (node (node (lf 1044936280432214152) (lf 7084369475098456277038) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 43435743043599) (lf 8707908146763358076998) (lf 43435743043599) (lf 43435743043599)) (lf 7986798679) (lf 1008901984982138926))) (node (node (node (lf 1171595) (lf 6641611572038928285712) (lf 1171595) (lf 1171595)) (node (lf 134702591025331) (lf 1008922871206674510) (lf 134702591025331) (lf 134702591025331)) (lf 5973385241) (lf 3162407)) (node (node (lf 47830433718291) (lf 6715425574329711493144) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362575917) (lf 17181098006) (lf 4362575917) (lf 4362575917)) (lf 106994141370981130044981282) (lf 3391835)) (node (node (lf 1368227) (lf 7896125284738862252062) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 130856380121176) (lf 1646665) (lf 1646665)) (lf 16040943787) (lf 878307490654584856)) (node (node (lf 11068532865973856059428) (lf 8265096203806836424750) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1728595) (lf 7852597337) (lf 963877534855512118)))) (node (node (node (node (lf 1597579) (lf 963880284506996808) (lf 1597579) (lf 1597579)) (node (lf 131403519221931) (lf 8265096207105371308084) (lf 131403519221931) (lf 131403519221931)) (lf 14295916741) (lf 140753999085790)) (node (node (lf 25840603766799) (lf 864770298527350800) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010591510958326464662) (lf 13959757832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 761939) (lf 3506487)) (node (node (lf 100615985488007) (lf 7896107267041817853976) (lf 100615985488007) (lf 100615985488007)) (node (lf 1441187619047702584) (lf 135251071254566) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693605) (lf 3482023)) (node (node (lf 11745419399) (lf 7084369473998944649260) (lf 11745419399) (lf 11745419399)) (node (lf 119310502109321) (lf 972885283463430212) (lf 119310502109321) (lf 119310502109321)) (lf 16040943791) (lf 878301993499017246))) (node (node (node (lf 9597689991) (lf 1008923977362178134) (lf 9597689991) (lf 9597689991)) (node (lf 12953460911) (lf 8265105215404137693238) (lf 12953460911) (lf 12953460911)) (lf 122610110881943) (lf 3482023)) (node (node (lf 783713206245908614) (lf 6420178589958019465240) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362543129) (lf 8560262102494514708488) (lf 4362543129) (lf 4362543129)) (lf 1826911) (lf 3293509)) (node (node (lf 1261056277933662216) (lf 8264916051025648255006) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 680003) (lf 118759604551736) (lf 680003) (lf 680003)) (lf 7449927719) (lf 711647910458277904)) (node (node (lf 11879620745) (lf 954857684640317484) (lf 11879620745) (lf 11879620745)) (node (lf 1053954476615417994) (lf 7969885260326791331908) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 2007157) (lf 900827139401121836))) (node (node (node (lf 9740205138888510980100) (lf 7084261372214724771856) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 7822338331533634011208) (lf 12282388627) (lf 12282388627)) (lf 48934106603593) (lf 3424537)) (node (node (lf 1728659) (lf 7822194189957278826520) (lf 1728659) (lf 1728659)) (node (lf 516147) (lf 140749300678670) (lf 516147) (lf 516147)) (lf 1585320401457348696) (lf 3539279)) (node (node (lf 10551960982613777399830) (lf 7822239229252087496734) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276964839618) (lf 134153707094086) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 860261) (lf 1008885487811190800)) (node (node (lf 7181017131) (lf 7527136368864564609070) (lf 7181017131) (lf 7181017131)) (node (lf 12322920480632667160590) (lf 140751985573976) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16577880279) (lf 864790088998453300))) (node (node (node (lf 13624270987) (lf 7895990169053459496976) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296319140) (lf 114358739755022) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 5973286937) (lf 3391789)) (node (node (lf 47832447000599) (lf 7822230218754297856024) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592303) (lf 8560117995003019984918) (lf 4362592303) (lf 4362592303)) (lf 1876163) (lf 3539291)) (node (node (lf 29140078338053) (lf 1008893184392675358) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745223) (lf 130857453863016) (lf 57730333745223) (lf 57730333745223)) (lf 7315742765) (lf 918841536568459288)) (node (node (lf 11879686315) (lf 7527091336166825705524) (lf 11879686315) (lf 11879686315)) (lf 5839151123) (lf 1693418338862825560) (lf 900825483422752832)))) (node (node (node (node (lf 2483101701) (lf 1008918473160097859) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221903) (lf 864791189248278582) (lf 131403519221903) (lf 131403519221903)) (lf 16443416773) (lf 135255903944894)) (node (node (lf 43433863667727) (lf 7822320286348798918672) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651826838) (lf 135249057988616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 778323) (lf 3506491)) (node (node (lf 6715326495144419672198) (lf 7896125281440327368728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 175926223028280) (lf 13288996934) (lf 175926223028280) (lf 175926223028280)) (lf 15906709733) (lf 3252619)) (node (node (lf 15503515783) (lf 7379562415175108132908) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769540) (lf 127557308907624) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 202317522370664) (lf 878307491057238046))) (node (node (node (lf 10134610055) (lf 6715299469142098378768) (lf 10134610055) (lf 10134610055)) (node (lf 11879686289) (lf 7896107289032050409536) (lf 11879686289) (lf 11879686289)) (lf 135804116164807) (lf 3211529)) (node (node (lf 149534722342920) (lf 7379409281792660979736) (lf 149534722342920) (lf 149534722342920)) (node (lf 12953526455) (lf 91268994875406) (lf 12953526455) (lf 12953526455)) (lf 6376054863) (lf 3227975)) (node (node (lf 119307280507017) (lf 7895990176750040891422) (lf 119307280507017) (lf 119307280507017)) (node (lf 1728707) (lf 134152767569976) (lf 1728707) (lf 1728707)) (lf 16577798375) (lf 878297594512916496)) (node (node (lf 15637881009) (lf 8265096202707324796972) (lf 15637881009) (lf 15637881009)) (node (lf 1495254456089550922) (lf 1044949475913433156) (lf 1495254456089550922) (lf 1495254456089550922)) (lf 16443662549) (lf 1008900885470511148))) (node (node (node (lf 110511187370119) (lf 8264852992934283558928) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339638579237) (lf 8265105225299742343240) (lf 31339638579237) (lf 31339638579237)) (lf 53332287348761) (lf 3473695)) (node (node (lf 1482899) (lf 6715398552731947221016) (lf 1482899) (lf 1482899)) (node (lf 417835) (lf 1098992667818098702) (lf 417835) (lf 417835)) (lf 123710025179345) (lf 3473749)) (node (node (lf 122056462221454) (lf 7527136360068471586846) (lf 122056462221454) (lf 122056462221454)) (node (lf 98531217821732469624815622) (lf 15570960488) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 128108541542600) (lf 878288798956634136)) (node (node (lf 15772000427) (lf 8265006131814288850990) (lf 15772000427) (lf 15772000427)) (lf 114912724066449) (lf 16577650871) (lf 1008905283517022260))) (node (node (node (lf 13758505099) (lf 7527082309176361648144) (lf 13758505099) (lf 13758505099)) (node (lf 65424767508519) (lf 16509747227) (lf 65424767508519) (lf 65424767508519)) (lf 123709622509769) (lf 3522861)) (node (node (lf 87421443301523) (lf 7379517368183718068248) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243487) (lf 101166076067876) (lf 4228243487) (lf 4228243487)) (lf 1892547) (lf 3440993)) (node (node (lf 10773348923200854310916) (lf 6641611587432091074604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 135255768875116) (lf 48933166948361) (lf 48933166948361)) (lf 7315497005) (lf 954846689523949592)) (node (node (lf 15906250925) (lf 7527136372163099492404) (lf 15906250925) (lf 15906250925)) (lf 14430134419) (lf 1007731) (lf 105558351306816)))) (node (node (node (node (lf 1543577607) (lf 117660831105102) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651750) (lf 7527172402059630149686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47834326425623) (lf 17248821441)) (node (node (lf 96216999387271) (lf 8265060158517142978576) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772813337) (lf 7305793433487435923464) (lf 31339772813337) (lf 31339772813337)) (lf 104576584825608356753915930) (lf 3408193)) (node (node (lf 7896026205551489900678) (lf 1008889885857792024) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115624272048) (lf 15839133804) (lf 106115624272048) (lf 106115624272048)) (lf 15906676933) (lf 3539321)) (node (node (lf 8486322024707295297670) (lf 7896071249239915102252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262142083443769480) (lf 1062968271127281752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 111830139851395719213236274) (lf 107212987547678))) (node (node (node (lf 13355901063) (lf 684626313432203280) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 7896125303430559924288) (lf 1466419) (lf 1466419)) (lf 9076798002144061571270) (lf 3375377)) (node (node (lf 114908697059465) (lf 7895918115857467949080) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115288703129) (lf 13959806990) (lf 106115288703129) (lf 106115288703129)) (lf 1843423) (lf 3375437)) (node (node (lf 14564139161) (lf 7527082316872943042590) (lf 14564139161) (lf 14564139161)) (node (lf 97926681115941660810297348) (lf 13960249412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911047) (lf 864770297789153296)) (node (node (lf 1044936280432230564) (lf 810743595673223214) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15906480331) (lf 1044949476047650886) (lf 15906480331) (lf 15906480331)) (lf 16443416757) (lf 864786796906020910))) (node (node (node (lf 13490069641) (lf 7527046280379342618640) (lf 13490069641) (lf 13490069641)) (node (lf 93091568025198314593337380) (lf 7896161338824648720460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510288981) (lf 3195173)) (node (node (lf 1745049) (lf 783709903281045528) (lf 1745049) (lf 1745049)) (node (lf 1564843) (lf 13959872534) (lf 1564843) (lf 1564843)) (lf 140752589668568) (lf 3408215)) (node (node (lf 303139) (lf 8265006123018195828766) (lf 303139) (lf 303139)) (node (lf 1035945575462789314) (lf 16510484598) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040960235) (lf 819738699561877528)) (node (node (lf 8633859947400709554314) (lf 8265060175009817395246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 114912656949392) (lf 7986913337) (lf 864791188510081078))) (node (node (node (lf 1679505) (lf 8264952072126085890064) (lf 1679505) (lf 1679505)) (node (lf 93696104730989123407855654) (lf 140750642700356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123709622493337) (lf 3522863)) (node (node (lf 100615985504407) (lf 8264961083723387158552) (lf 100615985504407) (lf 100615985504407)) (node (lf 1581247) (lf 17181212708) (lf 1581247) (lf 1581247)) (lf 1925283) (lf 3539297)) (node (node (lf 15369412773) (lf 8264925065921484406828) (lf 15369412773) (lf 15369412773)) (node (lf 12101460469257547055112) (lf 17181884534) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 15906676941) (lf 1008913529116033048)) (node (node (lf 34637770711055) (lf 8265006135112823734324) (lf 34637770711055) (lf 34637770711055)) (lf 12544200349672429731908) (lf 2097396) (lf 963875884313002048))))))
set_option maxRecDepth 524288 in
private def p21541 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1638e86848abb1c942ae46278e4a189a16dc72505b5032639280c88d831c9436046498e4e1922345c7270d15167e389859e8dcf1c442cf455d8e0a1572273c70309cd127e377849e8dcb1ba424f46958dd6127a324c6e5093d189e373849e85b71a5416d40c98c920322000c627000118a6314800099af14fc1af4cd588e210c265cc02d197110761b8841c99470ccc6514c85805a32125d2c3351749317625d8c5c97470bec5d141df82d2077a1d7c335075d060e0b2818286930cc41a4434f86620d3a1b2c33306c9094e0b5825287f30cdc1fc4c61860a318260dc04118350d2e1e0834a99a70b8416f829099a30fc421f46ed81ee0052250c0cb09411a5e24f82db0d2e1bb261bc53f186d2fc61808bf08d2f1bf434b466d8d3619b208fc543023d332e37a86d38e4a1b4a664c0cf094d0cfe194833e831705840c54cb382c214ac665435582c20d541008cb2998b01ac25346ad8b42148c662443d8d5a014221bc43d086d1ae601f86b8881b10342534363866600d41b1413982723322349c7270d260b6a1aac52d07920d52667c4fb0b251ade09e80628c7b0bfc5ee434d86620d3204cc355013218f435b4ccd89d6164a665c2750315332621a82890235331e13584150b81329613282e28d7314e419983871949111e22386b8886f10dc2534721886a047220ec02308391c662d282e28a6314c4195863908421ae42e686f10e311c563908714998b105c13585c09987019c05d80aa9983157c2c24cbf86120b8a65ec32900320cfa65dc55f0b251c8e0ed82e28d5b1c8c3564cb982c214cc0c54cb78616131c3094cb583f602c2659c6b9088e062220ec32b0a6210741ab4cb18616131c0ac4caf83de0b8a656cc170d69128613580e2888f1bc4335442d885e10b42534445888a12842234c2f808230ba655c47519530fc42214ca78b42148c2824ac58a4610441c7471786622b1231cc53108420d5a14bc6f10c710a5614a82dd052d18f638b863c994b10cc1b2435f86660d7a651c03b06c510c625e84dc823f10c41af411b823e001408d4ca185e212d463146738e1e19ca33bc6a90ced327e0e58206881f103c2534287850e0a0c1714c9d897e137264dc301051d32660658118992f024c56ac58d15a92e6e06580e29733019c0534b9780ce02122a2cb99173616545cb419f82ce15140cf43b985f60ee264ac0670155324e11a82ff0649324611a83248d330b6c35486988d1b1c743464c8f898213721f9c3f30b592e2e03380a897132e2c5c44c8d82d2075400a4c7d804631f2645c2fb063d32260fd8592990f001c2824c858a660d52641c5410b250d56195835499030cac016835698ff092417147238e4618da204c409094d31f6195835518f7013c359c6b30e4218d263cc0ad008531de002800b01511b5638e86d4871f0cc41c7834c98eb14142d384a698e70a9c1578a128e370bbc189462d8c5a1c6a19ec329067931c639086b282ef057c0bb4c6f8062018a41bc843106e03d44184c6d8a6a155a2d1c5a3094d31ae2df85fe98d30c2c0ac4c67874612ac1d94c65898e0c2c30a40ff860603fa631cc57099d318626185d70c25317e0a282f501d2053a62ec14505ee025c0a84c5b8b7616dc2824c5989a2315e18a8c558df61bf43524c5385fe12fc30e86130a7a18042af8c4898a312fc62843b983a608ac11143b5876a12441dc4c518c3a313e17f8614989b109c625c6e10ca931262ff86010b42147428246258c6e188e00086250c452e962b283ae974708ac18f464f8e3a193a5c4cb9d171217945d24b8b97162e1c2f18ba2971717b42f08b8a988f0c2430b450b8a1605da622c3050c21310e20a8484988309441714c3f84920a4261ec1e1047930ee1f884a68d5f1bc4357465f8e46197a61cc3850a7230da332c0cd05c518ae31586648417084410582e286c30ccc1b04c3786660d8a617c333185d18ce32d84d10c661bfa612c4b5097626ca328cc250ca130d61e68c338c5e195a618c19f0a82151430b4c2f8a8e0d8a616c167033d30ae065811698530f5426e4c2783a608a411146cb8d96309639386f29847036400a4c2181aa005260fc229163130761618235063d306e0b38547033d1436284850d0b39306639386ca8e0f1c5c38346898c661a2260bc7230d591b7637986cd8e4e1b72317c62f0d9919be392866e8dc318b43704c158d5e1bc43314c0b845e302a609c1d3043d304629b85568bd717ac2f385e9165d17ae59885eb16c5303e59b8b690bda2dc2606c5990e1b18bc3864c0b85860c7a604c299180f0b841134c0582d205ac1714c038756129a600c5830c052ffe2ee85db16c519161768bea8c631a9405a86310c892ff61628b1297f709845fcc69f0d071c943414bf7866a0cdc2534bf588a20fa42004bf387d2109a5f8c24917d92fbe0488be297db074c1714beb84820a025f4c2bb028503fe07f815897cf14642ab4ac58a460d32380c65d0ccf1c8433340af812e163456240ad815a000c05746a78c661a9a33fc6330cfd1886310870109cd19ee387867a8cf31c9c33c4be5819600525f1c14505e20c540a88be18d3a2f7e39386508cb31bf432c4bdd857a0c7a5edc4b309a12f6627d84eb01be180c18cc0dd0b810c5e18c82c7062d2f5e0a284b505e2053a26ac58d0b35134e26a848d09a52f5615182ed062d) (ReplayFast.packedGroup 6 0x364a680c0211b6502661b8809899c312a46a94a33896228ca381c3051ae1089602a82248dcf12e46d6438d80420e322fcc01b19c117de23487028b3f17dc373455d8bee167a0a3c5f90ab903260a380c8832308a40c842138072084a676c01b19d918e60168d00823f0ccc08f402b805618e267bc26919ed105e29184169acb180c2bf857b094e0fd42824191861216440c88c1283cb35940f24dc980ce308a68dc18d19353456125888a989b03a45eb4bf3855e0c5a542cc4d029d0c9625c80eb029d08e611c8324946711345f949cd86022a1224fc3a3095a127a445c21f0446019c68d464185fe0c2c4aa8309139a28cc62e86570c86222c04780b48c7f02d431f864117be1b0468a81509b8f160c3004dc58956134267bc0cd19ed1bf601086fc867f006c28a833e9b8711bc236845b14ad0cf628a833c99f3018c0a081be867b006c19e4355805a0d52643c533005a199c67c4177803614540bb4121831a048260ac009190d0cf619e8c1502ed3706284833c9b7f14fc2c94dbd8a7a164a1afc48108f20d7a6ddcc5d1b732f8418946738ce61a8a63dc53f1975107629b86168133008c63d841c804f009c04c435780460d5a6dbc33106660e72026c04d0c7136d627985849b6704ac0284db1896a36326d7c2f1062536b6075814c9b57063415d81c49b53147c28e84189b4f0c4c6d2c68d0d41368e2b284a69b4301bc25341118216044400a4d9f888a11241f8848a9b0b09b46c24d9d83b2088a6cdc4ab1a9d36662dc85bd0a09365e18184c5022605626cac4f509d21702080c4c5020205626c9c09102a2364632884d29b1f134c05a86478c8e1bfa251c4a50946110a6c6c15103db194426741e983da0b240f4471583260a522e6c6ab0e2a17326c5c231018d36261f48453080119c615586709b0f0b9c6a84d858a4a060a112c2bb032606f2110c22505be08826c1c18d052935c62eb8d7093db0aac15289ec9b0304140a14d21855634826bfc2e7062135f625f861909c135ee1e186009af3088c0d182269aef08c405e82229a6f024469b44dd897a11e426e4d7585fe186c1924c0b85f6302a6b9c1cb012e081a6b8c107052535be25f84de9adb0bfc30d83229ad7186c2ff4d0585ee163425d83a3012e34126b4c0970cff081c33f83d08b4f187c30043f98b4e0fe267fc5a919fd19f610386598cb219f26b3c3b70932132a6b2c2d704bd358e33c82069ac312a422f84ca9abf149429086029abb08bc1924d5b85fe186c6acc23b0649355e30d82ff05860c8a6aac61b1a21354e22f84009aa3072c0f546858d4e1b22338c5b5059f0b9c6a5869f06220b4416781eb04c21a143384d4b8cde1a0c6a54d4f87460eda6a6c51d0b8213ec2c24d4b83d60b5c1304d498a3a33026a3c0e5084d35160cc8c9a9a870adc18f4d33897e186418286010c2618542be8d3280eb01d400a4d418a3e0d32344c6890db534fe0c9828e9a7b18642ff4d3b897e186426f4d3980f2034c00a4d3785ea12e407a85cb02a60a0469ac68d0ca934ce29e8c489a631a9c38f4d2f8576288a696c4bb012e054a60ec2ff183934ae17f861b192134a60fb86009a4f05ec69285fb03f134960bd826e9a1f08ac6874d2387e21102690c5b50be1347e25e847909bd34761d183d09a3700e400a4d0b860e342a68cc45509a5345e2a1835e9a0b34141e84d1589320eda689c2ff064534461198d0f85f60c92205c40b094d343607782809a0f12f46834d0b81421bc2684c2c304760c9a683c47109bd341661981528cff19fc3674d038a860d8a574c3af094d2a6e07285c305252a160c6821c950700fc1b0483f816a20ce3218656805320cc014802d00562a0a014c833153600a45424833803e00840118ae88d6700841b8853300a21acc1ab46ef907e20cc04b883087130e243774be5806e2f92680c533031133fe066825299fb12fc3094cfb807630da34ac62f0d2933e66448188999f13d46674cf78b4a094a67ac06b174933ce0ef82e28acf159c0ef4cf180320142275c4fb09d61702109c21319850e3610086fc8697146c1c6834a99df0edc362869499d7096c6754ced8a2a0cf21c2c539070933ae289817899d30ea42b44ce784920a4a651c52f03110e161c28ca2809b1acc0264c6f826e31ba672c2f917b9338e358862b02f11aee35d835699c314540bb8c15067d337e138818a99bb0ec41ef4cdb83e6158e2b18cac99b3133c31386f49967076c2824417882e0d3a656c06903bd329e29a8cba98a70c141714c31805232ca607c46d08aa210a604c30b121f131c0ad472785fa0552392ccad06ad1c7626381568e27105c38b4711806a0d82377c0350ddd1c3e1808c088e0b0b8414c470388aa11b448746fd8a560622223c44719711bee03980148de313040ad46bb8d7619b40c446ef8a720d921aac52d06a914c601585308dd7059c61845eb8bd6303a1a5c33106951ba61988ca68c730cac31c450b82be142a354cc5318a1052e0a2814a82a305140a8417582be05d20b9c15f02e505e60af81788c8b0a743224153828a054a0a7c145029d05360a2814c830f05840c3435786560d5a0c4c16103111a4635486908cb71aa432d46478d52191a36cc6fd0df51b1e37e86d88d371bf436346298d3618a231dc69b0c75000637880008d8b1c3c36246bd8e1e1af2321c70f0c85)) (q (ReplayFast.packedGroup 6 0x38062638bf7060e09243918c050b7a366470085911bbd39a617381ea95d703a4575422397ee383210fc223043e00e45c54e678006021272fc48b12462e9a72cc5bf0c05389e7138e589cbb0af472e4ce5845e3392491c92308de119c52a49239246118c4884e279c4e397a730ce05148d39761258309045e0c7a72cce27143935160e4822689f703bc074897489e713ec27985d8821f043c6a2471f8d221c7a71ec6051c7905a60b48167043d00de0cc8d45006e088271ec219052138c61f8847306821062702c091107e36ca084c10f021200526d9c2f51bc9092e01980b3049608f40598e3d1b65092e15e824a8acf09ac2ff406d80da159a6c3cd871bd131963008ac30abe31921c4c38900c5092e0598e3d049534362e58d0c9beb0fdc253424b806602cc125823d1be937a617383148497186c1254d93830a364a689c6550ac7193c096424b8c02092c1858c65180a157c561424b8166344c019823d0bfe18042b1824b01ba2c4c1348c531c4d36ce0598df4849700cc4d089d70396257c047824b148d34fe36086d3076612741fe4d15860634fa646c2491b6519f60e5824a8c7f158c171462584923962213c4c502260572193c5d719cd092e2c6867c83e7172c1f4845101ea109a0f8c2490e0505ae3128050806700cc0b5830904ca2fb20b5c03317e237a4301857d0b020c9c06e8d2502d620243f68e5d0efd05ae12582dd02d608a40bd8e311a2a14d470240339bd2180c2b5817b00660a6c15981f3062e1a8c386863f098e1bac1858bf704ca0b8c06b81f1191a0e240e0854b0b3918fe01980b3185a37d20f9cde9064e180c01989d70c7e09940f982e28c7f0c9c1598a1d05e637a43018c01148215ac185895f01c2023c31f8a4a806737a406e8d25049200cc7138c1b162500ce6f48d2504920b7460d80329c6301e40fb8e310029397660d82a3162537a6135817b1bd232542fd857d17e216f42dc83271cba03747138b3a9cbb202440281910a0937a6041826b1cba37a47304e659a522c9a6f9c2af0efd37a606e8305180a37a43bf8bf7055e131c6f94e63898e2fda730ce5d01ba389c5898269195e0c2c6f94e5d864e20244028e5d1bd309246f483050dd9397619380dd121602cc50e82a71c81107629a841c9bdb024c05a4de9860a09242de8d991bb63972693c5cb07d22a1625c8a84992b074c11481f8985b09ac60dc1f70c052e661f08b18958732dc63284c70a7a390a193c235057a0c7c15e823505ba0b7c69383269583186c6874abd811e2b3a55ac249051d0e260188de884f30d6c691419f82b200dc0ad415596022ae41008b20823b00c408b403382f60e2418f89d70066071c29d8c2d007200f40aa8ded12bd00ce18f8a1d0712275c4028809016600cc0cf890b023a257c5cc808f01d230ac55a411d823a32540aa411d81960474262815b00ce04420cfc3890066067c0d58c1b063e28744eb80b300c228e4375895f1732023c55e8ac915862aec13c836f156a04dc5604389863e2014404817b037e0e2450e82490522349429b85a10a321bb42824389863e0e2448582a716250e2618f89d702f606fc0de80b300aa018451c838912be2e646f6c08f15710e264eb80b3020229341c48a4701260d4c6f68abc823b00c408e4e5f854e242a5cfcba1173a16545cf419f8066067a72ec195052134fe0878d3e9c930c247244e5b81ca1c7272cc1130525395e07482809cab0124237812e9ca70bb415183129ca303a456d46eb898e0c2c3754e4f8bae185a726c69d062d392e2c88c469c9316442c78e049c8f0c5c18a82a505ce2652722cde5012220fa31fc4ad0c7d361e3398d869a8f170c6a34e4397ee3122720c3e11659162611e8b1283a307442c482069c7f023c5f14df3816637ca71ec30b098e38ba71dc2f11bc938e62a8859c9c6f04141ad84449a2b0b741708d149c4324bc6128e209c0f05ac70346ed83ae0b8a07ec0fd0dd938d617b81509c67092c5f64e0d814a3832718c1bf0066071a6ebc08f05ee375a6f9c0ad1be62aea717c15b00ce37ba716c4c701fd38ae06b80149c5312ec62f4e27855e0a9447f4e2585c2087a711c2f1055e36e41924e21925e37344d94e1f97c2054270ec2ef05e224e2487c55f03f11bae3758039121d33362748ccc9c3703bc0964e1983920b8a70bc2e303ae164a70ac2e11965384e0c780590385384649280f51181383e170826e9c1b028c00a4e0b91fe28bc07589528b5b09342d647bb8f6e1eec2824e0999da006c6714e0784960052702cbed180a0934282467d98ba0bdc33e4e038d8a353c5234ddb8baa376a700c2491bfd077e1d483ab03bd37fe18485d50ba232ce6028cb305c537f611f82e104fe06141134dfb85e20bb44a94df985de37e26e6c2f11b9937e617689ca9bef093417144ed89da13a42ec4df5815a2ae46f9cdf313ca024449c4df3811e024c4b74df19b72317a6f7c15902b600dc0554ded805e32526f5c3c316c11c0638081789bd300bc38e4de7847a2c9a6f2c091097605426f1ccb71b7a31926f0c3e116c1377e263830b0c2d37762c885049bb717442824dd98b0e166a6ebc4b902a1375617881509ba7185c6e8c5870b31373e2c78ce89b9b02440a84dcb8d4e0c526d9c30305c5127e32d849e9b5b03d425c814e9b27161c1014d71840e19e434e4d538966) (q (ReplayFast.packedGroup 6 0x13dc27785569daf2f7c62e8ed5898e1eaa769c751004a1f6a414c455105136d625f8bf6997b13a46da404d803e0132639cb5516ae0dbc5a4490183f61bf2284c50906f232f247bcc7311ee0a9448049ed93da284c15089f4888f111c640443d887a32f2678c37919e13b4623c8710950710cc541414b85e20b94120830f02961a72132c2e104c93b3e17884b518b119f604b867c9d170c047454ecd812239fa765c2a504453b260748c5f053e344a70bcbed1c2d3b1e01780629d8b005c0274c818a663202761c52d0c413b0623684d29d7f03a417a8e8c81ef0c1c2638c0902b203dc7064ebd8b323aee38686f89d730c4c75bcc5509a533a62bd8ce89d6b3a9c68c4eb38afe3ac62dd86029d5f0b941454ead8c3631826e7c4b108aa133a0f9c4b903e5054e17a815284370aec10d488b83b6373a0b4c1691115079617481e49a970ba46a5436588660d92748ce4d17ad3a3e0478db090d30bc4192484990d2212271ac08f1c690d9601f83649b0b3a3c268426d84da180a1e2c3c51d2111ae2358d84954f2ee45518aa7155d3aae16e826e9d53134c753cc55062d0fce0058084849b09341f9483b88d211b441d4ea386f22ed26c2cd8510752ee67518bb906da2f0a752cea315462a9e1b58aa69d470dcc1bc8bae9d4312ac2548a3c93b712ac25489da88d711ac22e8840913712ac254889a84cf0b8c1338602920f3a84483845714913a86230844d12111b1e36386a492e3115422f89709d3f36643014e079c0e09bc0b28e2a9d3b03947464e9582ca3a5274dc249060a0a3a0f6c4b503da0532434c86902fe21ba74cc6d307f93a5e1fa85cf08853a560b381bc9d270bdc4e74e918a3e0d3a2e8c3050ba23882744c46d1d113a3e328814e9d1b12d40f6814e9c3f0bc470f4e8b9bb6185a744c45508be2482629c24918a53a1e22a845f149139365ef8e4c9d0b305c65e4e83824a2aaa44bc45f08d2225a740c46d08be22f273fc4b505e239ae268865102a136362368d8c9c2336e40a84db185ee36c2705c46908be28d26c6c45f120d362e25a82f11b193616230889686ff11ac024837e884712c4211414b85ee05140a54153897203d40a94d498a0213bc2e04cb380b6362a11cc2ff04710346068815c8d1b17fc6a486008c7f316c2ff427d88b607f60758d130649052e5ef868b0d26052c0fe827c89f7040c0cc829485070a0c593432381be1702167c4fb1c150a3617a868c850700942ff86010a3a2cec19182831cee0c241148c050c22184c2af820f0b2212bc17185a51bba1eec3d58809104a1f6c1748bee85070c8c2ff86010a3a15ac2d780b30b421704694823d051a037c14d8309058a1754141872319661eec40482cf0fb50a3619185ff0c0214742d085c101be0a32191c5ff0c020bfc191822f046a0adc67b863e851b00941464c65856e0af412940d181a20b8a27dc4fb1c212cee1858c0518c90a366c28b3a81a30a340684d859b0a39ac4ff424b85da092a63acbf718e9034606885a98b52094a019c2f50065086e07c821a9cfb13146544e6b861a39aa73dc2e504c107360e681ea9cf30b94173898c9cef02cc7394e7583ee08f2346c6550d1a395a16dc1cb05d20b6a72bc241053e395a739cd29047939c600580e29cdf08bc11a863e9cdb0be415b83229cd7361415788f284ff090417682231b4a09fa730c2ab062d092e14e824a9cbf148c2e04e5d963e2c842ca8b1c9c9f12ec52e4e4787c22afa720c00d000e029a2c5c58b0a9a166a71ec5cb08a217c2561c30b180a2b0c300470980160014055466d8cda1c22140c29f05012b0e2be8ac29c37116c70d4cab8bae32aa2d5c5ab07ee094a213ce3d084e27fa71ec2ab05422872712c09114193886128829084bf090412f4c13845206341808c129a870be46a141bf82ca059c0df4e199c321a4a704c24f052537fe2b585989be7186c69a41878cd2061a6d6c0eb025918c631883169b4f0d9c1f14d8585560ab44854d5d81221b9a69ac2fb1ab933961558d7e97570c14727432185f20adc1904b378b6a0982581ce4513c92bde3218dec957711446904427854a27ca181c303084d1c060c6870e8a5f06344e6822105c238f2288c14d01ca360c68d86051c490a2e15583128437093c68d406d843601b2132c28b0439082612782e2840b082416882048497369c322422385da0c4a0bfc2f51b5900ce07a84b9050234d40a74025804a0acc019824b004a0c0412482e303b21c8c6028d1b031a3394148851104ca09bc0bf822284cb0c04124818d04ca0a42288c0d701ba17fc6c28511101237cc59d45119892005429b80310385099612485bd0447181c5fb8dfe804b092c0128307180a035c26382231811062600b87010df9009612580330612009413582650c060b8c2b581c9175637ec723869d0d3e2f7c3378e691c41009672083b11cc2092c72e80dd1c4e0c2401980e104aa2c4c0128603166e15ac1e183c51cbe2eac59483671bf6391c288869d0d3e2f7c3378e211c1207a2012c1fb04aa09a46c285fb04160b8c57b8b3316060834107850f15762cd4012852f031219a432f817900362cb41e08b289c8300cc72e80dd1c4e02cc1258309010a076417182651c81398672e80dd1c4e159c59d4bab9cba257c7308a1c857f0afc6b64ba99756176c5d441e785ce079a6eec58f1bb9) (ReplayFast.packedGroup 6 0x11b415784fd09de140403e807f0f3e16145998b65198e180a009c05f0026031c3038bf6802706cc0148367009a09c43a880990666004c00483311bbe0c1430b84c30fb604646738337050a2ca45958a8b15ba2cbc0158531090a1ad427283fb1d090a1614282fd055e0ab43e8428585fa0a1219bc0130012046417e8a9716722b9409282858ece0aac3ae404d805202640098009009a2a5c59c8ddf022e2b9419b81250ef637343ab404d8132004c004804d1bbe045a026c1b30ea200a402683d70132377c14283370fb61e3c5708add0726178c571433786660cdc6f7428585fa026419987670ede1dd43b084ab054a3b5459583c916690136014836701660ccc1988b49167e2a3c56f8b2d0032049402641b387b635f209cc3050c2900a6390802901320c2c6ef84c707b9031e1b380b301320ccc1988b7b168e2d4c54c852d003231f45b083c91596030459340298e4202640098009005204e408b8119050a10bc30b40298e420ccc19881b30ea20f6c1cd81a90052031a0d9c72108960a6c19983310366068c0d4839b09a61bfc3538b1705fa0d543e483c9062e1fe23e4c09916410d5605e8ab883670d9c19983310052031c1cd80c306662c5c0d98099017a2ae41aa8b20836702cc04c833306622c145438b07161a00642968c7d07922adc0608b00818f0d9c05981b7072606cc0638b0915f22a3c1998ec50c6a199c58b8009001e32d431c47219b6e06dc7318721163634ec3a8833310121f6c3a2c4c31a451c86199801300120cdc08b81190512130c21f43b9810e055217ec61b0f9208e417e4335898e2f4217ec3350f9200240078c0901560bf45d143358f920264004800f07721f243a2861b066a0f843904201961e2de41008ac898a303a46c242b1856235b2627c6d91d812f4630d8c4e8f9313f427787c90f671eac1e187c28e671ccc04887b29053117c41448258132377c263882497833524301480b85fe184209ac141026a11123e1c61b16c11ebe23684ce8f3f1ebc2bb880a8e43003c00480ab01320ccc5e08bd10e422b623a2c09918a11c861e4879f0f86023c3a243dd8e42056217ec2fd002614040e983dc8143028476e481f8c363422407c2f11bd1026604c8db517ee130c30585ff082a121406e8d488f4b130c5fb46bb81060f8227bc4150bfd0f7663282e2866b186c6e341ab9d7a134a090c335081902fe22f84d2813302645fb8d3b0ea22a8c261860b101e11545b64099813202fc1eb84fd09ee164c0908217181234ec3a88bf70986182c5b68acb08aa1d2c40f80910f4904865fb860b164d02fe27e84f7191206aa04cc4fd09ee164c0fd81ab01320ccc27e84f70b2634ec1f08bb901660cdc5b686050c162dac21f80bf018a2c6a05fc33116820ccc5a58aa309fa13dc00980091522008c00c804f0c6a31c4643802b1616048457040999a7613f427b859303f606ac1f080b3017e0f7404c860b17ed0266199833116fe2a645a38b53003202621eecd3b09fa13dc2c981fb03560f84302839784622c9a05fcd3b07c21d44199801300120cdc1ee80bf0fb63024261843f0882175c08b41ab89ee13bc5aa81ab0aae2d5c5b085e10c0a2d7a0d5cb5506662d2469d875115460cc41cc839700c21f6c0d5841b161214cc01686ba87bb0f8402e83dc9773028460447e790d22f846d7478f97721f9c075878e9dab1d9c73f87569da7123c5424dcd81ea1d82569c09115a5369e37984ca98ab1b1437c4bc986ce122c5514bbd8d96132a417cc550625209607f8da690130ccc19b844b177a3a223f6c6511d811f6e23684550ef51eee0a88de5011e1f0a3bfc5b517e91d463bf88090c360a0c30087db0ea11dfe3bf84fd09ee13bc28082e505ce1eec76947db89fa13bc03f807d0b091dfe5e4877f00fe13f4277807d0f9316143d5c61b0c011dfe40487ab0fb62fdc06e877f098620bc7118ed48f572f2427e84f709de14043d587bb80fa1eea3d5c80905560c5c34e8bc909fa13bc0f08bf70f56180403f85848f5712bc5ef8809098e182c2618607104a1eac4178ed705e2053c0a88c730f92039404387010fd92f267698dcd179239844044dcd8ea21a745ef8dcd179220226e6cbf7095e131c3d58dcd104918f611d863c9db3186c635449f897605141f4849f10d137be26184488e43004c00482890e41369e27b85010bb20406185810098e7090415080338b9600ca5e4c7511777186c1414b9d861637ba5c7c24905620be414747378e621d1462e8736877302a41dc4aa386ce13dc2778557171e31cc5518edb17392a8e5c78aa308d211bc3bf4aa39546016c5dd4bbd898611025ddcda718e52e761988b9d06d20dbc5de4b9d86660cc45d9837517912e3e1988b9d171e3b6476f4b8f971e3b645b14b8f973a2a8c1b383310a960dac5c7833107c63b6c5dd4b9d8666154476c8bc28a5f0c142974b8f9dbe03145ce836b171d3b7e5da836b17992ee607480ef0f492a8e198833315463b645d8cbb906e20dec1bb8bb09d4b130c2534aa586d20dbc5524aa386620ccc1b384f709de2a8c7528557155d2a8e27784f706ce0ccc55183691dbd2a8e27784f706ce0cc45518333153e0dbc2ab8aa495530dd45544edf86ea155c5544d85896a0bd46c247258e4a370276ec30702b531ce1998ed918e53b6e19a833709b313642534ed986ce)))) (q (q (ReplayFast.packedGroup 6 0x1dae1f884a70a5a1ca430184150a020d7421f44098776102221ec01908790f1620983c4843b0c040e9821d0332082403a47678556059239cc4c30e7109fe172827e8ec711343b5476185ea2b521aac2e506a91d361b88aa484cb0b741324739820e32aa398c4710ecd1bc660286f08e5b0b7c3984729877e1d82359c2dd1bf909fe14e827e8cff0bbc6c3424b85ca092a2b3c2a71a1913de1538e1a87a30bd472b43b98986311c41487d08647130c3e886128637130c13dc2ff0c361fc45e8427785563ad20dfc6d91a31059e177848d09220f4433f86cf0592372a0b2c82f099d05563cb86f2822f18643c74017814e13fc2788619097e18041ec858480230c2c0088b2702ce001c00683090c1a02c455c83b9037d00462b38793014e001c0088155060a1f7400b82c10ec6045c72840178fba059c580816515ea13e427880070f9a0b14639812300b61ffc0e08a890aae005c23d8b1b0d662c5c61c8b1882ab055405341bf82ce2c0418483050c1218643c187bd164a1f1c13b827b1d21055627c84f1037e2e8c74a40a7980a0bfc18d8323169e30141848e410f161834053815486470c6c5a7872d180a001c00886191a7a0c241828601064639d439c811715d61ca218dc31b0ace301427b880506160c243a6479b853a090473d431b980a0bac27b831b169e1e9c7228820863730143cd82e7169e0c6a3c5ce73164d0c6e60282eb09ee02cc3d88e450f160c6c3c047b1980a13dc05987b11cca0c6e041831b17311e6e17583150d3a1a8c3528bdf0c861b6418587c10f363b3c5eb80b909a612a4093881901be1dc23e0c2eb1bda379418487828c6712d43198b348f1713fc27886011cca37ac2c2474d8f7e2f243c9474385ce38fa27bc619180a0c2427b85671ced1cf613582c48acf0bfc60244f7816617fc008832309ee038c2b38d7d1a762ccc74a44f789ee34ea191c4f10a060374191431b846e183418d80a782ce001c00683090c120c14053874301061cf440287c70fd21d34100808f054a00945368ab70fae09ec0a5473d896a1cf43c58bc90f7d1e2e04187c08e87001c00680a702ce1e0c3c987a70f16080415283170d461a9438686d909a6178426a879a8e7b1d0c39e47c1896a1d0c5e487c117ba1ef23a1c7390e862f761528ea71b892f2659a808f107d085e6ef82170e392f062c6867e960f0acc5834ba380be155a5cec4b51ac12b5607a8ad4972f11843b74b7b8be234c418b4b4f8616301259ac4b51c692cce27c84f102ce001c0b283950aae33e2598c09101692ca60a284bb16511cd65b5842115c1055611e816702aa1cd2594c3a319dd138e1ea84e2863f0c1460242f985f20c7a590ce1f062d04a60948a90850309041404b0d8e563112584c5d30f752c1e0c68c3e960b009444c4a9f954a2a7a571c0f50542172c17a8bea95ab11446934ac79b72053a551cb39165e17845984a87876612741ff490789820f62414c1db19d120962558ece901303ac22b8e8c9007131c5ce47fd97c2317217dc2fb045e2f723fcc457099d1fc63bd8612833f056c0cf87208fcf12c43b747db8b6a10023e8c5d30b9e13923e4c44d07d2133466584008f77130c30747a585e21e7e689814e8f2f2f7c62e478f897e184c3bd86148f13015c00a46f189821bc40ac800980ce00223bdc53d0c02157c277436180760d823bac55f0a7e13923b7c4a9099d1dae1f484b108491d9e25e8cd087b30f6427040bd817a2e5a291c3c5069e148c30147618ac201ac1d7400980122f923aec0091d1503de00480f68eaf0024703475180123a7a31fc0090c7d1d2e0048e2a8213002408440fd801203f23a0c0091bb91cde0048e0c8e670024724473180123852395c0091bb51c860048dc882d300240b446fd801234e237dc0091ac9044600481108d530024610454780123662296c009184501d600480748a0b002469945018012316a27ec0090d5113be0048c4889cb0024282401580120052025c01f024a012a229c32b1d8510be5a68b4f0bd22caa1eec6a704470a7411143c98042005c37e8ec50a1607ec0598c3c85b70b6c34f43658a8e0d921aac2a90fcd01de004807700290cde00486fa85fb0f1472f86028027241c00940a98b42388204cc0090ba23772009ca4b149a114c48540099cc6026400482fd0dfe1a9c0098317055602a217ec2fd1b6a134c3a840a981ba1e2204cc2fd1b6a1d44731800901320bc425a80a909a61bcc5ef8151010e0cdc39983c906aa1cda1e4c00905e236d43a884b505fa02a426986f317be054404383370e6602643dd83558612309a19bcdb50ea20bf426986ff0d4e203c0044333854a3aa217ecdb50ea2004c3d280df1051031e155882e80130024054c01309fa13bc03f80df00fa03742c28bc08053025c56a400f8daa1b0a004c2fd0e82004c004800f00521ff4412879701ba1fe405487d11a9202442da8ac68053037c009c02900261e943ed401385fa031c00987410ece134c3798bdf1cc61e5c5fb84c30ff235744014331855e3aa2063c0c709a61bfc3538e6317e61dd43ab82f11aa5031e009872b1cc62fdc39884c309a6031c3a54285855e04867538ec0818f194443440a185ca0aa4189404d898a0282015c4bf0c1d004e00980299b6a1d42009c013099200a45518bc909122a8c261812080530bf400987f10ed6) (q (ReplayFast.packedGroup 6 0x1cbc3ce83c506560cb430c8601022e15ac1848785012616341e78c190e161662299c32906560d0471883a9175e0d64053452d84920ad4381452b86161bc228ac47d09bd142e195832d097630d40a845098ad6180a10ec22d04390f161e28d3a8a0b1a9c407450380fe2052280c76501be1fea27ec5d708890f1623b847d09020f143bc87770ec213fc3af43c588fa11dc22585010da60f1425c84f90dc6196c08b82eb06490f1641384fd091a12b440a83c5100201fc3a48619022e371c18487b50e861f121e2c3290c3e169c1e28b468a0311dc28084bb09722072280c6df0ca6112c27c8c5f0fca13fe182811689fb112c194832f07fd13e6197832b01d61092203c4c51a45100e201848f080d059e04982ef0966059c62c8bdb0592358c379425983620962278c1af02b913be048814d09cb194468c44a1854a0a9c15088e88867034c14b401b84522732008c01b002110c65828a0085bb0b7460343c980fa01fc65e8600877314742b08016800f001c3b5421d800e087213dc00704f50c6e003831a8647001c1914385800e0ee2004c00700110d960038b0c86af001c3c4434b800e1dd219bc0070fa10c7e003877a822f001c08b419f800e067a14bc007066d01de00380768133001c04c4273800e1c8212cc0070eb903de00380f684af001c3a84213800e31d2100c0070c7d07fe003874a8213001c08440fd800e03f20d8c0070e8106be0038736834f001c39541a5800e390a0bec0070df50446003811082ef001c35440c5800e151a061c0070a5901d600380748183001c28240b1800e1bf2057c0070dd1029e003850080a3001c27e404f800e13ba00bc00709c90056003801480230cfc28a8ce2801b1c642ff4007800e00446024007814e08ec00b87f5014e13fc27c80070f2630245dc80c10b261efc2c68b5a800f030c0a480170fea13fc27c8007001a164c3df80b1015d005e0288b4f002e0314061804f0ee21d643a981618b1a025c0b38e7e809f2d3c00b80c5014e013c0b08177046e1e020bbcde9189e1a920b0cb4f002e031425a8161063e05dc0bccc5f17c22f520bbc7ad0fc219f43de4161846e029a062c0a710421e9c06187c70cfa08dc3db40c38462029a00bc0a7046e005a028c0df014e01f427f84f10a06037403f85c10b0a180a027c2ef05e21e0a025c17d1929008e23b84308043010414a401f803e0d9c1a58b4500962dcc5af836b16a20de454b803506ea2dac59280c50d6d007e5af8b2502c22a5c0258b73018605dc35586b10cce18ac5bf801f02f22ce200fc161152e00845a8802306962d1400c80c300a2048c0258b730a5205dc3558c7106ae106c00f839d009e0f5424285e9082a2df20bbc04b16e6058454b834b168a00646e083b1009f058454b802116a2008c1a58b450032030c02780b30096007c1ce817707c1030e0258b7300420d2c0b0801f073a2c945a28a97003218dc60b8dc107622dfc26d80c307c1008600f838316d62c941a58b4502c22a5c00c804b16e60694334866b182e0a5c28485ed08ce2ce40108050834b0694564803b164a058454b804b16e6084c6618901161d069600f838316d6012c5b9834b168a058454b80190bce2df459281a50a1237041fd81a70c6e197c2f68b7f167217ec5bb85770a161f320d3c161152e012c5b9834b168a007467881230256049c59c84a115c906960b08a9700962dcc1a58b45003a2c94358863b0c5633c40958b3916fe05e60d681a3063a2bf41e48b0e82c32c9400f804b16e62d7c1ca87b0803f2d7c0b08a97003e012c5b9834b168a006460b8dc107622c9406183de803f2c94334863702c22a5c1a58b4500962dcc00f8b6b0bce17b45be8b3916fe14ac18e802119e2048c13581a3058a337c587402180421f0200fc63706962d140b08a9700322dfc0bc812300a2008400f8023161e2b941b28b5082f318dc1a58b4502c22a5c00c804b16e615340bc8b5116be136c244843315ca007c3f4804e82f31ad40b08a9706ae106c24484db16bd05de26d8b7e82c32c940b081a5161d05860b08afd035e2c920b0cb2502c203145af416180962dcc592834b168a1e5c5b581b51672006c0b08669182e37041d883df16bd05860258b73186231bc572404b8fae012c59c81b71649012e0d881a7161e00841a58b45003229dc53c85150096198c31b8635182e197c3338c7119da0cfc0bb817919d612b412b825916be05841c28b510c7232e46408c85039609cc1f484b707461a5a0b0cb7d0a3207841a58b4519da0ec419f8c710cce069c5878b250a2a05841948a7714f22b241008cc116ee078c2b880c31cce30e45a885330c72320431081ff07d21a642ae4201961e2de41008ca28cc7069c587802106962d1402580191a02013c5b580b316be0d2c5a285150726198c0bc8ceb04aa2df45f384151b29198e33186af19ba33b2025c34b168a00641b3836d06ee2d445b58b5f0a721ae45728be716fa33ac331829716fe012c26d87e981660f8a3ebca9703722c921a5c7d716e60d2c5af47d78fd21f5c1e08b5e8faf105c5be85e70fae2daa3f4c71316fa1fc43f48b5e8fe3179c5b547e988261f761e083488faf0e2c5af452b8a561f023e6c1ad15f91f060d18b0e83632bf40d88b24834f069c59247b196d61e5e0da85ed16711e3e03583bd17491e2e69e84151a75) (ReplayFast.packedGroup 6 0x100c2208445094a0c62201c10507fd0c6626184a707ea0ca419585d302fa0c641e08b3c8687015c1ff431987320d0c18c43ff80f600521c0c605063d0dfe28c85170c05036600280df01b10df638e8407007601bc0d780aa81b311b4070844b0eb611a422a87690ef20fc4261831b01b2129c3b2875500d60dfc17284b505e2030c563835b01ca348a01cc46d00710cc622f87a0865b117c3fd427388aa117c41340d9898a0fc406c81571b42044400a835b080d055e26283f102ae3314088403988be1dda003c7131a82180a002c0050366001c416862103660c6c40382f103e20ca401c848d04e620ac1fe832d0fb203743be87a501d203940ef87ea865b0b942da8403062509ce17881f1098606cc07080df0fb21df40508ec90f4a1a8c3f580e50d7a0cb201cc1b30636201c17881f1007209cc3ec82e506261a8c35086bd0c9e130c0d98329065e104c1ff877d105604b407280e90fd60cb62eb8ca908e60df4408427383660ca419780e104e507c60d9829b054a0aac15787eb0fb207c43be4039828a06cc197832d0da21b6c3538daf059a1402003c417007212a418d80070ff610441c083310eed077e2618bab060a175c629824919ce0a641358541043230040ef817c870304043d0838100fe1d1a1c0c2f11aa6206a003c417007212ac18d80070fe60a1406f876c800f105c1f88eb30986129c1d583a9066e001a1bfc2ab055e1d6a0cfc4c307e20c2c0888ddf02ba39f407fc44908e633ea01cc4170636105c197832d01fe0e0439f80390eca04043ca8145096a336416a8d530fed00e61c0819f098600e425987f680731f3c39f83290656133c37a86f90da61af42f6837f0ff61fbc1f88473094e14cc01c87f287030ca4197832d0c3e1e540a284b519b2133c3798c19070210343b2438181be01fc1c0440d896a130c75f87df1756161c27c87f6833f187c06e87950eca177c75f82d50fbe3a342eb830504920394159829281ff105c07f819f05360a9415780dd0ebe175c18285fd160e339c3aa840d1d3903fe20b80ff033f067c25984b50c3e1e7207fc32f065a0a9415582af0f961d6c26180ff0f0e051425a854719b1105e002841710023aa415587d5055e03743bc428b85ca3adc1454417800a0ca4197832d0c3609ec30085ff167612bc2b587a3103a0514212874900fe140c20b84ab14fe33ba212c091084a18bc37c84d28bfb0c2c2eb86248a03140432445df865e0cb40a284b519b1151e1668ca08a0312ec41144f986560cb41e5442586560cb4211c4b30799104e0d98329065e037c139c3ff1055001600280df04e50d2607c8103052d09ce139834907fa188427c8329065e0ffc36b86c50c3e1e64633879c87fb06cc208882b095a205a1a4c27307fa0d24208c4a90956204a1a4c27307fa12e46d384b9028a0cbc19683490c910e062918a7086930ca41958a7114e629d41c0834887fb12e40a281b306520cbc196882b102e148c25683ff0da229c4324427380fe1ecc1394365857235b2139c005036609cc40381b30e9e0d943d4807b01ee200a1b2c1b3097200943ec82ab0c762c82139c005024609cc28084a909620ca4197832b09961bcc37a86f90d9a1b4c386842307fa0b2e2d786030ad6176c2ce4273800a037c1398ea9055603743e9427389620ca419784a91ac218dc0cf86f50bbe3a62002c00503661df413984a90eee03843ad82cb06ca186c3b2436583661df4169c2ab1d510b2e0d9877d04e612a43bb84ab0eda3acc194832b0c0217fc635857b0b6e1d6c00b8b3b0eaa0b2c2e5875f06ca14fc5e2841117650b2e0d9877d065e0cac21186e30d222b8c3af85d506ca14fc5e5427383661df4195832f04e6170c21186e10dee12c4265427383661df425882730c361d940d9877d033e18d4155877701c21d6a139c1b30efa12c4197832b16761d5413983050a8e1d7a139c1b30efa18442c3877306560cb45de83ca833f0cbc19684cf04e61bcc16682cb0c91001621280eb033e17f4002833101ca32c43ca4273865e0cb40b282d305aa3362002c0e501d603bc25880050e4e1e843c680d900721e6403d801509a60cbc19586f30d9a108c2e182b70e2900e6194832d0956133c62a83b2800b0cac1968087000a09cc40d863909a500160728005007600e420980e3171e1f8a209c32906562cf42098b4a884b067c195832f0962109437086f709a513e630f87a0879f131c13d419f8bfa06cc415819f0f520f3c25c80eb09f2201c36f86e30cb618ac3a7814d0c770244411462b836603843ec807d0f72186c6b685ff0c020a6c2d7856b1a95067e263830b033d17f62fe862a8c731b2c1e64637865e0cac21186dd0fcd18ae194832f0c4212c4254862a8c6b12a4194832f0c571dbc37a86d307fd18860d987a90c3f32c40048c088bfb06cc197832d028a0f3c25c80eb09f21b8c370865b029e0b5437284a9095a201c40b861b00fe0a0c3a7400f8766003c1ff44038d8e100a2f6c5b5080517a620e85568b4f35f430c8d7a86fb0ca4195837c8817102c2fe45718b7e30022aec4b90a8f03d40bf8c4b0849142e17880910a15103617782f10f090ee667a840c836706cc194832b1a7a186427f83c50e2618045d98c7b0056150c2d085d9077210da1e7c4b909f2312c434437d8aa20df21e2c309022d06ce0d9852b078a))) (q (ReplayFast.packedGroup 6 0x3744a242458cfa29120f7c06d0c3e25741958a4501be02447438d8e81a3191c598406d80da0cac5268925004a284415483170d3a2f7c068897505e212ba068c06d065629340f78925004a284415483170d4218b432786a30e1a190c34f86d30d0619bc4dc82e901a2298c285824514d6098c38e850101ca28bc12585c31bbe161c2c8858f0b32029c2844263810e02d2122c2a908ce15cc2da8d210bda091412082630bea395429385cd19d9142e036832b03de00944dc8a11149a249415489e914d2024c2c6850a8a57119c3ed40d18616131c2bb82cf016a16640e480870b0e0342036c06d0656187c14288bf05e2391448e45018e3a01ec084410f85ce12ac2bb85011b8a12641db86c90d4e19dc087450185ce1bd437f866f0d4e043e16782d11bd101b6036832b1212043c4ae846d0bbd043e484846d1d821bdc327810f13fa0ab46c784e7810e1c74052c0e50259028e05280a30185043e76086f70c9e11b408784e71435043e64682b31c0209240ec810f0ead139e15380d7025a06bc72d406d83de08f44cf89d503960cac484852f1d821bcc37c86ff0cf23064321806d13fa0ba42808271148a12cc049858d0a56139c1e946378b6a3382280c90913fa0ab450d82c505e6090453d8a7d0d310b3e2bb81ea80db267c19589091d821bcc33c846d059e286c0708c8d090a2914049858d159a01b45d042cf85e6291404982678b1a327a0f7c32b03de074c1338925149a009450882a9062e1a8c321861f016a021c114801b02360b3c56d426783de020c1f082670a0218ec31b863f8dfe1a9c7304637850a245c2558bdb1239140612a8bf10c6d099e4848a3f148a11b42598ec10de6306413389fd055a08a420882c51709099e484830903a62fc46fb8a1b054e140413381910c4b16042be80168a0303842428ba683df07bc280452f8c7e0caa273c447040907be195861f0106306c0f785af0ca20c146298caf047e139c4928a4d14220abc31244e78c7e18ec29782e5062a1a7434f8bdf0d06139c73d8825055222fa328c5af0106046c39e8cf705c60bac3288e27059e2b72328c63f0c6e0b9418a869d0d3e2f7c34184e70f3620944a846378c6e0a1447e463f93aa2f244ae463b850a23c20eac2b30492314c68a81d503fd18e62e185e11bb2377a2b9c5b51cf5153e2a785730b3918de14282a511e203847448ea88c6b12cc049862f8b1a34721eec6ff05ca0f72315c5770b3118a62bb8e388c4b0c5c5fc8e7a8c47120461443b386720eca310c2a50e35184624083de89cf259c59a89dc886f12d421b40018002139a2efc5df1b1d17f65ed86511b65177e0488a448b5b02b456585178a2e24dc049896c8a8f15dc33f4425897611020b5c2f108490016002816a8a83001431444e7800a139a000c005000114ce00286228a5f0bc417789368a57012405b451998ba291228bc08f0122278a11ac2351a8503460688dde8a23020c4ee8a5b02cf16340b3450b85de072c6b88d7e8a0708ac15e8c8a8a03020c5cc44f98d3a2f7c257cde514d111061518df0886f12cc4b6442585da254220bce89090a2c6a209c18d0a5e021c288440d8fda2cd21fec4bb0b1a025c62e8c331a390a361468c5e868712145b6432b865621541a1852b11550d0e19588550616131c206886f07fa0d0c14288928823074c60989cd0b0e021c68e440d83f638ba202c2af02c90ff607b884287830bbc62c43458a7a36f470b824909e50cae1fe88ab096a0d141fe88ab0782186c202886f010622746e286ff0d4e12ac44982f118b20c5c17282a5065621f2202c3fd11560f0430d889302c2228a1fec32906890f061a286010ad6371c44e8dc50dea1b046cd88a2875b0604137434590c60d0c4498345096a0eb21a2c3431126218c1a283ad915618641e2860110de15ac33f43458686224c17888631bd21a9436c8d61114e134c06f8c0e86870144198c61b0f663782197c0ad15950cae5f8888686531864732419f87520eac19b819e864f0c7c1a5843e85fb0c1419341f184a206c20d9c3f50b59055e0d284a70ac2180207fcddf07e2131c38e80ff088500e62c682f71ae500160d98039000a055c4158451105a0c6c40384670efa03743ec82e50b6a04043d482f103e2112c194832f01a60bf4189869f0d061b4c3cd8e7b080a1fac11f83fd060a041c14c83ff0082111217ec1b3007200140ab882b08ce1df40698451105a0374231881106520cac2e782fd167a0d6c21b806b0029055e0d98039000a055c416845b0661055e06f80390366130c1f884a7000a112c0ab87a90686175c251882301ca12ec18d880705e207c456382e501c21f621a1c31b036600e43be81570f521fac15380e9000a11bc40884c307e2129c225832906560384162834301860d6c59543438986000c1d68c2b19522bb41a2833682af130c1f884a70686044403781568687130c634433181be1df2196c21b00aa00520aec4c50222057218ccbf90f3509ce1728eca81b30f042914039800a036418c827300720404198832d08be206a196c31b000a036401c832d01a6117c234880d0a160d6c14b874686470cdc19187bb061236fa18cc27303660ca419583190686001c03f83e317590d0e194832b08190c66195832906860c64206c52316790d0e261844b07ee110407d80388633130c22580390686) (q (ReplayFast.packedGroup 6 0x1be45ef870d0df6317c11bc9590dbe24a20ebc237056605ec61f819503ad1bee4a48c5d142d1bc625984b512b11ba64818905116a055625581548dcb11b41578eb88dc70bbc6f446e1854a0c5a36fc58d0c551b76173871a8db70a1448946d782ba13241f0823d16311b2e2d58ea48d8f11cc65446bd8a7210fa0ebc1d70b2518961bf855688870cdc221400d8c020034312415d8082057464941d783ae243a35dc4c30c0a112229bc57d15d113f608384fc80c70d6429b8444806b130c5d5403180c600c401a8d228d6f0d6c021434f87320e7c2aa834e82bb186c020400b80161c240ae46a985c616ac2d484428cbb023c04988ba8b5716ac171465386f60dd4550433d867a2dd2306c59516ad17e604b888e82ab05545ed456d815a09b455f401980321c92136c56d04da25622b6c091012624ca2b4c4c30afa16043998337188d15963538bf28a8b0cdc3dd44f187e210fc01f8ca8894b02fc4b2446b8a7211121e6c4b307460f3220ec45f1941101e043841d080d0e6e261839a886b16dc214c1b10709059622f81648737175c5d5839b0889108e2eb8294883b0d4421143f78556117c754439b8b0e0d441e9436d850a22c219ec36b16a509b604789d080b3110c21f8105186d010602c80df008102be4358c5d111d010602c80dd00b2132402081f704da173c2e983370c4a0dfc30180af0d7611ec03083a084db143423d84c31c6e110c1fb866a8083010402c889703ee130c26483e3000e020c34b850d06d9065e0e98cbe82e70bc475740598992016426183f1094e020c070833c80b310d426184c901060f840b9848b08d6148c02c85d70b9e174c21581570c4a095c30484290c0501665b084c300f207fc1ad844907ea01640cb86250aa61aa20cbc4c30c2e0b7c03c81ff06b61124252860304da15a40fc85bd04ae065c278405980f207fc0fa860d00b232ec70b82690c05016620e8059073511ae04184c30a8a038a0b9c041086a191c261817316da175c2e785d30c1211ac312860304ae10a667b86ec82e705cc214454583ee1a5a292c4b31a3911ae16284a1165d10d607280410986132432381110106226c1f08523019619ac08a8031007e1adc2358435085a33d430b82eb1d1a0a14418446b873210a2229cd950b2510a623584c901060f945aa4253896a39aa0b9c4430ca60562020c17301be114c0fb81730a1a04042618429089601e40418697075e19ac25383f50a8a111471b8351006a0d740208e0b0c4a005c301837f0a4a050c261829b04a62eac2c383170d3a1a9460c86d90d96124424684a909560f2c52c42538536094c0e08caf062e0bac34e86a517be1b6436584a90956198c6f28a588a8b130c0fb807901060ebc25383f50d2e13241f085d70ba60e0419b85a90c4a013c1bf8609195e1512286c10501f619aa214c17308a607dc041852309920f84261869706db19ac03c83af094e130c5aa8b3f08f604fc2158429027a2cb45a48a8f06da27b45d584fb19060a52229c0dd02e7130c0b983f101c2129c04184c309920cf61f08cf5175612841628b2c82e7130c0b981f701061a5c07141f78afa13ac30141738992187c0fa808307c202b40b98abf035e024474041f581ae074c1848bed04d2180c60d858102d31ccc0b441738992020c1f080d70cd6148c12a81e109a62d5459f86f50df2122c369870d06ce0d6c5a48b190832143460d81f503ee011400c85af15f22d641cd817302be17e419e854b0cba12a4200856d0b360fac229406f8aca01bc1d744a18d8e128435e46cb97b6134425a845f12d51b1e25086c6821b045408680148d8f0abc15588e68d7b23d415689ea8d73117c44246b7909e36144404653888a0d6c32946b589162db2357c4e90a6e0d3c1ce464788be11b442045a184920a620cbc1970346305475583f50b421122278c5530a91044603c8110860f0c1c278441989a6191c05c4347868e1062354c35d032e152234cc6250c051a5e00583f715d11a4637f86a71d5d196e082865a8cd701e400a40c785ca031c26841af88da117c48d415987ee038a085c4c5060e056c0ac810b035d19a622f895a8cc712a425589648cbf11ec71b465b81f600521abc47b002a0d5c6c046358c6a2562329c07903fd19466818ca88a2f177c0368d0f0ca213242ef8dc707c2145a328c5df158518ee03685df0c0217fc7368cf71aea0bfc73745df8c3601b228bc32b0a2e02b456c45cd8016033467945ad8c32371a257c4bb095d118e23185b50be915d60488b2080db01b4285c619078a2cec285452f860e1bc2293c4ab08ba0ce4266851198aa0ed2285c5ad0655142674483428a03117c4da44f985ce318a131c317055e2342125c4a90956297a036c06d065600945088a4d0c3e25d415582f109f20c5a0b8c57502e207a2000c16f02e200020f7c577076d01b60f7806d0656098c12584b50a020b9c7678be30952024406f8a648a030bc472289b0895f0b9c5f7424b8c3e092c75480df12e1092e155824a84c712bc04181ef00da0cac30f826305e214047228a5a8a0312d425588251b8a3b3417286ff14161a9c5f88317054a28aa131c96d12ce12cc25584d104c61bfc0b586a717e20c5c1558944895f07bc036832b0c3e140425785108a0324dc0b3896c895f12ac4128e7f05ca023c06e89c284c712ac62c82e50497) (ReplayFast.packedGroup 6 0x115c6d6440392ba314450d40718476350a026c2f710110106038831b0806240c020848d092212a448a80e111d60aac754831708961a743518c190d161c3439388f9009a22e431c89130c8a0394203404d80e20c6c2018903009a20f424684a9122a038447582ab062e1a745ef86fc891b01c418d8403120601340ae88cb05ce3b3c30f88b8809b010418484c300e20c6c2018903009a123424984950952245430f80e1117223ac17882e505563abc26a869d0d4a03945ef868b0db205442698087089632a42e185d7070223e412086b31c31013620180710636240c020804d117212d417884d10dfe1a9c6f4807d11951bf671d8912880f101c38e46e985ce0b944c246e585da0bc44a64403850a100a31bc2e50dc9100e201846d09a61be4321861f063601c44468957166228ea201c041009a0c6c03886fd12ae12d420186e91d81100e18d8071096a11b402082711476134c37986f50df21bdc60c86d30e1a193c31680350b42161c4fb82ad0e4e28f431b85b5080604b4097849d07d617d42f883790a620f2a393c0350b0e37fc31546fd883601f428b46e98de61bfc5ef86a70dd2203c4958c5f13251bc66d4860087bb0a7c09643c18aee353a038c61f00e10cce7538bda85fb0a9c1748241166d06062b0858480e301c417e831b116a06040ae810f1159060603882fd063622d42558041030222b417385770782134462c86f905da1c3429288b2830322d40c08075117622c445984b307ba371217ec07105fa05740208309096a12ac26886f50dfe1b0435386fd010a0fcc0ec806b05c63a941f880e30e0a09a4301856b1b360ccc40789048667232446386f106651bf637e82fd80e20c6c020807d05fa08c425584b509a21bfc35386f50d821c9c73f80870e4a163c2c882570ad6203c6cd88cc8e4f12ac25a84d10bb71bd436085da8e4b0c241108d9d031e07fa2d0c3090986175c01a8c530b1e086434b85a1022b045414b42fd863612ac25a84d10dfe1a9c37a86c105fa176e46485771b3624122cbc70d0a4b374401a42fd85e2203c75788c480e301c417e831b02ba14942bb810f1d821bd436087248a4b0a1449442fd80e2057425584b505fa13443798bdf1832317c18d8525095612d426886ff0d4e1be438686f50d82203c2bb8d9b0b32161c01a8a168a4b1494142898e8a4b00d42c38525050a266a292c0910a490bf625a84ab09a21bcc5ef8c5f0dfe1a9c37c870d00e2057402084c906360bf463085d7006a007c2c383e10e4e15dc2cb8b590bb617ec5ae472790ba0bc405086d710b10bf625a888105e20bf2390c18d03851c161808c7e85fb216c17e888080e33b0414286f500e21c8438247259b362562382c6c100fa1b8e494872512b118ae30185b70b7606c401a409d813a027c00a4071895612d43d7828500e21c8425a86f317be317c03e898f0aee1bd436085699b36285a216c09f031e0882038c28500e108b60c68705139901c639084b50e32010437986f90e1a0c0425a84ab00fa08b403882490e460b8c0ec83af0986175c01a858704321b8c21685a08407180465e820280e31bd436986f90e1a1324379807100fa08b41d18d8d0dee18b43278c1904e212d425584c30bae00d42c386e30796122c1b3862b133a260415685b50c6e04b42f883eb0a6101c626480410de61be43868c19060212d425583f100ea08b41d184c30bae00d475285870b1e01bc1d786e3079601c4239835105c6367c1188264845b266c01a85771ba106061848e33061208b40e9856903f205a60c0816880eb087404f8197049e01d2392c5771b3508ce1198d4288c312d423047219aaa010238cc4ab0f5d19d62bb869b0cea3542389c1cb05ee0e8c2c68d688d3712ac36c869b1acd1c2607482a70f3d1c0e2ee812c88c3118476446fd89921bee1f087c28de311b422f88ce8dc730645ef814507460f2c1a8843f088a0f9c072864905aa053a370c46908da22da36dc3f1186e10fa2f6c46d08d2236a232c46d08d2117c48642398c3608e2020c31b0081075e23281d68ae70abc2b944f9896213e2226c44d0fcd100e23385ec81f703ec201451782ba145a00dc1d300351b5e1808b0682970a740a544f989521f2226ac2f1158d101625484f885fb0b9c2368404840703142ff41d7867217b2020c04103ae237436b820305e21b9417384d512f5075e36b82030082058436d40418dae0a1417e86d704060bc425a84ab09a21bfc353880f1186010425584d10dfe1a9c75788d50956130c3708bab0bae0c140eb46e189a21bfc35386e111ad0bf636b8203096a12ac26886ff0d4e1b8c17886f317be053c07284d51d5e0c5c462829b054a0bf446344d580fa0102101c6d70c3e080c14288b884071b5c30f8203050a22ba223c6ff0d4e1b8a1e0c4b311750b2617383c084071b5c261861f08361bc45d586fb0b0e09c414284ab09a21be438686f3183219e417788bb074613541e583c10aa20b2422382028de31bc437dc4b3050a22ea378c4ab050a134437f86a70dc222ca374c90318be285236bc6d70c3e1ba44e78933096a236425584d10de62f7c62f89c708da130c5d5858700fa25e42bb81aa8dd3130c30f807d0dd22eac2c386fd0de212ac26886f30df22f7c386823718ba18ac4cd46e98c3e1ba437d86fd9476255c33e89988df71bc425584d10de6))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc36e43c18c2a184c667853d1b7a17642158da2877312ec38943a58b52185a194c09112090b6e0ec8084852f0bbc14e824105b61b720b6c16d06520a5c5dd8844852f05b41e78329118205b448c891f07fa3554472416d865205b4422802511e6242c15583170d3a2f7c30f88c11c76247a0b6c61f06522304194891912160bc403e88d30aee37a433f869f0d462394337870d061239a40f48e39039205b44888665052e027c2cc859d0b0e152c6bc8e1286530ca4132433584622732132c4bf09fe186469e86010a3a16142af85610056129c279842b1a75097600f8bff16d217845b84237976e2f341bb8aac80971604025420983a60c04104421f954e2ec454f40ef91f60a94482404d83da01340068041043e115c12e82a701dd087e512806d147e187c1768967096a1104173807d135507b610f804d001a0104264861b18d60f3c11b846d090a046c31d81ed15e5097650a82af04c9087e020825d0c76115c026800d043e128413280ef81de115c26985630ded09967548a14843f18ec1e7861b0236087a12ec61f0456003402680410942097422b81ed04ca27bc49f82c7849e123c75f426584ca1b941aa80a1129a1a74120864484cb255c6398a1484bb28944b38a05147e03a425a82e509a9087e57381ed81de03ac4a640658b0e3512026c61f04ca0974006804101c201344b389570cc60192026c46d096a013410f8bf103da12a475089a9050f0b9c71141ed81d612d40a284cf101207b437982d505e21b3451e83e90ec633641e38a3a843f0cd45ef869d0de6087c5f98ea0809b28fc125804c84cb0ac412ec00d0082099414382c7127e09744ab4345860a185c6c98298858f01040068265050e115c16384d2866b21a47498324858f01040068265050e1bcc5ef8869066a27da143ca3f12ce2814178863684cb132411583e103aa115c30d8bcf1ad601042648c4284bb115c1548ea8849f0bd42e58a84846f0bfc6ac423581de03ac4a4421f89621fe2101c2e71d9d009e182802681db0acc55a404d88da0132032c4b108ae013626785650dfd0036142800c804f092411a400d8c3e003405984ab03aa12c422b84cd0dea1bdc34186c10da6193c0268027040624a43c8808500ca01a427b8949060a314c171893d047e0ab435982e904ba09840968e5502de16bc07680e70a82180c358856b067e0ed2101c027001a02cc02684ab03aa115c25884cd0dea19bc3798bdf1012357416882c7059e266a013c4c9001a02cc0ea84570082080c18481d301660f845b08b55090a009c6218c1b043d080e006804d040612ac05981d508ae12c426686f3183218d44994203808212ac00680b303aa01342648457096213343798bdf01d61b9c0bf8d5d010e080c1f08a1716aa2b7c0cb8c4318360992101c26d0dcd0756020863a809b132405986fa804f182c1dc400d8c3e12ac1a2846d03aa12c426786f70c9e0034013804d09ee2522026c4ab08da12c426786f317be01342bb86f50d8205fc2b4404d925205fc4c7402789560a1c1a281d508da12c426786f90e1a1bcc366800d04920384013895b07d20acc11b89330dae351c68d4027895612c426786f301c20f046298249060a051440480eb05aa009c39181d9040612ac25884cf0de61b341d7804d074633641f384a70c0e1b5a026ca430c7228ca013c4ab10120b5425884cf0de62f7c373804d01d60514366824f07d228cc3b185770c92171c1d183a50a4e009a1e0c4b1095624a40a2880905aa26741f486490746266a0eac041068a0a1c236800d09560cac4ae84b503aa133c18282490de62f7c159872713aa1c8c118841304050d161438041068a132422b861b06850d1614380410c7a0caa183c4c90a110a1e30f800d050e0c1c25584b108ae133c37a86c10dc612ac2588457099e1bd4360834513f20f044c04345895612c422b84cf066b1bdc3278490860f0a1c020895d00820034143899f0aee12d46e286f50d82366c522428780821324115832b08ae186c6b583e118862f3a115c2ff0c3618046888d6d079232ec66d880b05c60a1c67f40a584760c82006c4ab00820034052822b00fa01b444084b108ae133c37b82398c9e13da115c503008218f411582ff0c360cd41a28cb684570cac08d823901d608aa11cc84d01de08ae30d8ae6814b00342558041014a08ac2588457099e1bdc327807d110221d407783dc83ab12ac20140a5958200342558041099202942588457099e1bcc5ef807d079e186c08d884907c201342468af0814b08e4195400d801a2fc400684ab00820294115807d10d601340ea884e846709241828232849f256c02689d2846b1bb4119c2b31a4a03142ea8195187d0296158800d895608d40cb824f001a08cc2588457099e1bcc37b8bdf0c9e01f443a8519098e0ab405283068a33213c37384e7810e006a119c041045701f4195400d860a08cc1e7822b03a6186c0068591043d08d6255804109ce146411a861f055a1c6228cc6fd055a27f2273c4ab008208d428c84b108ae133c37986f71832193c03e886b009a213c22b84b1111e16342738d1c8e3324f402689bc8a33275428c861f12b9146625a87190de62f7c28c4727895636c404b8a448dfb01c419546b38b6a3622322c68b0acd10461148410868731ac1a146398b861b5a248c2ad080d1236077884c880f) (q (ReplayFast.packedGroup 6 0x1e7a01bc071013e00444af8037148e19f44eb80a18dae0acc050819b0c0500de008895f013e290452383b913ae168412486d7056608c40c683811d3600dc64c40ed8cfa291a04fc07f0022027c11589a0813f0044076816d013e356c520811503fa28742bb8c73149a130c1848a470976317c14686570b861c346e941fd8022086204fc011022a0ab404f4115845627fa076c22b12bd027e00882190022356c520857703fa293401a8a470b0e12ec2cc84c3006a163c34b85871ab629043858c19013e045407641fd9ab6290422d80eb03fa0b44110864d025908862bb82e90cde07aa10ccd5b1482275c1fe8a46840f16fc71841f98d8e30ba0cdc3090b7a066a0f3c56b03cd01667188058836707e42bd857f08520cdc2dc81b283f3180c44582570b7a16441c241d78b760d1a0e5c2bb0529054e04b858d02a6196464f41c58c423694571419b8b7205e40d88c3f1052066c0624179870220a40d340ed831a08c40fc8381044102862bd857f034d004600880a100fe26b2050c07f0c3e02846fd82e701da00444b48a2705460c3c34e8bdf1c9e317a050c07f0141052e17182190531028630f82e701da00444b482f10696277c407869d1c462f7c53185d714ba12ec0a8814f010e039405040ed861a019603f8064814308c40fc405f85522fec0504011802203b40bc4011861a0ec403280ed0aee0b9c091805f1c4e187c6fd895306221a7434f86a30d1619bc360870d1c72052c0f481eb1272072416b830905c6159c67b89750c0625bc3948d4f0d960ed425682550021017e076805f02f3187c497405f81da0c341d88065055e0c5c351870d0aee38e430f896f12c61b7c2ce89390a960634118805f03820714159818282970b9c1e340ed861a0ec403280ed0296072c61281791329072e0e5830d0246389c173820705e237a4350864f01c208b45168a6701d2075a116c2f11bd21a8c386857709762c842cc80870b0e08c4392420785e2283421289f283970c340918e2705e2124417381cb088212ec2a389e4839705244e581cb1459075e233812c81db0c140a582f1061a0ec403281d701da175c10386d71319081e01a85870aee37a460686a281db03b44d9898d1372388c166849f01c226da076c2f105ce37a434e8bdf064a284453482af09761354072818d01d9075e178849105ce15dc6f482af1c461a8c3868525029227a40e58a688297075c18683b100ca052c1548123061a08c412a8bfc82970c341d8806505e20b9415483130d3a2f7c0eb814b040e272c71489e4840f0bc417282a906261a745ef81450292072c1038a2c829725fc4ca8c5f01d2052a103cc5f09360a5a0fcc3010459075e0fc8207006a161c18683b100ca0bc417282a906261a8c386869f0da61a7460c81f904e216642b585770c0618ac4d98c250b5e26dc1d184d5095a14ac23381d707960fac2988b7a8307357c0c14207861a0ec403282f105ca0aa418986a30e1a1a745ef835514d226e425d857702a216640438587031a08c411041f985e20c341d8806503f225fc2bb8ce506aa1a8c2cb89e883f30bc4050869d0d462f7c3868c5d064a26cc53485771c7200d42eb84c314a607e453383f108e6368c21f83590b2507e617880a10d42193c34f86830d3a19e415484670ae604b416b823f01ca0d120f9c1f31896054a0e5c7fd091901960328a4102da07e44b4807d135a0b9c5dc8c091c5a277c0438a5d1bf2289c0e5858d040e19ec351862083f301f4032816d075a26b40fc8a2714820bc41528d7f0d3e1a0c1d941f994820e5c407869d17be07e21d9c0df01ba298427b8a06875b01944ef89ad069719f452e41f9861208c415d8a5d0976104a04fc0871a3a291a032c16d00ca01f404f416983a607e41848e3302d10bce12485d5034e03141d6409f85e6027c4d08a1d0aee037c06e8a4b13fe109c25685b505d209041308e030d0d027e4d08577148e2ee44af84bb0746037c06e83490866292c4ff8053013e066402184ad06a2353c35f86c318321b541e5877f0b0e00d452642f39342275c0e583b3143a0bcc1a5895f02023024526808707ba291a1a5c9a10696275a1d9c9a113ae38b44af834b8772291a032c07d00c90416222834b0c0101960b685090a4e019430f80dd01be24bc219898d136e12b404f805309760bc41d183b7132a140c34086870d161b1457183b313722694082818f0d6d0ede15582e5013e014c1a4819900860d44188869d0d3e306436983cb0efe161c01a89b880cb149c1848bb90aee037406f84330a7a15dc1d182f100ca109c2a08a0f095a35fc34283b68a83027c2bb8ce50d3e1a8c337870d1cd2166465981c90b0e35da032c4bb05e2027c029857707460d240cc804306a215040328d4f095a339450740658d7e1b2460c867700c9150634e869f183219bc032c3cb00ca39a2293c61f0a4e24bc4bf8c2501ba025c4c6862f05ca1b3c35385188a4f15dc29383b901ba037c29ec9470ce225ca293c0dd01be271433889e68a1314240b6451985561c6a284c0dd01be26cc5068a670aee19c2281c9b7132a13de2da879a899b037406f86011a9a17fa263c3f10de112464d983fd12fd0806300857d0401052e24d814a891b36bc18982ef1271100e32e88df012222ba1eec4b707462f021e3c3c71aa10ece25683a307650f2629d8624878f) (ReplayFast.packedGroup 6 0xa740b4418585560b941208693039206142c385990b36078c2f381e4830b0c2462382270b86061413f4257860a0a620bbc4a7075605da127cccb0efd09262eb81fe845716d4114c241054209820fac5b503e907fe15d8d8282cb0aac0b241f5854238f20eec1dd1ac1077e6cd888e83bb3aec2ce41d98de62f7c0bf86f90c8622045988a1683671154280419b896a133c0cac5050dfd01c622f807082f7263c2fe899a82d70244129416981ea1352077c0dd006d036e22f8a3c81af117c4ce40a1803e2b7c2108b48806f00dc12a81f5002501de01b8255002601342c1822902d100de01b804104aa004c03b8301049203843828723060e035c0ec8015033617ec2c285210566383a03bc195006e187c07080411d12013403b80db02f6028206dc8b5045622ca050c28f05e20bd447a4077809a01040ef81d5124212d40b581dc806f00dc03b80a118d61192050c03700ee132463586b480ef00dc05083d716c100de0778255002602842df8eb3006e08c406d8255002610b403b4189896210da077c0a101de132412a80130462105a050c0e1014103be12a81b30025028612a801304ae132430f824f04aa004c0fd822f03660284242806d02362b840ff818f16160624597827501de22041578836831309540d681b7036a09ac57d8b6315222da4289818881df09d41318d8f01de02444594263850a08d212bc1b31d11093e12a8013099206cc20b41ff80f607fa10fcaa7043e2ec43a68aa8840f3a0c5d341a18aa6155400b419584aa0bec009417b88363a2424784ab02f623e20bac4030ddd0316272817e8027006420d824f0025009e45a817f11e9004e30f80a5003203140ba80e1004e004c0418195122a12ac319807d1081065620d8e8902c20bdc254844d1d1a1bfc07280f50d4e0c5c14d88fb04920c1437682068027106c2648013035e2412013c0e1116a22f422686ff0d4e0c5c1528027116505d606280190836187c2648457009a05d46e340c58c3e006420d8257014a098c17b828d01c23a241348c530566031474d8cd301ca170c7698e8c818b0acc12481a10326065413780c503fd09a620d80e11d120bdc03f804d04d20a3c247817a851f12c42678e8d0dfe03d435388f5101e231a146c0190836132414a426991ea0a3446342638962106c12b82691d12098c03f804c84d301fc72c804d0ad622d433f88ac84c722d445688bd05de101212bc4c9047a0a52127c61b18d60c1a038c469134500660388018848f013448b424588be11a4527423388be218210cc45f1259077e02688be81fb16c41f585c5048e167a00cc0a50032187c07e41d5809a24220d7cd9118b903f603e80fd035e12d406e81d500fe013448b88d109560b220eec4a90ede318c37f82e70d4e098a0eac245133d06be06e81d50082038417b84b502c206bc0ee869d0d4a2f7c36c814f0ede039448d81df189a28a20eecde9062e0abc46641d581c236340ea86f309a5075602082f7096a2f7c62e814f120a039407481df142d03f607e895d01ba0a1445f40fd81ba01fc02040198c3e029406e806d02ba08f407080fd03aa132458c8bc90c8e006458d40fd899201b40ae81d501c208f47408b1b00322c62052c0a500fa0772052c0fd014a26f46ad81dc814b03f44bb82e70c3e24c417880a503ba12d403f80df1382276c22f8c6283bb03f443381dd12ee086469589bc843303f443381dd12ee145c22a861f12620bc410c41dd81fa07744de861f1262029406f89c104661d841b289ba846703f40ee89bd0636270a0eec61f01fa24c4407869d17be38ec4df40c583ba0312103c2f319cd05ee07a824e81fb0374052c0fd0466270c07e88d50c3e24c40bd89bb01d6081c25a861b137e13bc052886684670c6c10342199aa626fa103c0fd11aa0a144de40fd80e203f20bdc0eb08da0b1a07ec61f02f601fc02080fd009a238c45788dd0962371437f86a700fa203c461417b852e187c1038517051e0574264834302ea01340708c1b185a2384134821882eb05ec0f083b10ae2160c2428b6515f6143c0ba86610e0e15e42ac855b04ae08cc5b3853f0236181439a8b4a852f081c07084c902ba105a103c61f040e132411e841b052b038420b428f88360a3a103c06d047a2c6402084c900322c6c2f680ad1572081c7408647012206ba00cc3b1015a0f8c55c8367072a0e0c1c9838b15122c5c58e8b15003a14a400c40fd91b200344e7409b981232c404d80fc851f11b422a88e2851b111c68c419f898a30ec759819e849b1154036422d88422d4a115c2a51d69088626485f709122db210ccd250b5e13e20fec2f71a59075e571871f1c7903e607c8e08833b2aac08cc653046d00fe01f81188337180c12b826b0baa067466941158b023ac2084c08702121c72076c2df05c20aec147409f806a14b439c8d9509d6164a008c07d002101c615e8d6c80cb016c5f440378c0a09340d840118c3e019400889a1006e0afc032898d006e00444d0892f1ada0ae44ca8c73063626e2032c06500e200dc00882bf12bd01c601b801100ca257c4a382c304762c4c6a182a112a5019601b80711aaa048c032405988ea0fc40eb84c3070a10a42e785b700b101c601b881f002203b44eb4037802200dc6ad89a0806f356c01b809f0022257c008890b143a03a417a8e2701c2292c2338a470976))) (q (ReplayFast.packedGroup 6 0xf945da80730c5228d2039c4cf0dea1b4c19c877f13e9010e02c80710042187c4ab8043096a28f46b086f50da601640388a3d01de27dc2da8ea1010a01ac0bd4043896a28f46b086f50da63a8407789f70efe01b2010c0df004201c402c8e87017a382a010c0df004201c402c8ea10c3e03bc02180bd012a017625a84cf0dea1b0436980bb001e05944fa404380b201c4750861f02a2133c37a86f90da61c34010807100b23a84077805d0c5227d451b877f1469008603880590c3e03bc4ab84b5008602f40398433004228c20bdc40107ce3a9205dc4ab09961bd436085771b36290a010c65b01de27dc51e85b51c163a842a884c309961bd437b86d30c5a33842f7846307ce170c14d82a10892008450a409d8b6a0a840eb405d8c3e01c407780df1d0e034c02980bb149227ec2bb82e90d3619d434789d315c6027402e8a18817703bc30f807101be3a1c0a880bb0956132c37a86c10da605962da8401093a07ba05dc4ab0aee358437a86c100cb353c4fc40538956054449e895d12b6093c6b040438992255c4fb8a3f0306037c7508a3d08661dfc02986d10d162b8c50a8349044a0aec0c980650176070c02183870905054625884b512b903f62888dc481e7152c0f2409592b6003c4aa407182a203f425a84ab00e207242684071895601c407e809501e5054603880fd05e2025402c80ef10be2614757869d17be37944d340f381de2164766898680e303f417884b5012a016406f80f3095605441728165017a01c43b3416585ca0bc425a81b30ecd054602c809501fa037c07984ab05e212d407781db1312054437a86ff017a1b0436986a713162fd42d786030ad6366c0ca40f381de1ba44c289a9095203ca0a8c0ef1312003c4c140fd812a187c07e80df043103f60c284d2812b043c04a40c785e212d406340bd8866014c039865b01a6037c291847b06ae0d6c1cc839d017a06a435b400f89560ce422e80fd0dea132c24c8497001d03f636086d3150d03ce1788164812b037c04a80f3096a0b9c02c82030952226c5f1809114b1025607980ef012a016406f80730866196c029852305e212d417380fd02f6050c14d8daf0d3a1a945ef86d902a2021c269824506b61adc0d4839c82f70bc4225828a81fb0b9c50184a9083903ce02c861f01de24fc15583170d4a1b6406f84a481e30c6411140ed896203b204ac0df01e20b9c41280f105e212d4173805901de03cc1258a05012a1d9a079c05901de1154178819b0952280c75781bf0d4903c6077861f00b2043c49f896712ca0aac753844c81db11543b3409588be297a02cc09500b2187c494807f10ba03b406f899d095218cc4bc80fb049205ea076c0df012a016403f806d1a321bd4369845501de26044ce84a907d21f6a05fc66909a5025630f807f00b2025407680df01f603c405f895b148619f44e98e0504922862078c84f173a2242076c09500fe062204ac09501da016430f80ef01e203ec06f86f90e1a03cc3798bdf01fa076450c8db31485076617486f50d0616d40688229142d051e3218b3081fb27e46d989ea81e303ec06f86f90e1a24f44ad82e90b6a03c44a480f3806a175c2c385990ad6180c0ff809e81e31bd43418228812b016403f86f317be187c42780ed01be224407d80ef0e7621d4261888f015e02541248880812b16d422f84a905d212d437b862d0dea1a0c3798bdf0db20bd41508d8501fa054412f85f101e603c404a85c30b92311c0008587039e15bc1d3814681db016403f81e70de62f7c03684b1046238d437c864301da2cc44e840ed86121be432180ed03b108c606f823081db0aec07642318c3e016403f806d12b612a4077824f1279079e03f805901de21d406f86f500da1b4c44884a90efd079615d8720830b03bc31f892680b3037c02c861f030a08c40f281e6846303bc37986ff17be1a9c0f382f11c7606520f3c0ef124e086416941e5896a079434e8bdf1c7635844d741e5896a05cc0edc0ef03b506567578986830b016403f861f108e218425a82f1030a08cc3b7418581de1a4442c405981be016425a818505ce38fc40786a50db21a745ef8e3b05e2054404384d317ae0394351870d0d3e1a0c337814500fe03bc22a806d0986112c1738d6108d228244f08a5118b2124c12d82631451061606f805900fe03bc0ca818909a6225c22584c305e212d40a280fb1ac221ec1558eaf16421a7434f86a3010e2f7c33786830e1a228462e833310da124c0c282630d71062612684d280b303bc30f807f03ca06240f3806d0462037c4b58167126a130c07d805905560ccc75483170926125422584690d3a1a7c35189610cde1a0c3868631010e096c4a782638bae197c2518df507fd096e1768184846325044a1816700b202920f3c2770c3e03bc06f8942831303bc30f807f03ca12a40c480fb07ee187c07789410666059c15280a5049224ea0c4c4a901de187c03f81e505ce06240f384d118b2250437c82eb05de0bb41998643014a24ec14d80ec844f0dfc0bc40ed843606341ff80b5020613ec04380ed0702089a0f3c4a905ce062403684d118b21bd437f82d10cde1a9c18b84f90b5e096c0f3860283cb212c42882ab066612a406f885283c727f406289ea83b735844c44165896a059202ec05d04620cd40c682bb1b56076c2e881a083930b941788c5682d3) (q (ReplayFast.packedGroup 6 0xab4090400f80e60034156846d009a01ec007884f1d8210646c786f7008a0124043864f12aa04b4072802701863acc136818f003a1adc029c23500d9009e0398123055a11b4026884f1d821bdc327812d01ca18b437a8683010624a46c7825501c6256c06680bd0b6a0bf403685f1129209b42e18305015d003e039800d009a01ec156800f01863acc013806d09860fc475283a90e520cdc301841509e1009e203864f0dee3462007c073001a048c25a846d1d92013404182ad04aa038c5cd80cd001e01b42618df507520ef40138053017e034444040bf8612175c057c14b0069014e11e85cd16260c14162402780e6223c06383050bae00d40a58058801f02f40758891001e290a00ec17903320072006c0750019007638781f104ad003600682ab003a020c002802704ee18ec0298ea90c621b847408e311d6610d40ba405389860aac17284b502e6036c26a86a50122039436c8d6112363acc1f88c3b09a60ea42258442804f007400682ab0106001403d82e5106212d40b984d50d4a039436c8d611082030c68c84d30c76112c41d84c304f10076039804100da1154169800d80e60614020806d08aa02bc01383fb001a0014464801d120500360138185015e01cc12a800d01be22d2006c073008201b468c86f318321bd402989030956058c006405380e601040368d190dea1bcc60c80c517be054471a8053022a115408180bf142a12ac0b14103832e074c18480d5188219ac0d8819905ba021c6c7405380e6273c255816313a1009e0c28255004e00141f980e2804f01cc0c2804104aa009c0298956804f0614057807304aa01040368ea11b9e1bcc5ef81030326038c1048026832701cc020806d018a09540fb8ea11b9e1bcc60c86f503360a6c0d181630326285402581a6834702fc04cc04b0131066e0398ea11b9e1bcc60c86f5033616d451e81631485066e0e98309018a373c37b862d0de6306437a845504aa01cc2f885c3032602fc620804b032b06c46094193801e058c07281ff1429040e0398ea108aa3a3c4e985b509f103e615d80f90cd6040c38a40af80e601040368151111a12ac6e786f318322f7c0398839000a213c0628881015e1044447418580e605ec0c4808300e605ec00288b51b1a06120c4c0831d6601cc00288b5179223640c4863b098630ec21487290b6e180a0c4c07308aa06161948d8e82f720e40b5c0830009057660c8410808301040ae800482cb02bc4274163828a12c4048816b001e0e8c1e682d5083e189a068c0d11d8101ce30d8d3500e50266609818d01310556077800511622f2441a4073879e356c0aa807304f602b430d86010ad6130c0918d6d1aea08845658307035a0d9c1a083fb15fe0adc0db81a3036a2d1c19f811b16ea2c4454c86ab15ce199c093838d035505566ad861b05fe0554648800482af13946eb415582ea0cba0a6c4ab0952280a08cca6f0d2903f61f083a081db024405a8833029902fe05f8958818f241450b8461148502fe50b8c7313f10036482800d147502f62588b97095216d46658d8880eb01fc01bcd5b01ae013401b890301fa12d40a480bf1b8a1bcc5ef8027017a236403a85da817b035c0268037120603f40aa8904806f02f407e82f101ae00dc25a8041009a031c47588f10956371410182530de623140438bdf043a05fc47340c781ae010402680c704ee245a063c4ab018e03f205ec0d701fa010402680ed11c602f40aa891c81db03f406b8037009a03b405288eb02aa23b2076c0fd009a035c07688dd02c2244a076c2e501fa0bc425580ec81fb356c06b80370082013430f88bf116a09dc45840f38026187c45840db896a0bc41558e1081af01f400240bf8082075205ec041048d02ee2258118812b0b9428c407788ca248a039c12303d901c605289c480cb048c03b401384aa004a00cc255003100361d8800c809b048c026405d864e180202cc0b30ad9010e2a186ae8043055c307400f896213ba002cd5701be01c40778005130226742da80d70c3e24a425a8059133212ac2648d610dea1b4c00780211a7e0ce44cb847b1cce2174494899b07c22e2c5694021800a01c44ce80ef130216d427c899e801f01c402c8005133212ac07789810efe003c4cf80bd132d007626986f90e1a1bd4360866f0aee0ed46c7841902e238e400e400581be008403880590c3e048c0778ea1000a382c3348367096a036c22f889113f6134437a86f90cde190c2bb80fd017202d40b8801d803a10f2002c0ef00e6010c03880591d42008430f8123012a12d426786f50df219bc360864300ba0d9c05f8065000a15dc07e80b9016a05c405d400581de01c425a84cf0dea1b0403282e90da6048c2da8d3f067600142da83ed19c101962bb8064817f3a8425a84cf0dea1b042bb8d4f111d0176750805c812b24f44ad82e9017e15dc37a81ab0d06161c01a822b129101ce07781230c3e01640388021008601cc1b38ea102a2133c37c870d0c861bd43608053012a22442bb83b50a9e02e405a80bb811610f204ac0ef0c3e01c401080591d42010c0c1805302a2133c37a86d30d8201b404a877f0175001626786f90c861bd43378577059e02e405a81cd02c6022c00240bb8c66133c37c864303c602942bb80b903ba011407940958aee077a039c15100da132424185231d42133c37c870d0992) (ReplayFast.packedGroup 6 0x311c0d883f500f214da00dc1970b4a037c0134017800a00a400b800d0c76040470e801b160624e200dc005002e00a4006863b020200cc213831700361a8c57b896e8067003431d85d7060a03e2014c005002e037c0fb8083001a18ec4eb89ff149616d4523809302020f840568c9708a62b5a00bc00501a619ac06f81f7010621fc44a88a90b6a00144528871001a18ec080801710ae02b41f0835d0b2600a200bc00505560b94006863b0a1a025407886a1111218b42eb8017088900b617280f0803b0014141401b811e18c200bc005089611ec2fa85511131003606e8013001a302c002801710fe00344ff861f0612251c25c801d131a074c171801b047e27cc2138032803b00141738e2517c5006e00289ff10fe28342ba829b0131005e0068c0b001a03dc00b80410036001400e8071125e00144a98dfb006e339200ec005084e2874120804a803700140c18073003600b4002892f001a001403a86710aee25a200dc00d000a0bc425c82e502462f8c18a80870116024434e869f0d461a844d98bdf0cde1b04321870d0c5a053c072808114ce035400d801d14b9020655d85c303fd01ce002895f148e01cc06f8a4a80e700144d082e9001a0fa40398a4100eb0aec10d807b07fe0cb427d82270e4101ce2bb84ad1a9e2ca436482d90cee0b3a020c017008200140068197084e08fc025807112a609cc01bc6a10c5a00da038c00505ca12e40b48bef1459012e0028a1d12be34dc5234041801a020c02080df000a065c11f804b12e625a415585b5095a1dfc3448e7a809712e417282ab1b5e1a745ef84e71ba90106002895f0972037c0028a471482292c256877f02ba1b4200bc00510ae225400b81830096001443282ab05e2003467286a10c5a01c4020401d87fe3acc00e4071800a16d422885f50a96154415d872100c2226200bc00510ae005c025c889013a010200bc00d01be065c12881f70322012c00b400d801a019606e8012801b0014006806500e2009443840658c3e0192012c00500490196006800501ba21fc4a3808f107e375a006c61f001901360028091011e2792020c0df1151006625c8e3e801b003412a801900260014172893910e212e45f1809113c9006e0b885771c720ed421e80b88033006412a80138c32004a00cc005001a006404a86a10c5a006c4a9803783ea00b606f897280370014006801910ae0254351870d0d3a306433c82ef04e225bc25b858d0126099c3178599040a166c0e883d30b16141c2bc802d0cda062a00cc00505ca12e471f8019038a222200cc2e5097238fc00280df11520c1415580950b6a114434f86a10d0618b473d8d21047e170c17180f919b62f64656400d9aae0034002825501be020c2d38a4b030608f44af807b01a6005404e82251439004e06f85ff0c02147425f8d7d1b2a13ac2e081a50b461e3c015400d801a004c69580188027037c0098d3b0c2235f2009c005015a12dc4af8a41112a275c52583e1028a02441d183e9095a0464317400d801a004c00cc61b0999004e006800f0c321332007c005148d00360068d2b01be290a006c00d015a34ac0028a4704da18646948ace801b34ac0028895109e030404e8880800b03bc00280d70032003430f836d000a004c01b808101ae00640068285118a0b9c4078ecf0d3a1a942548bdf0db223bc5eb84d31a323acc072844b11e20e1426183811951001603980130036020c0c1800500320034020806506da013403a806d033e12cc002800d00e6132414288ef0952358419986f30df2128460c8643001d01d600280731a323ad437c84a10c8602d2032c083000a00341788e45009b0a144764041800a006400682851069006e00c800d0036013400288c5021e23aa00dc01300e60104036801900363ad414d80990941006e0098073008201b400c800d0c3e019408a801b1096115475a8103054a24ea00dc065022a004c039804100da006417880751c8a01cc020806d0962003443b84ab1b8a11543798bdf1832006a03ac00d10f2031422a810313e1019630f801300e6010403684b1003200340a684551b9e1bcc5ef8c19003624fc7548941054a104449d401b80e6010403684b1001a362c0bf808700363b3443b841110e5006e00d89f0801f0c0c089800f010e122c05b8045015d006600680730032187c49e401980ea003403988750032019476086f90c862cc44fc4065801a01cc0b588e8803301cc0068875096a01044fb89fd0956371437986f51832058c4fc4013801a006403280d700260a14079401380320a1403280d700260034052801902c223b2032c019050a019205ec2af1641019605e800d00ca037407940bd801a019405280190c3e212c0b3894080cb0034052801900ca12d40778005118a1d0c41a40658032003405280ef02c2145c0ab887880330034052861f00e6006406b8013127a23a423681af13f1006600680a50c3e01cc00c8065127a103443a4019817a003403980190a2e001447440bd817a031c03980c302f5031e006816b01e5030e00680a50c3e01cc59a8bdf0de61134077818913f502f6006861f014a0554039804102a2145c68c86f317be30640b28dd704da25643178956816b01ec08480b4815f175c01a818d017e085c2c781c104a20682013c04b0b81003e0898303010e0e6a006c61f001a013403f800d001e)))) (q (q (ReplayFast.packedGroup 6 0x17c0168b9b047e02fc07d4039811e03e401c80748087003407982ef014a004c03982a905ca36ec05c4039801a03cc052801300e60aa436e869d0cf200e401ec61f0171003601e800d063618ea006c0d30c3e02e420d800d08a2121403980eb0c362e6c579403d80ea00f407780df00e6046430f80b90c363ab419580eb1a0a04cc190403d80ea029406f8073055a187c05c8119007a0cac075845b008601cc30f80b90266344c0fe403d80ea029406f8073055a046430f80b9009e04cc0fd8097015a00f418e8e6c807b2b44025803c809f0464021c2b70085012e03d810c80870be408c403d8bae00d426183f10d7607e4211402188de002e00580510085002e005807f0041002e005803d016100860108043801602c430d81448043186401084bf07be138201ec00b0c82045a010c07d004235ba005c00b007a010625f861900fa0f64132403d80161864732800b0c3200f41868de6804318643008d3d0a3a045c18284bf0b0a32f434680210c1e10ac279403d8612045c005c0110096043c01e806f04820bb4186804f004a004c09f809505ca394c34e869f0d161a0c2b3857301a203542618077001600a402085c31bbe18942c783e3014e2ea2020c28101ca028c38e400b8022043c01e806f04820bb4186804f004a004c04a82e51ca61a74345856701a2012c03b805506161a7c341857301aa130c1f884a70d4218b433c813f00861bac00580930082170c2e785d30502039438e8ec706fa112c2f98b7b0a9616bc0e18699030501066ef80ff0b0e327c088804080ef2f7c008804f029e031a01ec011009e012c1868025002604fc18b86a10c9e025401e801f0bae12246e1812d025e01141f18206807b0044027804b061a0094009813f062e1a8432786a30e1a1a7c3418077012a043c2e1803d047e0b2c73d403d860a0a4414980e5007a04b42258dc309861b6c01a4077860a0c34008804f004a004c09f8095021e035418b869f0d421a0c327862d00ee012c2b985b5025a17c411f8a9a8097052c027829b0c3e031c02582e51b5e1a745ef814f9c7601520a6c42b090d036622d812e80df036430c814d00de252c06c8a21097e0f6450f83fd078a27220a6c14d1426014406c414d81b218640a68e65132105360a6861901b105360f0830d006623dc44180d9029a252c2978de6829b0c5c34e8bdf1c7628820a5c025009d051600e8011009d0326073824307de032207bc4bb00e9013602680f70126018a061c0bb005a030a0a1c10d19cd036e15182a901b504fe04a804b055202c209eceb30b6e096209dc1a7052104ae0958ae081370fc40ac406f8022026c30c8d0b18120c2c26089070c2a378c26f806f0abe102a04dc13b013634ec6be83db090d04ee1858d0b0982365c30c83c11a7504ce028823b045e03e4090c61b0039046608c8df301f10466695808f0c3e02e407d82f5063601d40a9863a82130044003c119000e048405b40078212001c296800d00d904260848133004a03ca099c109054a009407d412180e60aac012809e82330abc156809d004a004415780f282270e441a64005800a05b2087c0050861042600284268207001446040fd800a234a07dc005111103e6002887081ef001449c40f3800a2252078c00514b903be002889e81b700144f940d9800a288a06bc005143903560028a5481a7001445440d1800a295a063c00512c503160028968818700144a940c1800a251a05dc00512bd02e60028856816f001448540b5800a2902058c005147102be002898c814b001443f409f800a23ca04ec00513fd026600288fe812b0014488408f800a2192045c005125d021e00289b2810300144d04079800a28b203ac005114901ce002884480e3001448f4063800a25ba02bc005141901560028a52809f001444c404b800a2802021c00513b1010600289a48067037400940298ba6392a013c477097a30a200bc4670e1100561848cfc8023001400840138026001e0038015001a18ec09e813106fe01840204015802a034c003837f0006003431d8c6d002e180c3128c110202130c29c853b197a311c07d8c7907fd005e003801501be3654312401581a6037c001800d0c76012c006863b08f6034c06f800706fe000c2618015002e04cc0318033036e006c0138b230c120f845ca85dd003d006e30183bf02f9005e006863b08f6034c06f814306ae03ec0358ea507c210e41a74015898613ac2e083370b46197c03583ff075d001e0028015027604fc06f8043000e000c00b8a391402295400d85b501e234ba00bc3e3006d00560028017026204f40698003001a18ec02a801500d601a4752804f0b1200a4213404f861209242d540178086034c001800d0c76060c26181c3002e08f41058211031a08541d2404b8bfe3654275804f0cbe0ffc2664043801a18ec23d80d301be130c021813b00960d6c1ff852301f9012e1cf80d90739010e006863b08f6034c06f835700d601ec253852300c2050c21c839c80831894608846a806f067405d8ea3046d00ce08380350492329c04f86028053175c124823d1711009e1f9808500d21aa200dc0051cf1005e0de83c9038d000e60e800d0c76005c058808301be137425e84790a4607dc001800d0c760f7c1d7865f06b6015c021839d06fe084a00bc0170106003431d84c30036180c2c0857d066e) (q (ReplayFast.packedGroup 6 0x1c5c03a85ea811b020c32d843b1805021e02d80d900c2021c3ee808e810f021c04683f107be0eec05f40d981b2018406e8d0300d2037c030836301b609741608d9481bf018403480830262194206ec0d900c201a404c40d980c20dfc2ab8539010201a40dd81b91722007c2f28b2a81af14e431240d38106189404086bc81a3020c74b40cd8c4a0204235400181a60002065ced1000103262d68000804f009c00040c5822e0002061c5150001030668f8000802b005400040bf89b2000205dc623000100ae0158000817313fc00040b7878a000205ac5a7000102ce61480008047008c00040af8f160002054cd3d0001027e6b78000813b1cc4000409b89c6000204ac35f0001023e26e8000811b341c000408b9a760002044cc9d0001021e66a8000810b323c0004083897a000203ec4d7000101ee238800080ef11fc000407188fa0002034c4790001013623b8000808f120400040458c320002012c61d000100761ea80008037137c000401789b60002009c4bf000100366be8000800f0e7400d4003808a020a000c0ed0242000c0038255000201dc05b400780060074012861b0139000e30f8017000202cc001807d0205000e178800305ca0c5434e8bdf1bca000403880b3002e01f2001c0b3002e000403e809e800302cc09080070166048430f8069009a177c000864b0c9e2f7c3508317001a02ea000c0b300d201342ef80d9016601a402685df008e01ec09680eb01ce048430f80bb062e1a84316869f004a030417280b3024601a402685df0026034404580010ad6000c30181fb188608f458d40018cde07ac6a581e9039a073c2d9800080f702cc034807b009b03bc091861f002e02cc04d8ea50e52000c0fd804c81072a0409480cc80f7116c2ef4045808a0334092812a8027020c1f08c1f00990046042847900220d9403d4011856a0ae4008801280f7004403d408589fa041c61785d7039502061bf8c1080f7001c079407986fe17a2037c30b00dd01ce01e8bc280c714d4312405f97022e0c04a8b8680af25740748a1a80ab013c5ab40418b7e01ca01fce4d10d100e60208010806f335c68b8616806b013c5588bd301462f1a016c04f16e9003e54980b9152100366ae800e800703dc00187ab0072042400b86030c02003403b802d031a0c0401b80bb013a02041748035007e1c8c64d8b9b0b76021201fc017013a16bc01f4035802e027405d800d00ee16bc01a803f847e09843438147001d00de00b86030c02060c0068077005a16bc18b869f0d06017c01a823f1cf6015a01ac1b7036a063418080170e460b8c106820f00fe00d4621803f0e021ab43038037027a0ef466480e2807f032c5cd8289007e015202fc00d062e1a7c341802d031a0c042d780a900ae03cc73d823f0e460b8c64d81a100fe032c70983fe805b00342d7802c80731eac006801700ee180c02f873d162600e406e80b6805b015c061802d01ae3814007402d85e200b4722807880bf1eac006801700ee000c58f80f70306180c2d7805700c601b404d805f011615dc58c807b0189017e02f80810aee02d458c807b877a3a9202fc2f11c8a021c038857700be03c411f807b021a02fa02bc0c1013a02bc257805680c7018c04480fd01be02da044c35501d6023c007406384e22bd40af810300c602ec04582a9062e05bc0c686310d3e2c04044808d019214cc0c340f78c02186c0264003802e000c30187ab009a074c18481970cca169467b80e3022a0652079c3e31659025e5a48b3f012e2d5a028c05101df004419840ed80220032072c3bb081d037e257807081bb00e406b829f013902e605c8a8c81b7007c55185e50bc62d8a06ac3e90ab9034e30c80148157013c01e8b4c80cf019c5c5810b015503462a685c70be503365458b2f024e2b72032c00d00ca142c08b83c509fe0c2c4358881109e17e40f94065801a1864630888100ca2cec08b8839109e0c24074886b019a2234682888e819b169c006409981322d345b1809516850266066809901722cf2066cb4b012e2d02005c3770015031e1bc800a81730dd400540b188b2002a053c44f001502961b9800a81470dc4005409986de002a04bc36b001502561b4800a81270dec005408f897603b2035c47500d50216182813a80ff074c16d407d861a004a019c0b3006501de059801280eb146c08940739a7a005a014c4c3005101be08b801680bf0b9402f400182be0002026c00d015a013455c823d0106391a01cc0db007101ae1f884f102ed01a600e800c8093012400540558a92029a027c551001500de01b83a10015005e00880168097002c19e8b468087147c1c7403d86a6002a01cc099053a027a00dc21f0015005e012800d801a0374006801b0566005a00dc61f001a005c1828c5300e6006c00380f301720bc413e863b00d2175c0a1401b802e0ac4006401781f6003400b861f1db20c6c05c80d30ec20caa00bc00d002e0374039401781f600f407982ed001a038406980f7002d003630f800d002600e400d80e3019a065c07c804300e900e600d800d01e60294009807305520b9430f80b901060d546d7806d0d3a1a7c350868b0d06193c01c80fb07e23a9467a803480730aa407483d10e061e6a00dc00d01e600e430f80b9014a004c039835500da0b94261802905e2026c752806b010a006c1d485af014e) (ReplayFast.packedGroup 5 0x114630401b80260fc403d804500d601a427a805d1611000601a8000800f0474003400180020014157830d018a02a402283050612002e01c86011cea1cf45c64001811600040054011809a0036009804f00f200f45ba400180260c24000800d003a00b403c811f008d002e01c800b01920c3411e8045164d002e0058025003600dc0098039002220e4010830500f2013c6308b63007b005c5ab4037804e006e00980390656002c012801b060a223c0598013009e01e4058803700e5006e01c832b00160094182888f0036004c038804f00f200dc01e804708122efa012c0251cd9002e028803900820cac30f884f11020bd40058839064a08e432a4041811600e403d801a8017004c01c800b109e0c2c02f810102b60074195836100f202ac447400b8072220403a801d0082002c00dc0651121002e009801d0036005402d80cd01ca002a020c039111e0cac01e80770082224203bc0a701a9010601c804118e621d203ac015011101b618f810480d70114100406980f6131a031c03501c50186022860080bf005404240339aae00ca02bc039015900c601c83f100f6048c0248021009e00c40698aae805b0eec03e801508120534253402b8056152c016402b80562dd2025c013094d011e04c8097002e012a021c23500ad00d60458015808a005200fc0450055005601a8015008e007c023802a806b00d40238a82806b00d402380d7010200e40158017008500d600a804700be005c030808f008e00d2030c05f002e0054023801f803e2a6202fc04700a9005609b801480b7020c035401f96ea02945a94015808e016c0348711002a005c00f80970102010e6ab8069014201b200fc069008e016c00a8017028201dc562804315be1c4403a8d5700da2d6402f801f0c0a18345ad405f884210ba00ac06116c2017c0608063002a027c03b807d01260e3c04684ec81270304040871100950236196821b07f2300a00ac01500bd018e5b0805b07bd017e02d80c1013e01840658d5700da017c030802b00ee02342768062811b01845b0802b00fa01dc09c804b199a0e3a031c38f009500ae0408063005501ae046806a810f00e431d402f805e019a018c07b0061017e00f822d15cd00d603b809509d20d32007c05f010e00d2005c00f0016031c0498b40811f2dd454c80c7168d021e2c38b9f0b2a2e4c0518a9c8017003c5b1800b1685017e5b78b6701262a52018c0830061006e043835100d2020c05d801b0e8a023404e401b8036021c1a88069011e06ec04081b9003e017c2f28b1a811f01a400d808706a2026200dc08706a2020c03480751a82006c0478135036a181472e408f80d2))) (q (ReplayFast.packedGroup 4 0x7dc1d7804a800f007454c40038006021c0288035029202e408d8007008a2b9a003c00701d603d400288f500be03244634003815e00d400180b50009000e02881490056000c011808900a60c240064003800e00dc03580350292015c01e830901c60194017800900760044001800f194a0f0c02c400f801200a4184809f000603442228ca50c0a0164106872d004e0dfc007402b800e00dc25d80bc803b2a3c00b8a908033013c5ba804f16c6005c02a4007803201440038069010e0524091802d055e00fa003c0b70292015c0348007006625f4022805a800f052409180c9008a007400d85230c0215f42c08047064615146678ca7000e0134015406b808a2b2a034c035000a0324466401980a200640348045005500660a480870032048c143802d808a02e40164019806a24141738019016e237a034c04d0115018602280690302018201cc04500b900c6038809a800f001c036400180620002017c039005d019e01c838880cb00e40334013802601e2024c0490001017e257800080bb004c06140198032000202dcabd0001016601c807e80a70164000404780261a5a020c03907e500f601c8c76806f02440004033807208f2016c0390236014c573402580020c3401980a9008a02dc05c82af001500060288039000201940578890803b) (q (ReplayFast.packedGroup 2 0x60018009008a00c400040038012000c1f8804b00360182001c007024600b2000c003000e0024070893d055a013c00081230172007c162804302362bba003c0090072012401082af0032001c0dd81b916250026004804500de02a405c80b7004a000c0918949054e002a004c0b50246018c7388041019e) (ReplayFast.packedGroup 1 0x22c00a80b5000a0144022800900ba00041858123004201240098067009e2abc55680171565))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21541 : (runProg 6 (evenMask 217) (s21541,get4 s21541 0) p21541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h56 h60 h64 h78 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s21541 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4531,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,Z5612,Z1167,Z1167⟩,(R Z2159 u10 10),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u70 Z289 70),Z4838,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1383,(R (R Z6764 u16 16) u80 80),Z1383,Z1383⟩,Z2286,Z3563⟩,⟨⟨Z545,Z5002,Z545,Z545⟩,⟨(R u93 Z1590 93),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2518 113),Z3765⟩,⟨⟨Z927,Z5432,Z927,Z927⟩,⟨Z1846,(R Z7633 u24 24),Z1846,Z1846⟩,(R u126 Z2778 126),Z4194⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4630 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1197,(R Z5664 u103 103),Z1197,Z1197⟩,Z2209,Z3318⟩,⟨⟨Z334,(R Z4876 u103 103),Z334,Z334⟩,⟨(R u60 Z1417 60),(R Z6840 u40 40),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2318 109),Z3616⟩,⟨⟨Z564,Z5036,Z564,Z564⟩,⟨(R Z1654 u94 94),(R (R (R Z7430 u16 16) u24 24) u80 80),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u113 Z2555 113),Z3866⟩,⟨⟨(R u84 Z1016 84),Z5459,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1870,(R Z7669 u24 24),Z1870,Z1870⟩,(R u113 Z2921 113),Z4227⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4744,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),Z5720,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2237,Z3393⟩,⟨⟨Z389,Z4932,Z389,Z389⟩,⟨(R u84 Z1453 84),(R (R Z7075 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2412 109),Z3672⟩,⟨⟨Z611,(R Z5239 u103 103),Z611,Z611⟩,⟨Z1749,(R (R Z7446 u16 16) u80 80),Z1749,Z1749⟩,(R u113 Z2614 113),Z4008⟩,⟨⟨(R u84 Z1038 84),Z5514,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u70 Z1963 70),(R (R Z7775 u40 40) u64 64),(R u70 Z1963 70),(R u70 Z1963 70)⟩,(R Z2996 u124 124),Z4386⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4806,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1330 u10 10),Z5797,(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2255,Z3491⟩,⟨⟨(R u78 (R u74 Z504 74) 78),Z4972,(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,⟨(R u93 Z1493 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2485 u80 80) u110 110),Z3719⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5270,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1813 u103 103),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2713 113),Z4076⟩,⟨⟨Z1095,(R Z5559 u103 103),Z1095,Z1095⟩,(R (R Z2080 u103 103) u120 120),(R u60 Z3060 60),(R Z4482 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1173 u24 24),(R Z5625 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2164,(R u127 Z3244 127)⟩,⟨⟨Z304,Z4844,Z304,Z304⟩,⟨Z1396,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1396,Z1396⟩,(R Z2293 u124 124),Z3570⟩,⟨⟨Z550,Z5006,Z550,Z550⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2525 49),Z3817⟩,⟨⟨(R Z959 u20 20),Z5436,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1854,(R Z7637 u24 24),Z1854,Z1854⟩,(R u56 Z2791 56),Z4204⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4652,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1228 84),(R Z5680 u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2217,Z3327⟩,⟨⟨(R Z348 u103 103),Z4884,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1425,Z6850,Z1425,Z1425⟩,(R u45 Z2330 45),Z3620⟩,⟨⟨Z575,Z5211,Z575,Z575⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7434 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2578 49),Z3974⟩,⟨⟨(R u84 Z1024 84),Z5474,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1905 109),(R Z7706 u40 40),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2934 113),Z4235⟩⟩,⟨⟨⟨Z159,Z4770,Z159,Z159⟩,⟨(R u93 Z1281 93),Z5732,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2241,Z3403⟩,⟨⟨(R Z429 u10 10),Z4955,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u29 Z1470 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2435,Z3679⟩,⟨⟨Z724,Z5247,Z724,Z724⟩,⟨(R Z1760 u66 66),(R (R (R Z7453 u16 16) u40 40) u80 80),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2626,Z4027⟩,⟨⟨Z1042,Z5522,Z1042,Z1042⟩,⟨Z1996,(R Z7786 u64 64),Z1996,Z1996⟩,(R u60 Z3008 60),Z4404⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4814,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u74 Z1343 74),(R Z5823 u103 103),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u60 Z2259 60),Z3500⟩,⟨⟨Z518,Z4980,Z518,Z518⟩,⟨(R u29 Z1505 29),Z7323,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2506 113),Z3737⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5280,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1820,(R (R Z7471 u16 16) u80 80),Z1820,Z1820⟩,(R Z2731 u125 125),Z4083⟩,⟨⟨(R (R Z1118 u6 6) u24 24),Z5572,(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,(R u45 Z2084 45),(R u60 Z3067 60),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4571,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1179,Z5638,Z1179,Z1179⟩,Z2176,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z309,Z4852,Z309,Z309⟩,⟨Z1408,(R (R Z6786 u16 16) u80 80),Z1408,Z1408⟩,(R u45 Z2299 45),Z3579⟩,⟨⟨Z556,Z5016,Z556,Z556⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2530 49),Z3840⟩,⟨⟨(R u84 Z969 84),Z5444,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1860,(R Z7653 u24 24),Z1860,Z1860⟩,(R u127 Z2831 127),Z4209⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4734,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1233 84),Z5708,(R u84 Z1233 84),(R u84 Z1233 84)⟩,Z2223,Z3337⟩,⟨⟨(R Z352 u103 103),Z4924,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1440,Z6869,Z1440,Z1440⟩,(R u45 Z2383 45),Z3641⟩,⟨⟨(R u74 Z593 74),Z5222,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7438 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2589 49),Z3984⟩,⟨⟨(R u84 Z1028 84),(R Z5482 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1924,Z7735,Z1924,Z1924⟩,(R u60 Z2949 60),(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4776 u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1293 93),(R Z5761 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u60 Z2245 60),Z3460⟩,⟨⟨(R u65 Z446 65),Z4960,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),(R Z7127 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3707⟩,⟨⟨(R Z748 u16 16),Z5252,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1765,(R (R Z7459 u16 16) u80 80),Z1765,Z1765⟩,(R u60 (R u56 Z2645 56) 60),Z4032⟩,⟨⟨(R u29 Z1057 29),(R Z5534 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z2001 u40 40),(R (R Z7814 u40 40) u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3038 127),Z4428⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4821,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,(R (R Z6311 u16 16) u80 80),Z1360,Z1360⟩,Z2269,Z3530⟩,⟨⟨Z524,Z4985,Z524,Z524⟩,⟨(R u29 Z1556 29),(R (R Z7376 u40 40) u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2510 113),Z3756⟩,⟨⟨Z901,Z5292,Z901,Z901⟩,⟨Z1827,(R (R Z7476 u16 16) u80 80),Z1827,Z1827⟩,Z2744,(R Z4090 u103 103)⟩,⟨⟨Z1125,(R Z5590 u103 103),Z1125,Z1125⟩,(R u109 Z2110 109),(R (R u60 Z3075 60) u64 64),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4622 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1187,Z5656,Z1187,Z1187⟩,(R Z2183 u110 110),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z323,Z4863,Z323,Z323⟩,⟨Z1412,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1412,Z1412⟩,(R u45 Z2303 45),Z3596⟩,⟨⟨Z560,Z5024,Z560,Z560⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2550 113),Z3856⟩,⟨⟨Z979,Z5455,Z979,Z979⟩,⟨Z1866,(R (R Z7662 u24 24) u40 40),Z1866,Z1866⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),Z4219⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4740,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1241,Z5712,Z1241,Z1241⟩,Z2230,Z3357⟩,⟨⟨(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),Z4928,(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40)⟩,⟨Z1445,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1445,Z1445⟩,(R u45 Z2395 45),Z3649⟩,⟨⟨Z601,Z5230,Z601,Z601⟩,⟨Z1723,(R (R Z7442 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2604 113),Z4002⟩,⟨⟨(R u84 Z1034 84),Z5494,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R (R Z1950 u6 6) u40 40),Z7748,(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,(R u126 Z2979 126),Z4351⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4800,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1318,(R Z5789 u103 103),Z1318,Z1318⟩,(R u60 Z2250 60),Z3465⟩,⟨⟨(R u78 (R u74 Z492 74) 78),Z4968,(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨(R u29 Z1481 29),(R (R Z7151 u40 40) u64 64),(R u29 Z1481 29),(R u29 Z1481 29)⟩,Z2469,Z3713⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5260 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1799,(R (R (R Z7463 u16 16) u40 40) u80 80),Z1799,Z1799⟩,Z2681,Z4066⟩,⟨⟨(R u93 Z1082 93),Z5546,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2071,(R Z3049 u124 124),Z4451⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4830 u103 103),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1370,(R (R Z6343 u16 16) u80 80),Z1370,Z1370⟩,Z2275,Z3536⟩,⟨⟨Z541,Z4993,Z541,Z541⟩,⟨(R u93 Z1580 93),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2514 113),Z3761⟩,⟨⟨(R Z907 u20 20),Z5420,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1834,(R (R Z7484 u16 16) u80 80),Z1834,Z1834⟩,(R Z2759 u62 62),Z4099⟩,⟨⟨(R Z1143 u94 94),(R Z5600 u103 103),(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2133,(R u45 (R u29 Z3125 29) 45),(R Z4524 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4532,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1170 u24 24),Z5618,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z2160 u10 10),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4839,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1390,Z6766,Z1390,Z1390⟩,(R Z2289 u124 124),Z3564⟩,⟨⟨Z546,Z5003,Z546,Z546⟩,⟨(R u93 Z1591 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2519 113),Z3773⟩,⟨⟨(R Z934 u66 66),Z5433,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1849,(R Z7634 u24 24),Z1849,Z1849⟩,(R u126 Z2780 126),Z4198⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4631 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1198,Z5667,Z1198,Z1198⟩,Z2210,Z3319⟩,⟨⟨Z340,(R Z4877 u103 103),Z340,Z340⟩,⟨Z1419,Z6841,Z1419,Z1419⟩,(R u109 Z2319 109),Z3617⟩,⟨⟨Z565,Z5037,Z565,Z565⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z7431 u16 16) u24 24) u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u113 Z2556 113),Z3868⟩,⟨⟨(R u84 Z1020 84),Z5466,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u45 Z1873 45),(R Z7671 u24 24),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2927 113),Z4231⟩⟩,⟨⟨⟨Z139,Z4745,Z139,Z139⟩,⟨(R u29 Z1260 29),(R Z5725 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2238,Z3395⟩,⟨⟨(R u70 Z395 70),Z4952,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u84 Z1456 84),(R (R Z7076 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u127 (R u109 Z2420 109) 127),Z3674⟩,⟨⟨(R Z616 u80 80),Z5240,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1750,(R (R Z7447 u16 16) u80 80),Z1750,Z1750⟩,(R u113 Z2615 113),Z4014⟩,⟨⟨(R u84 Z1039 84),Z5515,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u70 Z1966 70),Z7776,(R u70 Z1966 70),(R u70 Z1966 70)⟩,Z2999,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4807,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1333 u10 10),Z5802,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u60 Z2256 60),Z3495⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4973,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R Z7301 u16 16) u80 80),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R (R Z2487 u80 80) u110 110),Z3724⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5272,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1814 u103 103),(R (R Z7468 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2714 113),Z4078⟩,⟨⟨Z1102,(R Z5560 u103 103),Z1102,Z1102⟩,(R (R Z2081 u103 103) u120 120),(R u60 Z3061 60),Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4556,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1175,(R Z5626 u103 103),Z1175,Z1175⟩,Z2165,(R u127 Z3245 127)⟩,⟨⟨Z305,Z4849,Z305,Z305⟩,⟨Z1400,(R (R Z6782 u16 16) u80 80),Z1400,Z1400⟩,(R Z2294 u124 124),Z3572⟩,⟨⟨Z551,Z5007,Z551,Z551⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7416 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2526 49),Z3826⟩,⟨⟨(R Z960 u20 20),Z5437,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1855,(R Z7641 u24 24),Z1855,Z1855⟩,(R u56 Z2794 56),Z4206⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4655,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1229,(R Z5681 u103 103),Z1229,Z1229⟩,Z2218,Z3328⟩,⟨⟨(R Z349 u103 103),Z4889,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u60 Z1426 60),(R Z6856 u40 40),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2331 45),Z3632⟩,⟨⟨Z585,Z5213,Z585,Z585⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7435 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2579 49),Z3976⟩,⟨⟨(R u84 Z1025 84),Z5475,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1906 109),(R Z7709 u40 40),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2939 113),Z4236⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4771,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1286 93),Z5733,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2242,Z3432⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4957,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u29 Z1471 29),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R Z2456 u40 40) u64 64),Z3680⟩,⟨⟨(R Z745 u16 16),Z5248,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1761 u66 66),(R (R Z7454 u16 16) u80 80),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2628,Z4028⟩,⟨⟨(R u29 Z1044 29),Z5527,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1998 u40 40),(R Z7796 u64 64),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u60 Z3009 60),Z4423⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4815,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u74 Z1349 74),Z5838,(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2260,Z3505⟩,⟨⟨Z519,Z4982,Z519,Z519⟩,⟨Z1553,(R (R Z7342 u24 24) u64 64),Z1553,Z1553⟩,(R u113 Z2507 113),Z3738⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5285 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1821,(R (R Z7472 u16 16) u80 80),Z1821,Z1821⟩,Z2734,Z4084⟩,⟨⟨(R (R Z1119 u6 6) u24 24),Z5587,(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,(R u45 Z2089 45),(R u60 Z3068 60),Z4495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,Z5653,Z1180,Z1180⟩,(R u74 Z2177 74),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z310,Z4853,Z310,Z310⟩,⟨Z1409,(R (R Z6787 u16 16) u80 80),Z1409,Z1409⟩,(R u45 Z2300 45),Z3589⟩,⟨⟨Z557,(R Z5021 u103 103),Z557,Z557⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z7423 u16 16) u24 24) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2531 49),Z3841⟩,⟨⟨(R u84 Z970 84),Z5445,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1861,(R Z7654 u24 24),Z1861,Z1861⟩,(R (R Z2836 u103 103) u120 120),Z4210⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4737,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,(R Z5709 u103 103),Z1235,Z1235⟩,Z2224,Z3339⟩,⟨⟨Z353,Z4925,Z353,Z353⟩,⟨(R u84 Z1441 84),(R Z6873 u64 64),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2384 45),Z3642⟩,⟨⟨(R u74 Z594 74),Z5224,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7439 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2591 49),Z3992⟩,⟨⟨(R u84 Z1030 84),(R Z5483 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1946 u6 6) u40 40),(R Z7740 u64 64),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,(R u60 Z2950 60),(R Z4340 u103 103)⟩⟩,⟨⟨⟨Z172,Z4777,Z172,Z172⟩,⟨Z1304,(R Z5763 u103 103),Z1304,Z1304⟩,Z2246,Z3462⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z4961,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R u29 Z1475 29),(R Z7145 u40 40),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3708⟩,⟨⟨Z750,Z5253,Z750,Z750⟩,⟨Z1770,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1770,Z1770⟩,(R u84 Z2664 84),Z4054⟩,⟨⟨(R u93 Z1070 93),Z5535,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2002 u40 40),Z7818,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3042 127),Z4443⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z4826,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1365,(R (R Z6315 u16 16) u80 80),Z1365,Z1365⟩,Z2270,Z3531⟩,⟨⟨Z529,Z4986,Z529,Z529⟩,⟨(R u29 Z1564 29),(R Z7382 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2511 113),Z3758⟩,⟨⟨(R Z904 u20 20),Z5293,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1828,(R (R Z7477 u16 16) u80 80),Z1828,Z1828⟩,(R u56 Z2746 56),(R Z4091 u103 103)⟩,⟨⟨(R u70 Z1131 70),Z5593,(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u109 Z2115 109),(R (R u60 Z3077 60) u64 64),Z4519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4623 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1190,Z5657,Z1190,Z1190⟩,Z2189,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z328,Z4869,Z328,Z328⟩,⟨Z1413,Z6809,Z1413,Z1413⟩,(R u45 Z2304 45),Z3613⟩,⟨⟨Z561,(R Z5029 u103 103),Z561,Z561⟩,⟨Z1641,(R (R (R Z7427 u16 16) u24 24) u80 80),Z1641,Z1641⟩,(R u113 Z2551 113),Z3860⟩,⟨⟨Z980,(R Z5456 u103 103),Z980,Z980⟩,⟨Z1867,(R (R Z7663 u24 24) u40 40),Z1867,Z1867⟩,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z4222 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1244 84),(R Z5717 u103 103),(R u84 Z1244 84),(R u84 Z1244 84)⟩,Z2231,Z3359⟩,⟨⟨(R u70 Z382 70),(R Z4929 u103 103),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u84 Z1447 84),(R (R Z7071 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2397 45),Z3651⟩,⟨⟨(R u74 Z605 74),Z5235,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1730,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1730,Z1730⟩,(R u113 Z2605 113),Z4005⟩,⟨⟨(R u84 Z1035 84),Z5509,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1951,(R Z7753 u64 64),Z1951,Z1951⟩,(R u126 Z2989 126),Z4352⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4801,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1322,(R Z5790 u103 103),Z1322,Z1322⟩,(R u60 Z2252 60),Z3467⟩,⟨⟨(R u74 Z495 74),Z4969,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u29 Z1483 29),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2478,Z3715⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5261,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1800,(R (R (R Z7464 u16 16) u40 40) u80 80),Z1800,Z1800⟩,(R u49 Z2682 49),Z4071⟩,⟨⟨(R u93 Z1083 93),Z5552,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2074,(R u60 Z3054 60),Z4452⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z4831,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1380,(R Z6449 u24 24),Z1380,Z1380⟩,Z2277,Z3540⟩,⟨⟨Z542,(R Z4994 u103 103),Z542,Z542⟩,⟨(R u93 Z1581 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2515 113),Z3762⟩,⟨⟨(R u84 Z920 84),Z5422,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1838,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1838,Z1838⟩,(R u126 Z2768 126),Z4100⟩,⟨⟨Z1148,Z5601,Z1148,Z1148⟩,Z2136,(R u126 Z3195 126),Z4527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4534,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1171 u24 24),Z5619,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z2161 u10 10),(R u127 Z3242 127)⟩,⟨⟨(R u70 (R Z296 u66 66) 70),Z4842,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1392,Z6770,Z1392,Z1392⟩,(R Z2291 u124 124),Z3566⟩,⟨⟨Z547,(R Z5004 u103 103),Z547,Z547⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7413 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2521 113),Z3803⟩,⟨⟨Z936,Z5434,Z936,Z936⟩,⟨Z1850,(R (R Z7635 u24 24) u40 40),Z1850,Z1850⟩,(R Z2783 u120 120),Z4199⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4632 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1199,Z5674,Z1199,Z1199⟩,Z2211,Z3320⟩,⟨⟨Z343,(R Z4878 u103 103),Z343,Z343⟩,⟨(R u60 Z1420 60),Z6842,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2322 109),Z3618⟩,⟨⟨Z573,Z5042,Z573,Z573⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u113 Z2557 113),Z3875⟩,⟨⟨(R u84 Z1021 84),Z5468,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u45 Z1880 45),(R Z7676 u24 24),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u113 Z2928 113),Z4232⟩⟩,⟨⟨⟨Z141,Z4746,Z141,Z141⟩,⟨(R u29 Z1261 29),(R Z5726 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2239,Z3397⟩,⟨⟨Z398,Z4953,Z398,Z398⟩,⟨(R Z1462 u124 124),(R (R Z7078 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2421 109),Z3675⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5241,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1752,(R (R Z7451 u16 16) u80 80),Z1752,Z1752⟩,(R u113 Z2616 113),(R Z4020 u103 103)⟩,⟨⟨(R u84 Z1040 84),Z5516,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u70 Z1969 70),(R Z7781 u64 64),(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R u60 Z3003 60),Z4399⟩⟩,⟨⟨⟨Z194,Z4808,Z194,Z194⟩,⟨(R u74 Z1336 74),(R Z5817 u103 103),(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2257,Z3496⟩,⟨⟨Z512,Z4974,Z512,Z512⟩,⟨(R u29 Z1501 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2492 49),Z3733⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5278,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,(R (R Z7469 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2719 113),Z4079⟩,⟨⟨(R (R Z1116 u6 6) u24 24),(R Z5561 u103 103),(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,(R Z2082 u120 120),(R u60 Z3062 60),Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4563,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1177,(R Z5627 u103 103),Z1177,Z1177⟩,(R u74 Z2166 74),(R u127 Z3246 127)⟩,⟨⟨Z307,Z4850,Z307,Z307⟩,⟨Z1402,(R (R Z6783 u16 16) u80 80),Z1402,Z1402⟩,(R u45 Z2297 45),Z3575⟩,⟨⟨Z554,Z5014,Z554,Z554⟩,⟨Z1606,(R (R Z7419 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2528 49),Z3829⟩,⟨⟨(R u84 Z967 84),Z5438,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1856,(R (R Z7642 u24 24) u64 64),Z1856,Z1856⟩,(R u56 Z2797 56),Z4207⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4675,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1230,(R Z5682 u103 103),Z1230,Z1230⟩,Z2219,Z3333⟩,⟨⟨(R Z350 u103 103),Z4922,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u60 Z1429 60),(R Z6857 u40 40),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2334 45),Z3633⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z5215,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2587 49),Z3982⟩,⟨⟨(R u84 Z1026 84),Z5476,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u109 Z1917 109),(R Z7733 u40 40),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2942 u125 125),Z4322⟩⟩,⟨⟨⟨Z163,Z4772,Z163,Z163⟩,⟨(R u93 Z1287 93),Z5738,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2243,Z3433⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4958 u103 103),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u29 Z1472 29),(R Z7111 u24 24),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R (R Z2457 u16 16) u40 40),Z3684⟩,⟨⟨(R Z746 u16 16),Z5249,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1762 u66 66),(R (R Z7455 u16 16) u80 80),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u60 (R u56 Z2633 56) 60),Z4030⟩,⟨⟨(R u29 Z1050 29),Z5532,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1999 u40 40),(R Z7797 u40 40),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R Z3025 u63 63),Z4426⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4819,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u74 Z1353 74),(R (R Z6111 u16 16) u80 80),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u60 Z2261 60),Z3506⟩,⟨⟨Z521,(R Z4983 u103 103),Z521,Z521⟩,⟨(R u29 Z1554 29),Z7343,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2508 113),Z3739⟩,⟨⟨Z883,(R Z5286 u103 103),Z883,Z883⟩,⟨Z1822,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1822,Z1822⟩,(R u56 Z2737 56),Z4087⟩,⟨⟨(R (R Z1121 u6 6) u24 24),Z5588,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,(R u45 Z2090 45),(R u60 Z3072 60),Z4496⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4599,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1181,Z5654,Z1181,Z1181⟩,(R u74 Z2178 74),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z315,Z4854,Z315,Z315⟩,⟨Z1410,(R (R Z6789 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2301 45),Z3591⟩,⟨⟨Z558,Z5022,Z558,Z558⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2532 49),Z3850⟩,⟨⟨(R u84 Z971 84),Z5449,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1862,(R (R Z7660 u24 24) u40 40),Z1862,Z1862⟩,(R u56 Z2841 56),Z4211⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4738,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1238 84),Z5710,(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2225,Z3351⟩,⟨⟨(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),Z4926,(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40)⟩,⟨Z1442,(R (R Z7053 u16 16) u80 80),Z1442,Z1442⟩,(R u45 Z2386 45),Z3644⟩,⟨⟨Z599,Z5228,Z599,Z599⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7440 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2602 113),Z3994⟩,⟨⟨(R u84 Z1032 84),Z5488,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1947 u6 6) u40 40),(R Z7741 u40 40),(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,(R u60 Z2962 60),Z4347⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4778,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1307,Z5769,Z1307,Z1307⟩,(R u60 Z2248 60),Z3463⟩,⟨⟨(R u74 Z489 74),Z4966,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u29 Z1476 29),(R Z7148 u40 40),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3710⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5258,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1788,(R (R (R Z7461 u16 16) u40 40) u80 80),Z1788,Z1788⟩,(R u84 Z2670 84),Z4055⟩,⟨⟨(R u93 Z1076 93),Z5536,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2067,(R u127 Z3043 127),Z4447⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4827,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1368,(R (R Z6323 u16 16) u80 80),Z1368,Z1368⟩,Z2272,Z3533⟩,⟨⟨Z531,Z4991,Z531,Z531⟩,⟨(R u29 Z1565 29),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2512 113),Z3759⟩,⟨⟨(R Z905 u20 20),Z5298,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1832,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1832,Z1832⟩,(R u56 Z2747 56),(R Z4092 u103 103)⟩,⟨⟨(R u70 Z1133 70),Z5598,(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u109 Z2121 109),(R (R u60 Z3078 60) u64 64),(R Z4522 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4627 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1195,Z5658,Z1195,Z1195⟩,Z2197,(R u127 Z3300 127)⟩,⟨⟨Z329,Z4870,Z329,Z329⟩,⟨Z1414,(R Z6823 u24 24),Z1414,Z1414⟩,(R u45 Z2306 45),Z3614⟩,⟨⟨Z562,(R Z5030 u103 103),Z562,Z562⟩,⟨Z1650,(R (R (R Z7428 u16 16) u24 24) u80 80),Z1650,Z1650⟩,(R u113 Z2553 113),Z3861⟩,⟨⟨Z982,Z5457,Z982,Z982⟩,⟨Z1868,(R Z7667 u24 24),Z1868,Z1868⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4742,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1251 u120 120),Z5718,(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2232,Z3385⟩,⟨⟨(R u70 Z383 70),Z4930,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u84 Z1450 84),(R (R Z7073 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2409 109),Z3656⟩,⟨⟨(R u74 Z606 74),Z5236,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1735,(R (R Z7444 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2612 113),Z4006⟩,⟨⟨(R u84 Z1036 84),Z5510,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u70 Z1954 70),(R Z7758 u64 64),(R u70 Z1954 70),(R u70 Z1954 70)⟩,(R u126 Z2990 126),Z4374⟩⟩,⟨⟨⟨Z185,Z4802,Z185,Z185⟩,⟨(R Z1328 u10 10),(R Z5791 u103 103),(R Z1328 u10 10),(R Z1328 u10 10)⟩,Z2253,Z3488⟩,⟨⟨(R u78 (R u74 Z497 74) 78),Z4970,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨(R u93 Z1489 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2483 u80 80) u110 110),Z3716⟩,⟨⟨(R Z776 u77 77),Z5262,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1811,(R (R (R Z7465 u16 16) u40 40) u80 80),Z1811,Z1811⟩,Z2705,Z4072⟩,⟨⟨(R u93 Z1088 93),Z5553,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R (R Z2077 u103 103) u120 120),(R u60 Z3055 60),Z4470⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),Z4832,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1381,(R Z6451 u24 24),Z1381,Z1381⟩,Z2279,Z3542⟩,⟨⟨Z543,Z4996,Z543,Z543⟩,⟨(R u93 Z1582 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2516 113),Z3763⟩,⟨⟨(R u84 Z922 84),(R Z5423 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1839 u40 40),(R (R Z7486 u16 16) u80 80),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u126 Z2769 126),Z4103⟩,⟨⟨Z1160,Z5602,Z1160,Z1160⟩,Z2157,(R u126 (R (R Z3205 u110 110) u125 125) 126),Z4528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4535,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1172 u24 24),Z5620,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z2162 u10 10),(R u127 Z3243 127)⟩,⟨⟨Z300,Z4843,Z300,Z300⟩,⟨Z1393,(R (R Z6780 u16 16) u80 80),Z1393,Z1393⟩,(R Z2292 u124 124),Z3568⟩,⟨⟨Z548,Z5005,Z548,Z548⟩,⟨(R u93 Z1593 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2523 49),Z3813⟩,⟨⟨(R Z957 u20 20),(R Z5435 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1852,(R Z7636 u24 24),Z1852,Z1852⟩,Z2787,Z4203⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4651,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1200,Z5675,Z1200,Z1200⟩,Z2212,Z3325⟩,⟨⟨Z347,Z4883,Z347,Z347⟩,⟨(R u60 Z1423 60),Z6849,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3619⟩,⟨⟨Z574,Z5209,Z574,Z574⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u49 Z2577 49),Z3881⟩,⟨⟨(R u84 Z1022 84),(R Z5473 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u45 Z1885 45),(R Z7705 u40 40),(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u113 Z2933 113),Z4234⟩⟩,⟨⟨⟨Z146,Z4769,Z146,Z146⟩,⟨(R u29 Z1267 29),(R Z5727 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2240,Z3399⟩,⟨⟨(R Z404 u80 80),Z4954,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z7079 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u127 (R u109 Z2424 109) 127),Z3677⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5242,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1755,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1755,Z1755⟩,(R u113 Z2617 113),Z4023⟩,⟨⟨(R u84 Z1041 84),Z5521,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1990,Z7782,Z1990,Z1990⟩,(R u60 Z3007 60),Z4402⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4813,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1337,(R Z5818 u103 103),Z1337,Z1337⟩,(R u60 Z2258 60),Z3498⟩,⟨⟨Z516,Z4979,Z516,Z516⟩,⟨(R u29 Z1502 29),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2505 49),Z3735⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5279,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,(R (R Z7470 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2720 113),Z4080⟩,⟨⟨(R Z1117 u24 24),Z5567,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2083,(R u60 Z3066 60),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4568,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1178,Z5633,Z1178,Z1178⟩,(R u74 Z2171 74),(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z308,(R Z4851 u103 103),Z308,Z308⟩,⟨Z1407,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1407,Z1407⟩,(R u45 Z2298 45),Z3578⟩,⟨⟨Z555,Z5015,Z555,Z555⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7421 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2529 49),Z3830⟩,⟨⟨(R u84 Z968 84),Z5443,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1859,(R Z7645 u24 24),Z1859,Z1859⟩,(R u127 Z2828 127),Z4208⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4676,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1232 84),Z5693,(R u84 Z1232 84),(R u84 Z1232 84)⟩,Z2222,Z3335⟩,⟨⟨(R Z351 u103 103),Z4923,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u60 Z1432 60),Z6863,(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2382,Z3639⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z5217,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7437 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2588 49),Z3983⟩,⟨⟨(R u84 Z1027 84),(R Z5481 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1920 u103 103),Z7734,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2946,Z4332⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4773,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1292 93),Z5754,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2244,Z3434⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4959,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u29 Z1473 29),(R (R Z7117 u24 24) u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2458 u16 16) u64 64),Z3688⟩,⟨⟨(R Z747 u16 16),Z5251,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1763 u66 66),(R (R Z7458 u16 16) u80 80),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u60 (R u56 Z2639 56) 60),Z4031⟩,⟨⟨(R u29 Z1051 29),Z5533,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z2000 u40 40),(R (R Z7802 u40 40) u64 64),(R Z2000 u40 40),(R Z2000 u40 40)⟩,(R u127 Z3037 127),Z4427⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4820,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1355 u94 94),(R Z6139 u40 40),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u60 Z2262 60),Z3528⟩,⟨⟨Z522,Z4984,Z522,Z522⟩,⟨(R u29 Z1555 29),Z7347,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2509 113),Z3741⟩,⟨⟨Z900,(R Z5287 u103 103),Z900,Z900⟩,⟨Z1826,(R (R Z7475 u16 16) u80 80),Z1826,Z1826⟩,(R u56 Z2738 56),Z4088⟩,⟨⟨(R u70 Z1124 70),Z5589,(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u45 Z2096 45),(R (R u60 Z3073 60) u64 64),Z4515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4603,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1184,(R Z5655 u103 103),Z1184,Z1184⟩,(R u74 Z2182 74),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z320,Z4861,Z320,Z320⟩,⟨Z1411,(R (R Z6791 u16 16) u80 80),Z1411,Z1411⟩,(R u45 Z2302 45),Z3595⟩,⟨⟨Z559,Z5023,Z559,Z559⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z7425 u16 16) u24 24) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2549 113),Z3854⟩,⟨⟨(R u84 Z972 84),Z5454,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1865,(R (R Z7661 u24 24) u40 40),Z1865,Z1865⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64),Z4212⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1239 84),Z5711,(R u84 Z1239 84),(R u84 Z1239 84)⟩,Z2229,Z3352⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4927,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u84 Z1444 84),(R (R Z7069 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2393 45),Z3645⟩,⟨⟨Z600,Z5229,Z600,Z600⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7441 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2603 113),Z3996⟩,⟨⟨(R u84 Z1033 84),Z5489,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z7742 u40 40),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,(R u126 Z2978 126),Z4350⟩⟩,⟨⟨⟨Z176,Z4779,Z176,Z176⟩,⟨Z1309,Z5774,Z1309,Z1309⟩,Z2249,Z3464⟩,⟨⟨(R u78 (R u74 Z491 74) 78),Z4967,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,⟨(R u29 Z1477 29),(R Z7149 u40 40),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2466,Z3712⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5259,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1789,(R (R (R Z7462 u16 16) u40 40) u80 80),Z1789,Z1789⟩,(R (R Z2675 u120 120) u124 124),Z4056⟩,⟨⟨(R u93 Z1077 93),Z5537,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2069,(R u127 Z3044 127),Z4450⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4829,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1369,(R (R Z6341 u16 16) u80 80),Z1369,Z1369⟩,Z2273,Z3534⟩,⟨⟨Z539,Z4992,Z539,Z539⟩,⟨(R u29 Z1567 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2513 113),Z3760⟩,⟨⟨(R Z906 u20 20),Z5418,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1833,(R (R Z7481 u16 16) u80 80),Z1833,Z1833⟩,(R u56 Z2750 56),Z4095⟩,⟨⟨(R u70 Z1137 70),Z5599,(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u109 Z2122 109),(R u45 (R u29 Z3124 29) 45),(R Z4523 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4628 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1196,Z5663,Z1196,Z1196⟩,Z2204,(R u126 Z3306 126)⟩,⟨⟨Z332,Z4871,Z332,Z332⟩,⟨Z1416,Z6839,Z1416,Z1416⟩,(R u45 Z2312 45),Z3615⟩,⟨⟨Z563,(R Z5031 u103 103),Z563,Z563⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R Z7429 u16 16) u24 24) u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u113 Z2554 113),Z3864⟩,⟨⟨Z988,Z5458,Z988,Z988⟩,⟨Z1869,(R Z7668 u24 24),Z1869,Z1869⟩,Z2916,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4743 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,Z5719,Z1254,Z1254⟩,Z2236,Z3392⟩,⟨⟨Z386,Z4931,Z386,Z386⟩,⟨Z1451,(R (R (R Z7074 u16 16) u40 40) u80 80),Z1451,Z1451⟩,(R u127 (R u109 Z2411 109) 127),Z3671⟩,⟨⟨(R u74 Z607 74),Z5238,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1736,(R (R (R Z7445 u16 16) u40 40) u80 80),Z1736,Z1736⟩,(R u113 Z2613 113),Z4007⟩,⟨⟨(R u84 Z1037 84),(R Z5513 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u70 Z1960 70),(R Z7770 u40 40),(R u70 Z1960 70),(R u70 Z1960 70)⟩,(R u126 Z2991 126),Z4378⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4804,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1329,Z5796,Z1329,Z1329⟩,(R u60 Z2254 60),Z3489⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R Z4971 u103 103),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨(R u93 Z1490 93),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2484 u80 80) u110 110),Z3718⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5263,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1812 u103 103),(R (R (R Z7466 u16 16) u40 40) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2708 113),Z4075⟩,⟨⟨Z1091,Z5554,Z1091,Z1091⟩,(R (R Z2079 u103 103) u120 120),(R u60 Z3056 60),Z4471⟩⟩,⟨⟨⟨(R u78 (R u70 Z288 70) 78),Z4833,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1382,(R Z6567 u64 64),Z1382,Z1382⟩,Z2281,Z3543⟩,⟨⟨Z544,Z4997,Z544,Z544⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2517 113),Z3764⟩,⟨⟨(R u84 Z924 84),Z5426,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1840 u40 40),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u126 Z2777 126),Z4104⟩,⟨⟨Z1165,Z5603,Z1165,Z1165⟩,(R Z2158 u10 10),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z4530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21541 ok21541)
