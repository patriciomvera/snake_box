import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s30490 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 7822176177757792567324) (lf 1351717) (lf 1351717)) (node (lf 614411) (lf 16845946950) (lf 614411) (lf 614411)) (node (lf 16040960235) (lf 114360215797796) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677795335) (lf 756694358065217564) (lf 1677795335) (lf 1677795335)) (node (lf 15772016811) (lf 9371954882630858309662) (lf 15772016811) (lf 15772016811)) (node (lf 46734814781461) (lf 1130522266074546232) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783987) (lf 1153012775078117412) (lf 17114783987) (lf 17114783987))) (node (node (lf 5436219405) (lf 878297596391964716) (lf 5436219405) (lf 5436219405)) (node (lf 169328549068820) (lf 8265060184905422045248) (lf 169328549068820) (lf 169328549068820)) (node (lf 14564368537) (lf 78074452492296) (lf 14564368537) (lf 14564368537)) (lf 3178761)) (node (node (lf 48929945346069) (lf 1008923977362178134) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325167) (lf 1130485979371716622) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 6789077437138304417806) (lf 843877) (lf 843877)) (lf 3473723))) (node (node (node (lf 1204363) (lf 3309943) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 9371729701549977747484) (lf 96218610196615) (lf 96218610196615)) (node (lf 112713566560397) (lf 2097179) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 13959299120) (lf 8523735147) (lf 8523735147))) (node (node (lf 13624254603) (lf 756694358199435294) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 8265006128515753967656) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117540287063797563540) (lf 1130537660042870852) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443449529) (lf 882806686598234160) (lf 16443449529) (lf 16443449529))) (node (node (lf 1220629) (lf 864786790463569966) (lf 1220629) (lf 1220629)) (node (lf 466969) (lf 9371954913417183887446) (lf 466969) (lf 466969)) (node (lf 1827019) (lf 129751499767816) (lf 1827019) (lf 1827019)) (lf 3391773)) (node (node (lf 119309428007063) (lf 6198817661073102192664) (lf 119309428007063) (lf 119309428007063)) (node (lf 140750441922744) (lf 85221681463310) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 1153012773601722382) (lf 1925315) (lf 1925315)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 6420223629252828135454) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449698375) (lf 1130517866820010022) (lf 7449698375) (lf 7449698375)) (node (lf 17248919761) (lf 114362363281476) (lf 17248919761) (lf 17248919761))) (node (node (lf 112710479093893) (lf 963857187447791646) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049810471) (lf 9371729710346070769708) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151126) (lf 1130522267685158992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975227999) (lf 130849266532400) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 117108525670533) (lf 963875879145439267) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564861) (lf 137997836484616) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1107960283043069960) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 1302683) (lf 7822194189957278826520) (lf 1302683) (lf 1302683)) (node (lf 11953940565910645915652) (lf 1130522263658627092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 9932963860) (lf 16443613413) (lf 16443613413)) (lf 3277139))) (node (node (node (lf 2617368583) (lf 878307490654584856) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335497) (lf 8264925058224903012382) (lf 101716168335497) (lf 101716168335497)) (node (lf 1843409) (lf 138002668585008) (lf 1843409) (lf 1843409)) (node (lf 7852679253) (lf 130856380121176) (lf 7852679253) (lf 7852679253))) (node (node (lf 3154370575) (lf 918841537642201128) (lf 3154370575) (lf 3154370575)) (node (lf 35737416622125) (lf 7822284274044454305838) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287348761) (lf 130852286480488) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105537) (lf 1153040265150922822) (lf 2105537) (lf 2105537))) (node (node (lf 87421443301523) (lf 963882483530252364) (lf 87421443301523) (lf 87421443301523)) (node (lf 105565801250972) (lf 10403020812) (lf 105565801250972) (lf 105565801250972)) (node (lf 17114587295) (lf 129751768203276) (lf 17114587295) (lf 17114587295)) (lf 3457327)) (node (node (lf 10551960965571011592206) (lf 7896125281440327368728) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14564253893) (lf 1130534358420930582) (lf 14564253893) (lf 14564253893)) (node (lf 16577847527) (lf 108861718052886) (lf 16577847527) (lf 16577847527)) (lf 3440987)))) (node (node (node (node (lf 548871) (lf 3260777) (lf 548871) (lf 548871)) (node (lf 95119098552453) (lf 6420241642551826022428) (lf 95119098552453) (lf 95119098552453)) (node (lf 1053954476615417994) (lf 16846094424) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 135250937036836) (lf 1941613) (lf 1941613))) (node (node (lf 9740061028098481635332) (lf 783712101566103580) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941055131661) (lf 7895981175048344272936) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327403610133) (lf 1130537659237564472) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 828752498369429540) (lf 16577781975) (lf 16577781975))) (node (node (lf 1225023082331226124) (lf 878307491996762156) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 3825524759) (lf 9371900858127027437632) (lf 3825524759) (lf 3825524759)) (node (lf 778323) (lf 639585920856735752) (lf 778323) (lf 778323)) (lf 3457291)) (node (node (lf 31337759285257) (lf 1144037461594194016) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356228145) (lf 1130494775464869902) (lf 35738356228145) (lf 35738356228145)) (node (lf 942147) (lf 101164599672846) (lf 942147) (lf 942147)) (lf 3375425))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 1035923583082487970) (lf 8265006121918684200988) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 130306155323533) (lf 90170355744804) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 15972810800) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 774706001822973982) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674276) (lf 9371864816135868874792) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834291348) (lf 936857584546742342) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153056760913395896) (lf 101162049536048) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 46731190542357) (lf 963865983540813870) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543145) (lf 137999849668635) (lf 4362543145) (lf 4362543145)) (node (lf 2056403) (lf 738665108900970504) (lf 2056403) (lf 2056403)) (lf 3522845)) (node (node (lf 119309428007049) (lf 7526983234382605828120) (lf 119309428007049) (lf 119309428007049)) (node (lf 581699) (lf 1130534357884059662) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 7674674275065304383502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 702645109250031640) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 9371702681051725103134) (lf 57727649128485) (lf 57727649128485)) (node (lf 12322848423588385046542) (lf 1130533259983028262) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17181819088) (lf 135253084520516) (lf 17181819088) (lf 17181819088))) (node (node (lf 918820095354028164) (lf 1008893184392585246) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 91277957943850287122137102) (lf 8265006130714777223212) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804250415255) (lf 1130534362313244752) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884026638398) (lf 1108016358136594480) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 954846693886673028) (lf 1008911876090232867) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2056381) (lf 1130517864806744072) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 1153022668803866632) (lf 6510338079) (lf 6510338079)) (lf 3457321)) (node (node (lf 1279038238836817932) (lf 7084333434206809341976) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295801989) (lf 1130538756333289492) (lf 14295801989) (lf 14295801989)) (node (lf 16443547813) (lf 17181081620) (lf 16443547813) (lf 16443547813)) (lf 3539285))) (node (node (node (lf 9597689991) (lf 954870333587488792) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 7896071241543333707806) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5839151123) (lf 6979715099) (lf 5839151123) (lf 5839151123)) (node (lf 958549) (lf 16375513192) (lf 958549) (lf 958549))) (node (node (lf 86871016292486) (lf 954870334661230632) (lf 86871016292486) (lf 86871016292486)) (node (lf 4362477615) (lf 7822338317239982850094) (lf 4362477615) (lf 4362477615)) (node (lf 1549291054346977304) (lf 17181925480) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3195139)) (node (node (lf 118207768879239) (lf 1144026463994478659) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592287) (lf 1130512367516958732) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 7969732107153134878732) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375413)) (node (node (lf 855771350710796430) (lf 9371900836136794882072) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14564253833) (lf 16845668388) (lf 14564253833) (lf 14564253833)) (node (lf 16577781927) (lf 17181098006) (lf 16577781927) (lf 16577781927)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 1138821) (lf 1138821)) (node (lf 1026915284316102818) (lf 7895981168451274506268) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 44535388872717) (lf 16846258284) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 118758396592166) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 92919001325701) (lf 954870333855924252) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416805) (lf 7527055300772736909352) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308436063486623764) (lf 1130512371275055172) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249001717) (lf 91266444820518) (lf 17249001717) (lf 17249001717))) (node (node (lf 5570207763) (lf 1008900880973791267) (lf 5570207763) (lf 5570207763)) (node (lf 7986274327) (lf 8265096220299510841420) (lf 7986274327) (lf 7986274327)) (node (lf 614427) (lf 90169080578056) (lf 614427) (lf 614427)) (lf 3490065)) (node (node (lf 10330428896601853558792) (lf 6346382606463792283672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926223028272) (lf 882790748645785614) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 9530310670) (lf 1990885) (lf 1990885)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 9371864809538799108124) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 140748494503963) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 107764488110136) (lf 17114718439) (lf 17114718439))) (node (node (lf 5167489029) (lf 864777994168983582) (lf 5167489029) (lf 5167489029)) (node (lf 1062952877763625100) (lf 8265105207707556298792) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254343) (lf 1130533262130511942) (lf 65426915254343) (lf 65426915254343)) (node (lf 2089211) (lf 140750776483888) (lf 2089211) (lf 2089211))) (node (node (lf 5704491029) (lf 1144009973803499566) (lf 5704491029) (lf 5704491029)) (node (lf 12953526441) (lf 138005219033115) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956932425629850) (lf 6789149491433807593480) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473695)) (node (node (lf 972878684850667656) (lf 9371657641756916432920) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1630403) (lf 9932333076) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 675621311187435540) (lf 7047258181) (lf 7047258181)) (lf 3457357))) (node (node (node (lf 13221666949) (lf 756694357796782104) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061833) (lf 7822194193255813709854) (lf 31339370061833) (lf 31339370061833)) (node (lf 1712209) (lf 140754334040102) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 135253218738246) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828892453707908) (lf 1144021518340046878) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131403384938639) (lf 9371864818334892130348) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 138003205652568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099733975230) (lf 140749837238328) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1677910035) (lf 1144019866924613667) (lf 1677910035) (lf 1677910035)) (node (lf 1466539) (lf 1130534357481406472) (lf 1466539) (lf 1466539)) (node (lf 1040479) (lf 78074720927756) (lf 1040479) (lf 1040479)) (lf 3391789)) (node (node (lf 121506572181645) (lf 8264925054926368129048) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 137998776008726) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 828743699055116308) (lf 7449944167) (lf 7449944167)) (lf 3473751))) (node (node (node (lf 10134610055) (lf 1008895936929988632) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 7896125284738862252062) (lf 3154485291) (lf 3154485291)) (node (lf 14295916691) (lf 130852286480432) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 135255768875116) (lf 2023543) (lf 2023543))) (node (node (lf 783713206178758790) (lf 1008898681950502947) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477609) (lf 7896161322331974303790) (lf 4362477609) (lf 4362477609)) (node (lf 119311441764505) (lf 1130537662861443182) (lf 119311441764505) (lf 119311441764505)) (lf 3293443)) (node (node (lf 7895918115861830975622) (lf 1008922871206674467) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1040447) (lf 137998105378828) (lf 1040447) (lf 1040447)) (node (lf 141302345490641) (lf 7305793435686459179020) (lf 141302345490641) (lf 141302345490641)) (lf 3359031)) (node (node (lf 8191210140077751713934) (lf 6346391615862070296604) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14564335753) (lf 1269808) (lf 14564335753) (lf 14564335753)) (node (lf 1621353597059760168) (lf 972859988790083606) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 7527055294175667142684) (lf 1368103) (lf 1368103)) (node (lf 12248998395249496195084) (lf 16846323828) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906676909) (lf 17181229094) (lf 15906676909) (lf 15906676909))) (node (node (lf 756688309476966532) (lf 1008892084880957468) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11068532859376786292748) (lf 9371729708147047514152) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 134704738771093) (lf 1130522266879852612) (lf 134704738771093) (lf 134704738771093)) (node (lf 17249001657) (lf 1153035864956862502) (lf 17249001657) (lf 17249001657))) (node (node (lf 14161191059) (lf 1144008874291871788) (lf 14161191059) (lf 14161191059)) (node (lf 1396180759429300246) (lf 9371954907919625748556) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 1810635) (lf 108860778528776) (lf 1810635) (lf 1810635)) (lf 3375385)) (node (node (lf 84122774184073) (lf 7822122132363240767512) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115624304824) (lf 936833944174329870) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 1153011674090078222) (lf 1990887) (lf 1990887)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 8265105201110486532124) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 1130511269750145062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 12348883000) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 42334217805837) (lf 918821190502998046) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060971) (lf 7527055302971760164908) (lf 61026184060971) (lf 61026184060971)) (node (lf 65427317907527) (lf 1107994367903711259) (lf 65427317907527) (lf 65427317907527)) (node (lf 3113076) (lf 1071975465952673840) (lf 3113076) (lf 3113076))) (node (node (lf 117108525670547) (lf 954868679756480547) (lf 117108525670547) (lf 117108525670547)) (node (lf 516139) (lf 1130485978969063432) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 828737101985349640) (lf 14832804045) (lf 14832804045)) (lf 3195173)) (node (node (lf 253979) (lf 9371702677753190219800) (lf 253979) (lf 253979)) (node (lf 46734412128261) (lf 137998641790996) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 107762072190996) (lf 7315693605) (lf 7315693605)) (lf 3440975))) (node (node (node (lf 1543577607) (lf 783715955561054232) (lf 1543577607) (lf 1543577607)) (node (lf 89462576903014139050622984) (lf 7084333437505344225310) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 6510223437) (lf 138001863180336) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 135253889826896) (lf 16577880243) (lf 16577880243))) (node (node (lf 122887) (lf 878297596123529256) (lf 122887) (lf 122887)) (node (lf 1071961176664260750) (lf 8265105209906579554348) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 1108004263508508699) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067201) (lf 972885278631592004) (lf 17249067201) (lf 17249067201))) (node (node (lf 1677910023) (lf 954875276826345507) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150015983770) (lf 1130481581190922252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 90169349013516) (lf 17114603743) (lf 17114603743)) (lf 3522861)) (node (node (lf 990895282651873420) (lf 7896071238244798824472) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14430036103) (lf 1130517865746268182) (lf 14430036103) (lf 14430036103)) (node (lf 7986864231) (lf 1153055654958497812) (lf 7986864231) (lf 7986864231)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 1143997876692082712) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 8265096195010743402526) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 17180262427) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 747687701318516772) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435940873) (lf 1144006675268616232) (lf 5435940873) (lf 5435940873)) (node (lf 3825508373) (lf 9371909855430677545006) (lf 3825508373) (lf 3825508373)) (node (lf 15101272277) (lf 140754334679156) (lf 15101272277) (lf 15101272277)) (lf 3449251)) (node (node (lf 963857191810515078) (lf 1144030862041055299) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575599) (lf 140754333827084) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 1153040261258608652) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506487)) (node (node (lf 1351843) (lf 7895918118056491204636) (lf 1351843) (lf 1351843)) (node (lf 118761216065672) (lf 13154607172) (lf 118761216065672) (lf 118761216065672)) (node (lf 197919140249640) (lf 1153040261929697302) (lf 197919140249640) (lf 197919140249640)) (lf 3162467))))) (node (node (node (node (node (lf 286725) (lf 3342691) (lf 286725) (lf 286725)) (node (lf 3020234789) (lf 7895963154052764991516) (lf 3020234789) (lf 3020234789)) (node (lf 15772262603) (lf 13959299099) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 118758262374436) (lf 16040943819) (lf 16040943819))) (node (node (lf 2751537159) (lf 878294296783290396) (lf 2751537159) (lf 2751537159)) (node (lf 8633859947400709554314) (lf 6420241649148895789096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158293) (lf 138001058168888) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 828752495148138532) (lf 16577880279) (lf 16577880279))) (node (node (lf 5436219401) (lf 864785690750451747) (lf 5436219401) (lf 5436219401)) (node (lf 169332575764516) (lf 9371864829330008408128) (lf 169332575764516) (lf 169332575764516)) (node (lf 1843417) (lf 6124958618387998687240) (lf 1843417) (lf 1843417)) (lf 3211529)) (node (node (lf 31337759301641) (lf 1144031961552699427) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114325151) (lf 10403037198) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 90169483231246) (lf 827459) (lf 827459)) (lf 3506491))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 7527136358968959959068) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301381) (lf 2097307) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438324271) (lf 14496235568) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11476787339) (lf 756691603313459230) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 9371810772940340330536) (lf 130304812884133) (lf 130304812884133)) (node (lf 9003002018649834406036) (lf 1107993268392067099) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248755897) (lf 891813885987192880) (lf 17248755897) (lf 17248755897))) (node (node (lf 1677893651) (lf 878307492130979886) (lf 1677893651) (lf 1677893651)) (node (lf 4362543145) (lf 137997836312584) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 135249057988616) (lf 2056415) (lf 2056415)) (lf 3440925)) (node (node (lf 101715094446217) (lf 6346391613663047041048) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441906360) (lf 137998239596558) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 828740400520232974) (lf 1925283) (lf 1925283)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 7527028273677414498334) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449862215) (lf 1130522264866586662) (lf 7449862215) (lf 7449862215)) (node (lf 140753462198480) (lf 118760409858116) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 112711552835717) (lf 963877533244899358) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 7527136367765052981292) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215052822) (lf 114359612014672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975227967) (lf 134148204068912) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 702645114753925252) (lf 963875884313002048) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1548467) (lf 1130504670667014152) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 140746615554056) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 1269907) (lf 7895981166252251250712) (lf 1269907) (lf 1269907)) (node (lf 14295867589) (lf 1130533258775068692) (lf 14295867589) (lf 14295867589)) (node (lf 15906676933) (lf 129752305074196) (lf 15906676933) (lf 15906676933)) (lf 3293523))) (node (node (node (lf 2617434119) (lf 918817891968114712) (lf 2617434119) (lf 2617434119)) (node (lf 101716168319113) (lf 9371729702649489375262) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728595) (lf 118753161773083) (lf 1728595) (lf 1728595)) (node (lf 958579) (lf 134154915053656) (lf 958579) (lf 958579))) (node (node (lf 96217938911371) (lf 954855485616750627) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288719405) (lf 7896071250339426730030) (lf 3288719405) (lf 3288719405)) (node (lf 53332287332377) (lf 138004682096744) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 140751447851088) (lf 17248821441) (lf 17248821441))) (node (node (lf 118207768879251) (lf 1008918477656555596) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 1130494775330652172) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 135249326424076) (lf 1843297) (lf 1843297)) (lf 3522863)) (node (node (lf 10551960982613777399830) (lf 8265060162915189489688) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13356277897) (lf 1130537656955863062) (lf 13356277897) (lf 13356277897)) (node (lf 16040911047) (lf 118757322850326) (lf 16040911047) (lf 16040911047)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 125905692598437) (lf 7084324429206577840156) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 1269864) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 17181212708) (lf 7315742797) (lf 7315742797))) (node (node (lf 92919001325703) (lf 864780749122306076) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416811) (lf 8264916056523206393896) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135043605) (lf 1130538758749208632) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421719) (lf 1153022670682914852) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1225023082331226120) (lf 954857684640227372) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 7986421799) (lf 8265105220901695832128) (lf 7986421799) (lf 7986421799)) (node (lf 778315) (lf 81372987424776) (lf 778315) (lf 778315)) (lf 3375377)) (node (node (lf 48929945329673) (lf 1144037459110920259) (lf 48929945329673) (lf 48929945329673)) (node (lf 1441187619047669808) (lf 85221681004558) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 107761669537806) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 9371810766343270563868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793800333) (lf 882795697320525860) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 16375513136) (lf 8523735087) (lf 8523735087))) (node (node (lf 1946263563) (lf 783715955963707422) (lf 1946263563) (lf 1946263563)) (node (lf 1062944631225090188) (lf 7896161319033439420456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 1130517868967493702) (lf 1761367) (lf 1761367)) (node (lf 135256306548920) (lf 1071957873766367280) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1677893637) (lf 1008901984982138926) (lf 1677893637) (lf 1677893637)) (node (lf 4362543129) (lf 138001057775643) (lf 4362543129) (lf 4362543129)) (node (lf 1728667) (lf 6789140484234552836104) (lf 1728667) (lf 1728667)) (lf 3359007)) (node (node (lf 972861642219094152) (lf 7822131139562495524888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 614467) (lf 1130538755930636302) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 7305793436785970806798) (lf 1876069) (lf 1876069)) (lf 3375437))) (node (node (node (lf 11074117765) (lf 734173610880778264) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 6420241643651337650206) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879407054862) (lf 1130534359494672422) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17181802704) (lf 17181474884) (lf 17181802704) (lf 17181802704))) (node (node (lf 918828891447050372) (lf 1008913529518686238) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96218744414351) (lf 9371810775139363586092) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164759) (lf 1130537660848177232) (lf 135804116164759) (lf 135804116164759)) (node (lf 14093884494345342271550) (lf 140753461166128) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 954848892909928580) (lf 1008911880586788928) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564851) (lf 1130522262853320712) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 7305793433487435923464) (lf 778327) (lf 778327)) (lf 3244331)) (node (node (lf 156132597514260) (lf 7527055291976643887128) (lf 156132597514260) (lf 156132597514260)) (node (lf 125908377247941) (lf 10066550806) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 738671705970737172) (lf 15369543845) (lf 15369543845)) (lf 3359063))) (node (node (node (lf 10134560903) (lf 963853888912908312) (lf 10134560903) (lf 10134560903)) (node (lf 101166412513416) (lf 8265006123018195828766) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438002440724053245970) (lf 10402725936) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662549) (lf 16509747304) (lf 16443662549) (lf 16443662549))) (node (node (lf 95667109314694) (lf 963862690173468712) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737416605737) (lf 7896125293534955274286) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549291054346960920) (lf 1130534364192292972) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3219847)) (node (node (lf 118208171532435) (lf 1144026468625399884) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523358271) (lf 1130517865075179532) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818520) (lf 828739301008605196) (lf 193520556818520) (lf 193520556818520)) (lf 3391797)) (node (node (lf 999886538786652302) (lf 8265105198911463276568) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14564335813) (lf 11141341222) (lf 14564335813) (lf 14564335813)) (node (lf 15503777959) (lf 747680004737122326) (lf 15503777959) (lf 15503777959)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 8264916049926136627228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 15973179502) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 11140923430) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268778629) (lf 963856087936163868) (lf 10268778629) (lf 10268778629)) (node (lf 59926672416781) (lf 7822203205952626606120) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308434414017740820) (lf 936856485035114564) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577896665) (lf 140748628820006) (lf 16577896665) (lf 16577896665))) (node (node (lf 10109185061857406386195) (lf 1008900885470511148) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 1396149973103722518) (lf 9371900864724097204300) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1558297153620230170) (lf 91268592222216) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3522833)) (node (node (lf 10330573028832560988180) (lf 6420169582758764707864) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 1130511268139532302) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 130851414065166) (lf 1876163) (lf 1876163)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 7896161312436369653788) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707800064226900869260) (lf 91269867372582) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 108863999754296) (lf 16040911023) (lf 16040911023))) (node (node (lf 3020136461) (lf 864780749256523806) (lf 3020136461) (lf 3020136461)) (node (lf 1433647) (lf 9371909852132142661672) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1071965573368102982) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056435) (lf 140751447654448) (lf 2056435) (lf 2056435))) (node (node (lf 83418980732527781374738436) (lf 918839888039215168) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526425) (lf 1130480481410842632) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 7674593206973476683784) (lf 15101305045) (lf 15101305045)) (lf 3490079)) (node (node (lf 972878684850651272) (lf 6420223625954293252120) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1663171) (lf 738675560972320788) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 90169885884436) (lf 7047258149) (lf 7047258149)) (lf 3490125))) (node (node (node (lf 13221798021) (lf 878294296514854936) (lf 13221798021) (lf 13221798021)) (node (lf 57728186064937) (lf 7895981169550786134046) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510223437) (lf 101158828245019) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 17181491270) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 774711505823563816) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 7896161321232462676012) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 1130533263338471512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099197104318) (lf 7969885260326791331908) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47830433718291) (lf 1144019869408149568) (lf 47830433718291) (lf 47830433718291)) (node (lf 1400987) (lf 1130537656016338952) (lf 1400987) (lf 1400987)) (node (lf 778271) (lf 639588116121894924) (lf 778271) (lf 778271)) (lf 3440941)) (node (node (lf 846763051944411276) (lf 9371729699350954491928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5839052807) (lf 1130504671606538262) (lf 5839052807) (lf 5839052807)) (node (lf 7986815079) (lf 972858889278455828) (lf 7986815079) (lf 7986815079)) (lf 3490135))) (node (node (node (lf 11208351879) (lf 1008889885857701912) (lf 11208351879) (lf 11208351879)) (node (lf 3154468875) (lf 8265060166213724373022) (lf 3154468875) (lf 3154468875)) (node (lf 16309215443) (lf 138004682096688) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260759) (lf 135255903092846) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1006739465) (lf 1008898686447255592) (lf 1006739465) (lf 1006739465)) (node (lf 11215908654132681343016) (lf 8265096203806836424750) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1777879) (lf 1130538762373087342) (lf 1777879) (lf 1777879)) (lf 3326211)) (node (node (lf 963857191877664914) (lf 1008922875703066708) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228243487) (lf 1130533258238197772) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474257) (lf 7969876222341210996748) (lf 141302345474257) (lf 141302345474257)) (lf 3408183)) (node (node (lf 303139) (lf 6420178592157042720796) (lf 303139) (lf 303139)) (node (lf 118761216065732) (lf 2056240) (lf 118761216065732) (lf 118761216065732)) (node (lf 1621353597059760168) (lf 140747555078166) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 7822203199355556839452) (lf 3154452519) (lf 3154452519)) (node (lf 12249124497688531386380) (lf 16509747227) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906480301) (lf 12348489776) (lf 15906480301) (lf 15906480301))) (node (node (lf 2885804043) (lf 1008913529384468508) (lf 2885804043) (lf 2885804043)) (node (lf 11068532859376786243596) (lf 7527136365566029725736) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 134705007206597) (lf 138001863475268) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577667257) (lf 1153040263003439142) (lf 16577667257) (lf 16577667257))) (node (node (lf 12013723795) (lf 1144008871808360492) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8265105231896812109908) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 114358336749576) (lf 2056413) (lf 2056413)) (lf 3408153)) (node (node (lf 101715094462613) (lf 7895909108658213191704) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151800) (lf 1130517865209397262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 747675606690611214) (lf 1892547) (lf 1892547)) (lf 3227973))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061863) (lf 9371909845535072895004) (lf 31339370061863) (lf 31339370061863)) (node (lf 7449747527) (lf 891803996086911014) (lf 7449747527) (lf 7449747527)) (node (lf 17248936173) (lf 129754720993336) (lf 17248936173) (lf 17248936173))) (node (node (lf 95118293049483) (lf 918841536971112478) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189316623) (lf 7822203208151649861676) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 1130538759688732742) (lf 65426780905495) (lf 65426780905495)) (node (lf 3113068) (lf 1108004263508508720) (lf 3113068) (lf 3113068))) (node (node (lf 86321931657349) (lf 954868685058244672) (lf 86321931657349) (lf 86321931657349)) (node (lf 516123) (lf 10402988040) (lf 516123) (lf 516123)) (node (lf 14832803997) (lf 936823494652854280) (lf 14832803997) (lf 14832803997)) (lf 3309861)) (node (node (lf 221203) (lf 6420241640352802766872) (lf 221203) (lf 221203)) (node (lf 11953940565911115702338) (lf 1130504671472320532) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564549) (lf 108861583835156) (lf 7852564549) (lf 7852564549)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 878297595049787416) (lf 2617319431) (lf 2617319431)) (node (lf 89464347826477860678582280) (lf 7527055295275178770462) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15101206733) (lf 108862053597232) (lf 15101206733) (lf 15101206733)) (node (lf 16309182643) (lf 17181573200) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154370575) (lf 864783498371137576) (lf 3154370575) (lf 3154370575)) (node (lf 1071961176664227982) (lf 9371909854331165917228) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777753) (lf 1130538760896692312) (lf 1777753) (lf 1777753)) (node (lf 17249067233) (lf 8781623064364780814404) (lf 17249067233) (lf 17249067233))) (node (node (lf 5838675991) (lf 954875276826345539) (lf 5838675991) (lf 5838675991)) (node (lf 12953559213) (lf 1130484879725854732) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 9395634188) (lf 15101321375) (lf 15101321375)) (lf 3359023)) (node (node (lf 8117414155484147122316) (lf 8265006119719660945432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503777927) (lf 1130522263792844822) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 90170020102166) (lf 7449927719) (lf 7449927719)) (lf 3293529))) (node (node (node (lf 13356032135) (lf 1144021517937393688) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 9371900839435329765406) (lf 11611234443) (lf 11611234443)) (node (lf 48933972369477) (lf 17181925424) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800663) (lf 6789149506826970382372) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219407) (lf 1144006672785104936) (lf 5436219407) (lf 5436219407)) (node (lf 7852204069) (lf 9371954891426951331886) (lf 7852204069) (lf 7852204069)) (node (lf 15101272277) (lf 76974940848136) (lf 15101272277) (lf 15101272277)) (lf 3482023)) (node (node (lf 1253401) (lf 1144030866671910996) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 698139315632504846) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 81373390077966) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359035)) (node (node (lf 1368227) (lf 8264852999531353325596) (lf 1368227) (lf 1368227)) (node (lf 118761216049288) (lf 16845930564) (lf 118761216049288) (lf 118761216049288)) (node (lf 7449976939) (lf 91270471270436) (lf 7449976939) (lf 7449976939)) (lf 3195235))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 155655) (lf 155655)) (node (lf 2751766533) (lf 8264898035527627112476) (lf 2751766533) (lf 2751766533)) (node (lf 13758980235) (lf 16846028880) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 11006705700) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677795333) (lf 774708756574732316) (lf 1677795333) (lf 1677795333)) (node (lf 1417261) (lf 7084324435803647606824) (lf 1417261) (lf 1417261)) (node (lf 64327403610181) (lf 1130533261190987832) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783975) (lf 90166933192740) (lf 17114783975) (lf 17114783975))) (node (node (lf 1225005487863463944) (lf 864785697394393132) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 169332575764500) (lf 7896161332227578953792) (lf 169332575764500) (lf 169332575764500)) (node (lf 15101272217) (lf 639585917098639368) (lf 15101272217) (lf 15101272217)) (lf 3293449)) (node (node (lf 48929945346057) (lf 1144031961552699459) (lf 48929945346057) (lf 48929945346057)) (node (lf 1144019871287591070) (lf 738675560569667598) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 876647) (lf 91268994875406) (lf 876647) (lf 876647)) (lf 3522875))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 127004935774343) (lf 7822284264148849655836) (lf 127004935774343) (lf 127004935774343)) (node (lf 130306155323589) (lf 2097403) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735143) (lf 852016) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624270987) (lf 878294296917508126) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 7822338313941447966760) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 1130538759554515012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140753999134936) (lf 936849882931986480) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1946329107) (lf 918829992434565166) (lf 1946329107) (lf 1946329107)) (node (lf 4362543129) (lf 137998641618964) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 17180983304) (lf 1826971) (lf 1826971)) (lf 3473693)) (node (node (lf 119307280490633) (lf 6420178589958019465240) (lf 119307280490633) (lf 119307280490633)) (node (lf 1597507) (lf 1130533258372415502) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 78072305287182) (lf 1990851) (lf 1990851)) (lf 3260743))) (node (node (node (lf 11074084997) (lf 107215269134371) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 7895963155152276619294) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449665551) (lf 91269867831334) (lf 7449665551) (lf 7449665551)) (node (lf 17181819116) (lf 13154189380) (lf 17181819116) (lf 17181819116))) (node (node (lf 112711552966797) (lf 1008893184392323102) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957880799342247591950) (lf 7822284272944942678060) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 103367511432038389123694614) (lf 138002668781648) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720444884563640414) (lf 135247849914416) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7822122132367603810436) (lf 963875879145463872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548459) (lf 1130511267736879112) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 7674674271766769500168) (lf 794719) (lf 794719)) (lf 3326247)) (node (node (lf 1269899) (lf 8264916047727113371672) (lf 1269899) (lf 1269899)) (node (lf 15369609413) (lf 1130534358286712852) (lf 15369609413) (lf 15369609413)) (node (lf 15906676901) (lf 134150351650836) (lf 15906676901) (lf 15906676901)) (lf 3391829))) (node (node (node (lf 4764917767) (lf 918841536568459288) (lf 4764917767) (lf 4764917767)) (node (lf 101166412513444) (lf 7527136360068471586846) (lf 101166412513444) (lf 101166412513444)) (node (lf 5839167571) (lf 118757658394672) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 135254426697816) (lf 7852564565) (lf 7852564565))) (node (node (lf 96217938911367) (lf 954855490918711336) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622121) (lf 8265006131814288850990) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549291054346977364) (lf 138005084799080) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3162371)) (node (node (lf 87421443301511) (lf 1008918473160097859) (lf 87421443301511) (lf 87421443301511)) (node (lf 532543) (lf 137998104920076) (lf 532543) (lf 532543)) (node (lf 53332690018385) (lf 17181016076) (lf 53332690018385) (lf 53332690018385)) (lf 3211569)) (node (node (lf 10551960982613777399822) (lf 9371864807339775852568) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14564335815) (lf 1130538756467507222) (lf 14564335815) (lf 14564335815)) (node (lf 16040911015) (lf 10067181590) (lf 16040911015) (lf 16040911015)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905424130181) (lf 7527046286976412385308) (lf 125905424130181) (lf 125905424130181)) (node (lf 59928551710733) (lf 2056296) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 11140464678) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268778631) (lf 864776894858919964) (lf 10268778631) (lf 10268778631)) (node (lf 59926403964965) (lf 9371720700947792756776) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308436063486623812) (lf 140754334187576) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140204310323415) (lf 140748495061028) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1225023082331209736) (lf 963864884028997667) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 7986421783) (lf 9371909865326282195008) (lf 7986421783) (lf 7986421783)) (node (lf 778267) (lf 666607514862911496) (lf 778267) (lf 778267)) (lf 3408145)) (node (node (lf 48932092846101) (lf 1144037463741677664) (lf 48932092846101) (lf 48932092846101)) (node (lf 1441187619047669808) (lf 137998239137806) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 114358739402766) (lf 1892581) (lf 1892581)) (lf 3440961))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 1035920284480454790) (lf 7896125283639350624284) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 891802896575283236) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 16509747248) (lf 17114718443) (lf 17114718443))) (node (node (lf 5167489035) (lf 783713201077731358) (lf 5167489035) (lf 5167489035)) (node (lf 1062952877763674252) (lf 8265096200508301541416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106587207) (lf 108862053875782) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753998905528) (lf 140749836845104) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 5704458261) (lf 1008901980485607470) (lf 5704458261) (lf 5704458261)) (node (lf 3825541145) (lf 138001863180315) (lf 3825541145) (lf 3825541145)) (node (lf 2056395) (lf 738665112659066888) (lf 2056395) (lf 2056395)) (lf 3408159)) (node (node (lf 972878684850667668) (lf 7895918115857467949080) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 680003) (lf 140754333843470) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1153040261392826382) (lf 7315726437) (lf 7315726437)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 711652308504789016) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 7084324430306089467934) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879407022094) (lf 1130537658029604902) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7986913395) (lf 118760544075846) (lf 7986913395) (lf 7986913395))) (node (node (lf 918828892453707914) (lf 1144003926154002462) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403384971407) (lf 7822338316140471222316) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116066455) (lf 1130538760359821392) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099734106334) (lf 140753863868464) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 954848893111279748) (lf 1008911876090257472) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1564843) (lf 137997836943368) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1153035862943596552) (lf 8523604055) (lf 8523604055)) (lf 3326251)) (node (node (lf 156132597514252) (lf 7822203197156533583896) (lf 156132597514252) (lf 156132597514252)) (node (lf 117111747289221) (lf 16845553686) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820014244) (lf 747678905225494548) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408215))) (node (node (node (lf 11208302727) (lf 963877532842246168) (lf 11208302727) (lf 11208302727)) (node (lf 101166412497032) (lf 9371810767442782191646) (lf 101166412497032) (lf 101166412497032)) (node (lf 14430150867) (lf 16845176880) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 2097256) (lf 16443547861) (lf 16443547861))) (node (node (lf 95668115988618) (lf 963862685005930536) (lf 95668115988618) (lf 95668115988618)) (node (lf 3288703017) (lf 8265060175009817395246) (lf 3288703017) (lf 3288703017)) (node (lf 14564384981) (lf 1130537662727225452) (lf 14564384981) (lf 14564384981)) (lf 3227907)) (node (node (lf 118208171532423) (lf 963886874261880899) (lf 118208171532423) (lf 118208171532423)) (node (lf 516143) (lf 972862741059141644) (lf 516143) (lf 516143)) (node (lf 193520556818512) (lf 140746883989516) (lf 193520556818512) (lf 193520556818512)) (lf 3424565)) (node (node (lf 999903581552459926) (lf 9371909843336049639448) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14027366537) (lf 16845684774) (lf 14027366537) (lf 14027366537)) (node (lf 1108016365720617126) (lf 1153012774138593302) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 9371720694350722990108) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551661581) (lf 16846274670) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726061) (lf 130853024677926) (lf 15906726061) (lf 15906726061))) (node (node (lf 11342520453) (lf 963877533110681628) (lf 11342520453) (lf 11342520453)) (node (lf 59926403915789) (lf 7895990182247599030312) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319301) (lf 1130517868833275972) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896633) (lf 828753597881057318) (lf 16577896633) (lf 16577896633))) (node (node (lf 10134659219) (lf 1008900880973979692) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759832100902) (lf 8265105227498765598796) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 1827037) (lf 9127198728) (lf 1827037) (lf 1827037)) (lf 3391763)) (node (node (lf 10330573028832560988168) (lf 7084252369413516525592) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 141300197744825) (lf 891797947900542990) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 135249460641806) (lf 1876131) (lf 1876131)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174565) (lf 8265096193911231774748) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132620) (lf 137999849750566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 114361557975096) (lf 17114718383) (lf 17114718383))) (node (node (lf 5167620109) (lf 864777994370547742) (lf 5167620109) (lf 5167620109)) (node (lf 26941189349415) (lf 9371954888128416448552) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426915254295) (lf 1130534361642156102) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056427) (lf 118754235842608) (lf 2056427) (lf 2056427))) (node (node (lf 86321931657363) (lf 918839882200670272) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416524441) (lf 1130481580922486792) (lf 12416524441) (lf 12416524441)) (node (lf 15101305037) (lf 747672311913824264) (lf 15101305037) (lf 15101305037)) (lf 3522847)) (node (node (lf 1269787) (lf 7084306412609045069848) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 1130494775867523092) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 9932505108) (lf 7852630117) (lf 7852630117)) (lf 3539277))) (node (node (node (lf 1105927) (lf 774708756306296856) (lf 1105927) (lf 1105927)) (node (lf 57727649128457) (lf 8264916051025648255006) (lf 57727649128457) (lf 57727649128457)) (node (lf 663629) (lf 138001057775664) (lf 663629) (lf 663629)) (node (lf 16443662515) (lf 118761215164496) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080497675) (lf 878296496611885096) (lf 2080497675) (lf 2080497675)) (node (lf 1071961176664260774) (lf 8265096202707324796972) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076770979996205891734) (lf 1130534362850115672) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9408965512754617893054) (lf 9076689904751377694788) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2080579607) (lf 1144019866924638272) (lf 2080579607) (lf 2080579607)) (node (lf 2056363) (lf 1130538755527983112) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 81373255860236) (lf 8523603999) (lf 8523603999)) (lf 3457325)) (node (node (lf 990878240020267148) (lf 7527136356769936703512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504384708614) (lf 1130511268676403222) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 1098959680723877908) (lf 7047274567) (lf 7047274567)) (lf 3178841))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 7181033515) (lf 9371864810638310735902) (lf 7181033515) (lf 7181033515)) (node (lf 14430134419) (lf 138005084799024) (lf 14430134419) (lf 14430134419)) (node (lf 8523800691) (lf 135256305746036) (lf 8523800691) (lf 8523800691))) (node (node (lf 3288457229) (lf 1008913530189774888) (lf 3288457229) (lf 3288457229)) (node (lf 16308920467) (lf 9371900848231422787630) (lf 16308920467) (lf 16308920467)) (node (lf 14564384921) (lf 140754334629998) (lf 14564384921) (lf 14564384921)) (lf 3350935)) (node (node (lf 963853893275631750) (lf 1008922871206674499) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341871) (lf 1130534357749841932) (lf 8523341871) (lf 8523341871)) (node (lf 141302345441489) (lf 1153030365653811212) (lf 141302345441489) (lf 141302345441489)) (lf 3424567)) (node (node (lf 319523) (lf 7084261378811794538524) (lf 319523) (lf 319523)) (node (lf 114362498449544) (lf 16845832248) (lf 114362498449544) (lf 114362498449544)) (node (lf 1621353597059760168) (lf 1153022669743390742) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 2751782919) (lf 7895990175650529263644) (lf 2751782919) (lf 2751782919)) (node (lf 12249124496039062568972) (lf 16510050422) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1067481769849749676) (lf 13153894448) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 80396297311661228071944203) (lf 1144000075715338268) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 95119232770189) (lf 7822284270745919422504) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704470204565) (lf 1130533261996294212) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985305) (lf 140748629278758) (lf 17248985305) (lf 17248985305))) (node (node (lf 14161207443) (lf 1144021519279570988) (lf 14161207443) (lf 14161207443)) (node (lf 532537) (lf 9371909876321398472788) (lf 532537) (lf 532537)) (node (lf 1810587) (lf 118756383326216) (lf 1810587) (lf 1810587)) (lf 3424537)) (node (node (lf 119307280507029) (lf 8264843990133075312664) (lf 119307280507029) (lf 119307280507029)) (node (lf 1153027620231151800) (lf 972862741193359374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 6789149494732342476814) (lf 1892515) (lf 1892515)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 9371954881531346681884) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436399631) (lf 1130512369261789222) (lf 5436399631) (lf 5436399631)) (node (lf 16040960209) (lf 135252279214136) (lf 16040960209) (lf 16040960209))) (node (node (lf 112710479093899) (lf 954849988058832926) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026184060967) (lf 7895990184446622285868) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038939215151174) (lf 140750776483867) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 25502318700) (lf 140751984590896) (lf 25502318700) (lf 25502318700))) (node (node (lf 117108525703317) (lf 954868679756505152) (lf 117108525703317) (lf 117108525703317)) (node (lf 352283) (lf 16845438984) (lf 352283) (lf 352283)) (node (lf 14832738461) (lf 972852292208689160) (lf 14832738461) (lf 14832738461)) (lf 3326245)) (node (node (lf 221195) (lf 7084324427007554584600) (lf 221195) (lf 221195)) (node (lf 11953868503918561476612) (lf 1130511268542185492) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564517) (lf 114359142055956) (lf 7852564517) (lf 7852564517)) (lf 3490127))) (node (node (node (lf 4764803079) (lf 864780748853870616) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335525) (lf 7822203200455068467230) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712333) (lf 138001997414448) (lf 1712333) (lf 1712333)) (node (lf 9224480056519836713138) (lf 14496366680) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253967) (lf 878307491728326696) (lf 253967) (lf 253967)) (node (lf 8781505959233624260750) (lf 9371954890327439704108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348821) (lf 140754334449752) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067201) (lf 1153040265016705092) (lf 17249067201) (lf 17249067201))) (node (node (lf 5838659603) (lf 954875284275494988) (lf 5838659603) (lf 5838659603)) (node (lf 12953559197) (lf 1130485979237498892) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 101164465455116) (lf 17114587351) (lf 17114587351)) (lf 3408175)) (node (node (lf 1302559) (lf 9371810764144247308312) (lf 1302559) (lf 1302559)) (node (lf 1035945575395639430) (lf 137998776467478) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 10066722838) (lf 7986798663) (lf 7986798663)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 734173611149213724) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 8265105202209998159902) (lf 15772000427) (lf 15772000427)) (node (lf 48933972369429) (lf 1130511270958104632) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 747687705076613156) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288440841) (lf 1144021519011135528) (lf 3288440841) (lf 3288440841)) (node (lf 7852204053) (lf 7822338327135587500096) (lf 7852204053) (lf 7852204053)) (node (lf 1777877) (lf 6789032397843495747592) (lf 1777877) (lf 1777877)) (lf 3514795)) (node (node (lf 13745439023113) (lf 1008923970718318627) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114341567) (lf 1130484879860072462) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564909264) (lf 1153002877996924942) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3391803)) (node (node (lf 1400995) (lf 9371657643955939688476) (lf 1400995) (lf 1400995)) (node (lf 630859) (lf 13288128539) (lf 630859) (lf 630859)) (node (lf 7315742763) (lf 11006246948) (lf 7315742763) (lf 7315742763)) (lf 3228003))))) (node (node (node (node (node (lf 286727) (lf 3211625) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 9371702679952213475356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772246155) (lf 14496235547) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 134151425392676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2751668233) (lf 783715955829489692) (lf 2751668233) (lf 2751668233)) (node (lf 26941055131685) (lf 7822194198753371848744) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 1130534360702631992) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 140748494602276) (lf 17114783959) (lf 17114783959))) (node (node (lf 1225023080049508360) (lf 864785690951942188) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1387172460662915092) (lf 8265096213702441074752) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1777817) (lf 6789041405042750504968) (lf 1777817) (lf 1777817)) (lf 3326217)) (node (node (lf 48932092846103) (lf 1144037459110920227) (lf 48932092846103) (lf 48932092846103)) (node (lf 1581121) (lf 747682759824424974) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 9529851918) (lf 843843) (lf 843843)) (lf 3350935))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 783718705347707014) (lf 7896071240443822080028) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724033677) (lf 747687708499165220) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291503) (lf 15838576688) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7453250302387237781643) (lf 774708756708950046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 8265060171711282511912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002017000365523092) (lf 140754334285892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753999134904) (lf 972878680487821360) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1946361877) (lf 954858784151855150) (lf 1946361877) (lf 1946361877)) (node (lf 3825541145) (lf 137998775836694) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 6125057697579801018376) (lf 1728715) (lf 1728715)) (lf 3490077)) (node (node (lf 119309428007061) (lf 7084261376612771282968) (lf 119309428007061) (lf 119309428007061)) (node (lf 565315) (lf 1071941932995690510) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 140747018207246) (lf 1990819) (lf 1990819)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 734172511369134104) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 8264898036627138740254) (lf 26940786647049) (lf 26940786647049)) (node (lf 12322920488879407054918) (lf 137999850209318) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15973843152) (lf 134153572876356) (lf 15973843152) (lf 15973843152))) (node (node (lf 774704907278172292) (lf 1008895937332641822) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91277957943850287122169870) (lf 7896071249239915102252) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441649815) (lf 1071971070926241872) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563509310) (lf 17180721200) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 954848893111279762) (lf 963877535526600768) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1548443) (lf 1130512367248523272) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 828737105206640648) (lf 8523620447) (lf 8523620447)) (lf 3375401)) (node (node (lf 1286173) (lf 9371720692151699734552) (lf 1286173) (lf 1286173)) (node (lf 15369674949) (lf 1130537656821645332) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 135249863294996) (lf 16443547845) (lf 16443547845)) (lf 3424597))) (node (node (node (lf 4765048839) (lf 954846689523949592) (lf 4765048839) (lf 4765048839)) (node (lf 92919873962120) (lf 7822284265248361283614) (lf 92919873962120) (lf 92919873962120)) (node (lf 7718215763) (lf 138003205521456) (lf 7718215763) (lf 7718215763)) (node (lf 958565) (lf 17181638744) (lf 958565) (lf 958565))) (node (node (lf 783713206178758790) (lf 954855485616971816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3288719401) (lf 9371810776238875213870) (lf 3288719401) (lf 3288719401)) (node (lf 1549287205854937112) (lf 138005219033192) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3187075)) (node (node (lf 118208171548823) (lf 1008918479804039244) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362592303) (lf 1130511268005314572) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457315920) (lf 738667307924226060) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326257)) (node (node (lf 86441664369572064459407374) (lf 8265096191712208519192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14027382921) (lf 11007123492) (lf 14027382921) (lf 14027382921)) (node (lf 16577781959) (lf 135249997512726) (lf 16577781959) (lf 16577781959)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3506539) (lf 1106053) (lf 1106053)) (node (lf 774711505958748292) (lf 7822194192156302082076) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 59928820162629) (lf 15838961772) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 101166210285606) (lf 7315497005) (lf 7315497005))) (node (node (lf 11342520455) (lf 878307490923020316) (lf 11342520455) (lf 11342520455)) (node (lf 26941055082509) (lf 7084333443002902364200) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544182333624451366932) (lf 891820488761327684) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1144050111280365782) (lf 936839987327270950) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1543675923) (lf 963864884029186092) (lf 1543675923) (lf 1543675923)) (node (lf 4228177943) (lf 9371954901322555981888) (lf 4228177943) (lf 4228177943)) (node (lf 680011) (lf 675614714117668872) (lf 680011) (lf 680011)) (lf 3457297)) (node (node (lf 48932092846089) (lf 5829873772398985314328) (lf 48932092846089) (lf 48932092846089)) (node (lf 175926223028280) (lf 1130504671069667342) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 118756785979406) (lf 1925349) (lf 1925349)) (lf 3473729))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 8265060165114212745244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 90170356203556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943791) (lf 2097200) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946263557) (lf 878297595452440606) (lf 1946263557) (lf 1946263557)) (node (lf 8707709974640019669132) (lf 9371900844932887904296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 138001997692998) (lf 52232775721031) (lf 52232775721031)) (node (lf 140753864687800) (lf 972885277557686320) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1946329093) (lf 1008913530592428078) (lf 1946329093) (lf 1946329093)) (node (lf 106115288604825) (lf 138005084799003) (lf 106115288604825) (lf 106115288604825)) (node (lf 1663131) (lf 747672308155727880) (lf 1663131) (lf 1663131)) (lf 3440927)) (node (node (lf 7969822186296669536392) (lf 8264852997332330070040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1614019) (lf 1130485979774369812) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1153052356020912142) (lf 7852597349) (lf 7852597349)) (lf 3440973))) (node (node (node (lf 11074183301) (lf 878288798956634136) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 7527046288075924013086) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879004368910) (lf 140748628738075) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7986896979) (lf 13288407110) (lf 7986896979) (lf 7986896979))) (node (node (lf 7527046286980775231620) (lf 1144001175226966046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458746023) (lf 8265060173910305767468) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798002144061571270) (lf 140754334384208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099734106302) (lf 7305793459875714990136) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1237015) (lf 1008913531800387648) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 1130533257969762312) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 140746616012808) (lf 6376054815) (lf 6376054815)) (lf 3375405)) (node (node (lf 103914386137229) (lf 7895990173451506008088) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412670172895966150788) (lf 1130494776001740822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 747678908983590932) (lf 1892455) (lf 1892455)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 1008889885857439768) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 7822338308443889827870) (lf 1400875) (lf 1400875)) (node (lf 16309199059) (lf 138004547862576) (lf 16309199059) (lf 16309199059)) (node (lf 134706416615636) (lf 134156257230956) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 95668115988614) (lf 963877533915988008) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362477613) (lf 9371864819434403758126) (lf 4362477613) (lf 4362477613)) (node (lf 14564384981) (lf 140754334613612) (lf 14564384981) (lf 14564384981)) (lf 3285391)) (node (node (lf 711652314142883974) (lf 963886881576763476) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 516127) (lf 1130522263121756172) (lf 516127) (lf 516127)) (node (lf 193520556769360) (lf 7674674273965792755724) (lf 193520556769360) (lf 193520556769360)) (lf 3506485)) (node (node (lf 999903581552459918) (lf 9371954879332323426328) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14564237449) (lf 393243) (lf 14564237449) (lf 14564237449)) (node (lf 197919140266084) (lf 828744798566744086) (lf 197919140266084) (lf 197919140266084)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 7084333436405832597532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124497688531386436) (lf 16375513115) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676941) (lf 135251071254566) (lf 15906676941) (lf 15906676941))) (node (node (lf 11342651529) (lf 1008895937198424092) (lf 11342651529) (lf 11342651529)) (node (lf 11068262641749675245580) (lf 8264925063722461151272) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 119311307415701) (lf 972885282054144068) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249001689) (lf 1153022670817132582) (lf 17249001689) (lf 17249001689))) (node (node (lf 12013707411) (lf 1008913530458210348) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759832100886) (lf 9371909871923351961676) (lf 1396180759832100886) (lf 1396180759832100886)) (node (lf 1810643) (lf 101164197019656) (lf 1810643) (lf 1810643)) (lf 3195157)) (node (node (lf 10330573028832560971784) (lf 7526974227183351070744) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 141300197728441) (lf 1130512367651176462) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 17181032462) (lf 1925351) (lf 1925351)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 9371900838335818137628) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 1130504672680280102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452463) (lf 118759604551736) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5167751181) (lf 878307491057238046) (lf 5167751181) (lf 5167751181)) (node (lf 26941189349391) (lf 7084333445201925619756) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426781003847) (lf 1130537660177088582) (lf 65426781003847) (lf 65426781003847)) (node (lf 25502318700) (lf 1062968266563715120) (lf 25502318700) (lf 25502318700))) (node (node (lf 117108257235091) (lf 918841539252813888) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565532782744) (lf 1130484879457419272) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101304989) (lf 1153012773199069192) (lf 15101304989) (lf 15101304989)) (lf 3178789)) (node (node (lf 237595) (lf 8264898033328603856920) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 85222083657748) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 101165002326036) (lf 7315693637) (lf 7315693637)) (lf 3359055))) (node (node (node (lf 1006706695) (lf 878296495538143256) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999369) (lf 9371720695450234617886) (lf 57728185999369) (lf 57728185999369)) (node (lf 794705) (lf 107762541953072) (lf 794705) (lf 794705)) (node (lf 16577880275) (lf 13959495760) (lf 16577880275) (lf 16577880275))) (node (node (lf 122891) (lf 783718705078321192) (lf 122891) (lf 122891)) (node (lf 1071952929991475342) (lf 9371900847131911159852) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061472918) (lf 1130537661385048152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105599) (lf 1153035866970128452) (lf 2105599) (lf 2105599))) (node (node (lf 47830836387863) (lf 1144021520621748288) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056347) (lf 140754333794312) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 82472767504396) (lf 15101321431) (lf 15101321431)) (lf 3506477)) (node (node (lf 990895282651873428) (lf 7822284261949826400280) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15503909063) (lf 1130512368188047382) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 140747420860436) (lf 7047274535) (lf 7047274535)) (lf 3211609))) (node (node (node (lf 11208417415) (lf 1144003925751349272) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 7896161313535881281566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929188018558074372242) (lf 138005219033136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896983) (lf 17181868148) (lf 7986896983) (lf 7986896983))) (node (node (lf 3288457225) (lf 1144006672784883747) (lf 3288457225) (lf 3288457225)) (node (lf 133052920774802) (lf 8265105211006091182126) (lf 133052920774802) (lf 133052920774802)) (node (lf 14564384921) (lf 140753863868443) (lf 14564384921) (lf 14564384921)) (lf 3416479)) (node (node (lf 963857191877664902) (lf 1008922877850550356) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523341855) (lf 1130537656284774412) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764496) (lf 1153035863212032012) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473719)) (node (node (lf 352291) (lf 7526983236581629083676) (lf 352291) (lf 352291)) (node (lf 118760544960648) (lf 13153894427) (lf 118760544960648) (lf 118760544960648)) (node (lf 197919140266024) (lf 7305793441184017317910) (lf 197919140266024) (lf 197919140266024)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3277175) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 8264925057125391384604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531337228) (lf 16846340214) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1957999) (lf 13288128560) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 1144021518205829148) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 7896071247040891846696) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406084) (lf 1130534361507938372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248985273) (lf 1153052357631524902) (lf 17248985273) (lf 17248985273))) (node (node (lf 7748434236364146507923) (lf 864786796906020910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466985) (lf 9371954912317672259668) (lf 466985) (lf 466985)) (node (lf 1827027) (lf 9127657480) (lf 1827027) (lf 1827027)) (lf 3375389)) (node (node (lf 101715094462601) (lf 9371648634557661675544) (lf 101715094462601) (lf 101715094462601)) (node (lf 140750441922748) (lf 1130522263255973902) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 747675610448707598) (lf 1990891) (lf 1990891)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 6346436652957855711262) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449747471) (lf 936839992360697894) (lf 7449747471) (lf 7449747471)) (node (lf 17248936145) (lf 17181376568) (lf 17248936145) (lf 17248936145))) (node (node (lf 95118293049477) (lf 954870333990141982) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060943) (lf 8264925065921484406828) (lf 61026184060943) (lf 61026184060943)) (node (lf 103366625961301253300994070) (lf 140754334302278) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089087) (lf 129749620686896) (lf 2089087) (lf 2089087))) (node (node (lf 117108257235077) (lf 954870336271843392) (lf 117108257235077) (lf 117108257235077)) (node (lf 172627486654490) (lf 1130494775062216712) (lf 172627486654490) (lf 172627486654490)) (node (lf 1008927826794610844) (lf 74773770403848) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3162407)) (node (node (lf 1286299) (lf 7527046284777389129752) (lf 1286299) (lf 1286299)) (node (lf 11953940561512599404548) (lf 1130517865612050452) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 118757188632596) (lf 6778560549) (lf 6778560549)) (lf 3539279))) (node (node (node (lf 1543626759) (lf 864774695835664408) (lf 1543626759) (lf 1543626759)) (node (lf 92919941079177) (lf 7895990176750040891422) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101206733) (lf 114359611818032) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 129756868477016) (lf 2007157) (lf 2007157))) (node (node (lf 385039) (lf 918826693899681832) (lf 385039) (lf 385039)) (node (lf 26941189365801) (lf 7527136368864564609070) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106603545) (lf 138004547862632) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105569) (lf 1153035867104346182) (lf 2105569) (lf 2105569))) (node (node (lf 5838725143) (lf 963882476215304259) (lf 5838725143) (lf 5838725143)) (node (lf 12684992669) (lf 9395462156) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 114358605185036) (lf 14967038111) (lf 14967038111)) (lf 3440943)) (node (node (lf 10551816850382935736334) (lf 7822338305145354944536) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 14027382981) (lf 1130533258909286422) (lf 14027382981) (lf 14027382981)) (node (lf 6912794663) (lf 101165136543766) (lf 6912794663) (lf 6912794663)) (lf 3391835))) (node (node (node (lf 1122313) (lf 711654507528044572) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 9371909846634584522782) (lf 11745452171) (lf 11745452171)) (node (lf 64327135158341) (lf 1130517868027969592) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798732086116386390102) (lf 8781397866791225835556) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5435924489) (lf 783720904101576748) (lf 5435924489) (lf 5435924489)) (node (lf 7852040213) (lf 7896125303430559924288) (lf 7852040213) (lf 7852040213)) (node (lf 14564368537) (lf 1152998479547695112) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 31337759301653) (lf 1008923970718318659) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819226783) (lf 698140415144149006) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214430691536) (lf 82472901722126) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3440955)) (node (node (lf 1466531) (lf 7084306414808068325404) (lf 1466531) (lf 1466531)) (node (lf 7181279307) (lf 13288824902) (lf 7181279307) (lf 7181279307)) (node (lf 13355938164705535279146) (lf 101166076067876) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3260771))))))
set_option maxRecDepth 524288 in
private def p30490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0a814c7a72047408c2f750278b5a17d2812c5e10d1e167c31c50238fd2202a810cfb31009407e15e821e89af0e9c2dd84850781135626a851f09ad4076278901b88da134a406c487078117c63c3880d0be140662ee84bb07a9405e7fc805d202b202c04487058fd21c12809c0411fcd404631c86d70da1403e009800f02dd3f1e0fa8241043e3f1c044500d8d0e05ca805c1b90a8e0ddc3638eff03c53d4e03d8f52a013059c2af84d2a00f04f429d84a2a00b010404c8019019505de0bb8db7031638da0bbc189031e36fa0b9c177003605ca801ce771c160bfc6e4500183f2012c1074fff822a050a7f8c4610a063fc27fec0b71f2e183c14c8ffb90621d5640d87548eb31e543ac4ff98baa17d27fbc271058d3fd62e582169fe7027c063422f86fe08ba7f8c6df0af93c3e78782c6840f07cc01b8295040d3fbe08a81489fdb0cc47f5c6e107413fa604f80ea9fcf027c0654fe59e520d6432c82f69fc704e47eb4fe183f617a41174fdf86f23da2157c0eb04f6027c1574fdd86620e822bfc345069a0e7a2bec57f0a2a15f23c2c33f0f2a1e127edc317107b20f43bac8230ee93f661d785c7079e14ec24e8eec9faf14ec77641d9837e07621ccc33107313f5604f80c89fa707140df80c88cbb11bc32e4fd1813e03a27e7c1fd04f600aa197c32f02853f361bc83989f970ea403383d49f9307ec2f285a89f8f1cfc3804fc5904e1c0a7e1c5f31f83087c7dfc73f10093ef600d802101d13eee13c82d29f7312347dbc82f0f8f208c3e34fb58b521acc32b853090570d9c1c646f790561bdc3f6856a877f0e9c1df4fb3904a1e827d8cfb11f66384c1198e049f67092411f8dfa9f6337f471282391c193ebe0f982068ca71acc3294fad874e16c41df46538ca614c27d5c5b10be9051608a81449f530ff420c4fa782ce157c0f840d18ac20e0c36940cd819a00440684fa588b204227a0cf410ad53e8e29c83c308613e860dc836f02aa078a7cfc1b906e603840f24f9d88ba192a7cdc37d0d621a0436c86d09f330d9c1c84f978c1e1aea7b3c5431eb715b47a0c3910dd71fcc3fa879083db07040f641cb86fa1b4a0a6c1b70ad612240e54147828e004c0a643a383f201142e4826304290e861d1834107411ba600686eb0dd1020e03c80829e7b15b438ec6c9093720dc3f543dd90461c72004c00900023d02041c3b1099a179c1ee408187021b52002c05d01fa001470f40078b66081a002c0fd00b2377400280fd00b6015c02a8d871c1a38a41688f5e800b03f407f8e21076203f4041808100b6017402a8e0d03f617ac1f283dd1c4a388c25583df1c3a001c7ad80051bfa10546da8e27009e171410a8f3d1ecd125624a849b0a613e562e885f69f2714e421a47d9904a2012377c6ef0fb2139a7c8c11502e91b5635886d49e7b17ac1d880fd0106015c02a8d8705a20f747148e2507ca13347168f3d082a001c7138dfd04ba19043564f8f875e07e4029802a9f1b11b42984f8b9f0e17d27c4c279054d2e9e5d48ba70a613e1e39c880682671fa43ce4005890e001400081328e73209c39c473d822e0d6238bc1150deb013c0a440078ba216c400380011eb617d405b880d040e0ef637a873c814f0714053413389ce0ef43eb8827016a1c5c0994f4189ce3d041e04f8590321f62764c5d10ba63b227c1c5e30bd60b527c0cf3717153dbe104802a8dff1cd42b686ff0fed1cae7b7872a9eff187c16c4f7d85960d627bdc449107f1bec39847bb907e1eea79ec5d31e793de6358822f0bca17a436a4f778bd208b27bac1fb045d3dce08a816e9ee30d7c0eb47b78f6e3dbe41c87ea9edb050409c802a9ed704dc09f802a9ed309e416c4f679c3e3d7c70641d78a76075a7b2c53909413d8e1d883dc9ec30ec42f583dc9e9306fc7a44f5f83f617ac1174f5d86ba0e7a7adc5d11e793d662838ee69e8f06fc7a34f5790721eda40ac81d10293d5641387989ea717ac11647cb90721f2a7a8c7210fd91bee37d87ba8ea320b43a84f4f9e0a1fb27a6cf4b09891f4e3fa87d28df31be43e74f4b8fa61fd43bc4f498a7a3d1e1ae81d89e8b1e743f4873a9e870d6c79343bd801200041de84e71e831e6441387d69df314f477c4f3f8eda208c39146cf8d621b3a79ec009000216c41df8f3b8bea3ce63cc8827100d3cde0e081c501d13cd63b68823105d3cce13c82d49e633bdc4194f2f815218247934f2d906e20a2795c0c103b13ca60fe81ff06b13c9e13c82ac9e4b0d9418b4f239e260e3a790c6fb0e1e042278fc78b0e4320b43904f1d9e260e32388c79102121bf637e87109e371e2c3b5c82d0ed53c661d983b50a613c5e23284c09e2b048432f84a29e273c143c54f118292075239fc8250e7d03be06d8d8681db03b400c80ee8ff3210c1c687938dfe1e4a3b1c6ff0ec51b9e37387f90b153c3e78586c8907f206c41f4f0d858e3c2e41f876190361d823adc8390eb53c2608a802a83df07040f74f0788da128a782c82d10553c0e3c48f0190721caa77fc8410e671fd43994837907220da77ec58b100a20943fc4efb906e20e43c44ef9837e03141af81d89def1bf43934ef5836e02cc0e68ef382123bc6390882d0e193bbe2a2856c83af06fc09e81d69ddb06fc0eb4eeb836e072a774c1b90a920da40f14ee7812e06ca1c9c36507253b9630383530a61) (ReplayFast.packedGroup 6 0xf54143830f02ba1c54374840101393c260388f08a1eb177c10f5099822e0bda2bdc073213105e6038857b02f143ce0028088a1e30b1c7e2c7610e29203601890591f8a20322ddc48b0b7543be01a9016a1db202c2f950eb8df61e0240dc073103543a62eb85f4a1cf175c7d5474f8ef61d3c14c50a58b7e4292872c55f03dd438e32a82f6a1c301dc81d50df809e4312864c5b3219118162e58053079d0a0e3028282a1bb00d404450db8e0a406286cc5b107820efc23290d788361ec43c050d58b7a432280fc5db203d434e2df83bea1a3100c30350cf80e24272866c487216d3cee79d83bea19701a404f909ca19300dc1478faea18f1f1c3e050c58b920852861c51509a5430624383c0a17f00fc2d98f3b078142f612490b6a1773cb436450b98bae404a85bc5bf1f5e3d141e04f8b9f16001a85ac5cb042942ce1a682aca163172c10947a5a0ae12cc377c6ef0f4942be035819f013142b6022820ea15716cc7c550a989320522809c03f0b6617cc4038f550e720efc7d7840b050a404a853c5b30be9429601f83c108f20522416c5d71059428e2eb8245043d10e602d824520b110ce21985190871428684e909f804205d284ec5df00ce1cfc815821ea137186c323509985a217947ba481b85a2206a41cc839103d425e4038f5508aa3eb2841c5b12105415e0329056a12b15ac849c74d0fd90a0614085a8a12312741e7508f86f60e7a846c49f0291422e2078fac89d340bc25884e8a11316b481450878e423baa842c5ad0bdd420e3ce881ea1031dfc38f507f86f20e7283ec5e31ec520b64168822a0f7201c2fb50318706408e2b081eea04320147fc5019901617da7e3c5af0be9207e01c881e8b7716ec1e04fc182b60f527dfc5b10f413ea61ae8eec9f2b40842fb44e98f4a3e142744f798a7a0752795c4a10bf3149c21845f78bf216042fb4f25900a17ba788c56103e13b9620280a68e871bc43a148399e723eaa416cfbf1f5520967d585b1007a201c7aa83c09047018415d85d7043d207e2088fac903b1abc32886ac9037179411548198b623fe2407c05b1f8d200e0df8f108f43175c3d048018b5a3f023ffc5d71f291ff62eb90228feb07ec7bc47f38d6a3b923f4c05b20611f9e1d49018800f07cc00347e588a63ea20efc1b903bd07960dc81e48fc714f479541cd836e07320e4c1b703910eee1d383ba8f2b0c7479241e78372079a0f1c1b903c507860dc81e087ab0ea41ea421f83ea087a39ac7950e691ca63ca87288e271e54389477d8fea1df23dec7f50fe51ece3fa87bc8f0f1fd43d946ed8f0e1bb2379c7870de51d9e3c387668e0f1e1c383446b8fd211aa378c7e90de11f6e3f487da8f4f1fa43d3409d903602723d8c81b0f611d2640d87488e1f206c387476d90461db23a6c82d0e991c264168708822720b408947ad905a1eb23bfc8390efd1dc641c87708e9720643a547e19032207a13bc81d04ed1b9641286e48bff203c2ff458b9006162a3efc8010b151f763ff858a8f871ff42c545138fce144a3e0c7e10a251e063f185128eff1f74289477d8fca144a3a6c7df0a2511ae3e1846a8e971f04235433f8efe0cfa38ac781067d1c263be833e84ef1d2c13b46ed8e9a09da089c71502250276384809c801b1bb400646e58dca0032378c6f100191bce379800ca08b06fc822422f83f608ba7fac1f91fe91976359865c840f16e41034fa783823e9a83cc5531f3d072e35881ca823f070c08f428383fa0a0a366c6b10d991b4635886d08da71ac4369422b83f608aa114c1fb045110261d9840883a706fc0e941d5837e07520edc1bf03b5085e0fc8216842b07e410a421183f20842109c1f90425089e0fd8226879f0ebc1e746078d6a181a17bc1ff05ed11de1da8476841f07e410741eb838207aa0f8c1c103e107a60e081e8a0ef01dc7bb40d18d6203427afc07b1ebd41d60b0802aa0e7194434742b18b621e747e142ab85560d14158507180de3d8a7e1c03d10191f660a18021018d1e8611f8fc28f0717543d087d91ff11c9e393833f0fea1e0a837c26120db01b4116c1fb0bca08b2835c06d04c23dda7e0c2530be51e861d487a107aa12ac0ba4f95847e07d47ca82bd1f81408e11f85f69f8707d415e8fc28f3b408c3ce506982ea008407550678b5e17ba040c55d0101419601e8fab1e72203279ec5471e791f3e28987cf0981418e04c801101d541860fd85e904513dde0fd8f76a0bf1fb43e2c82d0f8920361d385b11019417678f838aa0af0ea482b4f6180f63d821e0c3a70781416e03b8fe0a0b300c40c58088a0af12cc1ea501f83ea407a82ac5130f9f1f3c41187e0a0a70284298505180ea3d8a827c5b1209b17442f9504b8b5e3fe2824cf391ff1209e29c84a29027209c40946db852616dc20a90428af7008407845598db615642bd477b90721dec19f504786fa1b741cf503183ea08f48184f5383f63d4a254c0430131129625285170951411629d81d4a08717ec30850418b361674015502b856603aa215d02b0f4d108621584210a611e66413879909ad40fe34085a8a07b017481747fb904e1fec2c5503b83f608b281cc3a7006a0f027c8c19b1f2140de390872ca06b0a041ac4fc59f8a1e62819c03509ad40c615d821ea05f0ea42ee84b107a940b640285f28e8b0e0c2b081ec8be317c43a2502b8fd2)) (q (ReplayFast.packedGroup 6 0x1243818c29081603c47aa8fad020630ba381c04b0092003c5c5828501e21ce40038be681e303c40e181c10e061e8c04480f702f62ffc2ea83d509563cdc0b88b7b02fa2dfa078c1c50382017402d8057187603c45ca4c29837e03320dac1b518b52fae205842d1f5a315a39dcb8b181e0a14152800718511cde0df81c517d506d602e8c0f037e07145f58b8b181e06fc0e281b50192031c205842d050a0a9462b8fad18521e7c1dec3bd000d06d62ea80a9171606d40df804d0096475462b8c29185a033414280070e6e1cec7d9813307aa0efc1fe854b08aa4362616c04d18ae17545c58c0f0852317c84b8faa902f2d846078c2d18b631c402e8817005a323a40bcc7123b2205a647c5d501522e2c60781b5037e01340258c57185210ec62f8429019a0a1400387370e763ecc0998c8e985b303c29785250a3a14ac07b8103185a32a45d38cc723b2003c79b4ca98baa2e2c60781bf195230bc7e980cd005a01340258285185616cc7c54ca98baa01740548b8b036a00d48278807100a3d547d98c8f87aa110c22090d8985b2e2c60781bf196632a421491d923fe0334016804b191e0a14616904f1f0e001a649cc2f1fa531161528e00985f10a42168c9297d700b401a803318ae30a421682a5019d1fa62ef87e8974318f46074b8b981e08c45f58c45185e309c8f7807b04622fac6178c2723de31140398b8b04aa2e846568445087a338431e8cc297172fac6228231185e309c8f7807318b62e2c222843d18e231ae31e8c5e985f30bc635824f185130be12a8247185d2fae5f58b3a984f012c613504183320262613c5c5054a084a5f5c231184e48045f58093208240ea8ecc4291fa515de2818576984f309c007804123dd309e9018c2704620262613c06d184e31ac8ec8c32a40708c42e28213054a47bc900c06d17d547fe02684271fa547f61a98347037e071406480cd00960aa28fdc1c3038a07ec03d802aa3f313f41fc51f78aaa07928fac5ad048a17ca8f9cf03071d2fae5f58bf0988b47cc6198255188947ce11e824518d547c63bd87ea97071a1c2674b61a3de2fc45b080f501fa2e0c0348b3aa3df2fc45b080f51e6e2e0a8f6c41100720a3c2df91eb9f5e3d141df50aba15643228f4c5d51071479e11f883897d72fac11f8c0aa3cb013c8c551e38956476a8f0c05707ca2e72864c2492191477e0288ffea3bb3e1c8e951db80ba0f528ecc2391851475e1d783b107ed47562d885b318ae014c61451d38ba617d28e8c241031e0222820c1c3038a410240bcc5b0876317a103c817040d473e79b8b7aa39b10541df48178e761c1487942d1838a0704078c2d101e11b6e36d881702660efa8e5c369071d309e8e58249047e309a8e5cc2f046631128e4c3e304cd471e1248f8aa05f055c0f046ef89621bbc81751c5827a0cda8e1c0b90399470630986170b5146fe2e185c1093d46f679186baa3771a241eb8633044617b28dcc36506260e3c8dbc7750f1946d635a86030a6146ce29d80a5013e14c41a481d8a36305ac0b6802aa35f151c0db874ca35b09fc16c51ab875e0ecc21751a985da021c0864f0f84e2037c78751a78a86151c58651a58abe059c0f551a388921bec3e851a18abe059c0f64f0f85c60dd43158f0ea33f46447a8856aa33b115c2a2919ba3223d442b651998e261fda8cbc3d707e54656293852109a5464e395856aa32302cc0e6518f8a8e1524536518d88ca137c2484fa59f4a45628c5c5c9042d462634386aca30f0e0416dc6870aba1b4216bc2db069a0b5a8c2c13d2089460e88d8f96a30311943bf51798c6a45e28bfc13d094145f60b481b0a2f71e4c289517987021b4a8bbc62b058d1efe13787bea2eb1b7c2bc4f0d8c563c3436551738152074a8b8c27105c63ff28b7c13508ea047a8aec33322b945b60398226a29b4534417516b86ee155436451698eda0c0a8b3c2c70ec6112a8b2c28706013dfe0698f7e8423171410851638e121dcc1894f359e6a0c0a8b0c45f0a6a15628afc35d1fad45761ae839ca2b70dc436351598c1e1af28abc7930f694556334910ea2a71724355515187fa106a8a7c509092145363e38490a297186430a85a8a293197c35c514786d61b1a8a2c3291055450e33486b8a2830ff43bf44358a4210d289fcf1d0d7144f61c6913b9e261aea7a5cf4b062d44e62518527086920f618b883d0d8d443e88786b8a26f1dd439742298bca08a289ac63507020b5403982d8a26711c408f4e91846e3a423e4c7290f91079e2a981e6a2630a9c2e28214a25f182435d512d86b6440a895c46d09a144a610d8314a24f1b84890512587fa112a891c0730055448619983a0a23f1d843bb511d8dc20e7a88dc8330f7a159a0f3c0e103cd20fe41f844aa2330ddc36391179dfe079288ac55107fa4432889c62b0d9144460938eeaa21f3cd4182510d8d921eec225510b869a0aa2884c0a90391441e3be8840a20b1f1c246510386f20e7a880c1b90ef543fe33d86c6a1f743ec20c50fd8262072227dc4fb0a6615e23dfc21905a91d8e3b187be8e2b1c540c850fb8f621c923e9c7d3108143e633886c6a1ef1e1c41950a98b9208427d2c8310f62106a38ac7210e351c06027820e8dd31bec2244401816e036c17181e51f4a0c3e387873082bb04540ce8049215102760f983a90e061c0439c8fb31f5e) (ReplayFast.packedGroup 6 0x154487c526d9e62073221ac515086949ae35a827d06b148162aa9204a4d3187c3235267a436042a932c829106a498e61490f4a0eb059483a5221818a4882930d2431dd5367610d8d9ca4bf1b5c6cb50238706034c8114f219e421cc292ec1090dfa1d5a899c1612265496e32f84f189e211b4803525984de0aa292bd24f1dd5495627a81b0a45f039491752539f2e43de87b9150a4a303b46c3524f9e621ae2926c45d0c36190a925c0d3102d492622e909aa48f07bc04f92008f671ecc3c852458aa63e82911c725016a488a921cf1f072149067818390a47f0f0c21951518c1e454291ec48b104948ee1b3836914c148e68d881eca46f101490047f58fea01cc81152359e0241e2919c351068a0d4c140523193d6057c4d7522f81c600aa916c5070d5502063438080a4570c8c47a522989fa1aba84bc5390786425c24f4d9b8436366a913d1911e621aea912c83124471ec489152218a7a076a906c6352419487e11080e505ad011e838800f008e3d8c1fc521d85e20bbc545521b8dfa1e4290ac2d5242a0b626c1cd851b0608e46c852139dda484c0ec42819e520a041ac521985d20bbc55f521780e63dda90ac0732075484e02480caa423076477680491fcd483e78f83929ffb0bbc7fe520d8dae1922905c0ff1ab548261c08f68a40f0ebc1d883f2a40b036c0f252038a76076a900c1ed03de47fe03880eaa3f71b5c71751f59e060e2a834c56107062e540f681ef0d0e01c483451eb85e20ba454b51e180d2205a8eccd1523aa3832838c3fb20e20fca8eac06d044d474e1e1842ea3a303742a981e4a39f0f0c8d9c4ff0949468e2b083830da93e661748f98a2ff037c22a810a987f14ec61f5151816e448e22a9150a02f183c80b51198dae42da87fc1210cbe424627e90909e470d9479150f58f260e3a879c6b90242197c25250d989fe45fa869c3c70b9943362a781e4a1830d7c06282aca17b034c0f750b78c6a19127fecf971ffa20d419c87930721181e13e8606a1631cd45c850a586ca0e3a851c15f0a9e078a84bc527085d42461e184a4a07f0d941c8502f8cc21fea80bc0b705313fd63c387569f1f0b1c3ad87889f17056c0ca4f879e2219127c0c65f0d793d1613c82a89e6f02dc8d44f118c5e18cc2d4440186e61002787c5d723e936960df91b29b3f016c8e84207806e081a684c03f217908be03d822e9a0b17448424d038b5e474a670c45322a1331e2a88f0e9987153c8174cb38aaa4462656c02f21e532a612190e6992700fc85b4c8f807a4302235c3ad08d51d2e1d6874a822706ec08946ed83ee1bb213bc1f704ed30ce2aa8c32985b0dc46164c71807e434a411c06721e916ee01e85ba8fcf08fc411406580ca1f9a3f1c1bf0fc531ae1ae81d6836b17140da452f8b8e14ba632c0532161317e0298ff498b70dec8d04c57870218dc1118f32988b41748e14c3f9dda076404f8f6c987705040ed4c3386ee1b1a617c1291dd530b62a690fe98570bbc1c54c298aaa3c0441b81e3061a1b1a607c5470ad5302e11186331e65072e36e81ca97ff05547744bf18a8615aa5f5c63517cf1b5c0684b6d96de2db42984bb786820aa25d9c1e5061e042a5d3c54f02ae078a5d0c4e10add2e762b58b9989361b1a5cac56107061b425c8c3fd0a252e2e16a82d9013e448a5c3c0731fc12e1605a81cc96ff0e0431a86ce96f71a1481f4b3b8706158406886d10c6240fa40bc3831e2106d602581b4901b00d42d890170baa16c47fc8035100e20147aa8fb30782137c8ed422f8bd63d8c2af822f03d91cee2a58465234612fa39bc0330b66405a381c05b214517c62d8879d2065170e7aa90a48a5f0144848452580d604540cc81748a3b14742928255048a366a292cda5047a367a28ecd031a0a08fc68444298be2087a078c5bf007e47aa02bc0571676303c5b0804101e10ef64038739038b00fc2df8fae81e306fc0e280c7019f186c064405798162d8460781bf038a03c42e18057005a00d40198c2f077a033c1ef8c4480af170c5b080570a3a10a45b080f10b86015c28e83b10a5e47ec02685248a5f2d8407885c300ae14740e181c50a4a3e3c1ef8e01198e317c61f85b305a1149679b8c5701ee2e4228ecc0f185e003c7e940578b8603c45b08c0f00ae003c03a91d90e6d015e2e18057085314745d08f37085114766358c0e80af015c2d885c301e22d845c5851d1866317c02d852500922edc40683e518c914968ec8c0e8a3b3cdc07b8b870a3a0b4602d87a080af170c07883b116c201ec8fd804917e203dc8e7805700f62e2c07b851d0a5e174440588250e0a121c09680891e6e149202bc3b123f6012c024807b05a21c0c02b873798be10a607b8b9880af2e2c60781bf08520f9406682850e6e015c07b880d18c91cde5c290cd17391c0e5db80f716f514be827851c8a4b015c8f08b988a3b14bc292851d0a563cdc5d345c38b86003c08180f91f01170e2e18b610e06303c0df81c50206031c39d8f4517d51c0e7e98b608b872d8460781030e6d0ef661585c5036b0a9410b40f196c201fc6078817036a03c40168035006600c41de84510b8610b45fc45c3837e071406782a518562ecc2e183cf092e0fe21decc93181d03c65c58c0f037e07140788103019247640638703050a0a943cf83bd1c011c0e2058fad185d03c66078b8b001e))) (q (q (ReplayFast.packedGroup 6 0x1d7428687089f8b0b1c6298fc4a7a3182415553cf8242129a9c7c1b7271d3cfe79f9110a79b049c9af9110a79701240a1539186fa1b649c8465b8cb611d417b53c98e3e4f1e780937aa6770ddc99d532786d64c9a7edc371263a19ec0ad8fda9adb357471a81011c3533fe67f8d431ada03fc75950738d5a41cc35753c390861b2267fd3c30202040c67f53c5890e34229e1cd7701fa35328dcc31d23714f0635982f506b14efe010801301914ef601080c89eff3c0441b8f7ea77719a4096910ea7730c84180531d8a9a4c727c0c6091f014ede77586b902424e2a9dac12d14694ece9b293b19e62450a9d7c32b1e3e44429d6c209012209b29d5cf311709210e41d884327534dbc87a53a783f207ec13253a587fa115422553a382624d6a9d0c0eb03e14e7e02080c8a73b0d6c1cc539b82b64dfa9ccc4ef20354e5e1bd916986b60e7a619c31118651d0e1d487428e231c441c941af8a0206ba19fd169067d462e132918b04d54e5606e8cc2a7273cfc0e4539186620e6a9c7c76d067d1d0e033874310454e3636c86d0a717197c7835389a6de386a9c3c6dd1fb94e163048644a7070dbc3b88f010626077c10c80d305a54e0636e83a0a5f34be439147d980921f62166c4a308e211bc17b40a3859a028a8c5c04523154dfe1b8867b1fb630b29bec6dd24dd4dee1bb91d0a6f317149ba53778cd619729bac04504290b2613c8f2f10761cb47bf42c585920ce416253738ce21ab291fc45d247d4dc699885271f451aa632f86a8a6df1c847828eeb05fa1ae29b6c795236e0e2a9b5c1211e0d4da617f86b8a6cf19b4357536582623baa8aac13122a94d8e3c590a49e5f1c847828f2e9eff0ddc7bf53618086050a851c36f21453cbe0e68f2f0d7542d602990b4a6bf1c8c3b68300a26f057c2a78317226e078a9aec76d0e5d4d6e79f8304a6b3004c00d8098a6af19b42d44ef19de207329aac2ad05524d4e02590c4a6a3008c00a80c8a69f0ed41d7849e81f303e468a534d85b20b540398fd0a697009400b80c6a69315541bb81e298530ddc61451f786ee47da9a3c539086e149c253533d8c3e4cf29a2c50707f54c6698c8c2aa6870e2c98cd3190f114d060b98ddea67f182499ec45d0c8d4cee1c78f0325594a6694c89db064e2a8269bc2431a6d3b9613f80bd1dc94ce61db841ca66f056c0aa8a7ca66b187c06982d6861f0c3c0ef533389da11b4998c3c31ec94cbe9298b00a65b0bb4550532b96024ca687b9158a64f4a04364532583fa07ec16a5323a26e0c4a88bd16b06ee155488b532184460b5a98fc50707f14c7633d86caa06b1ad481a531b88da13b429c83c3093d4c667809310a62f20dc98b861f22d54c5e1b781b91e0247dc069877b04de0b6298ac4510c8d4c4e116807705a54c461b791d0845b0b6411682d29f1b14e47c6530f9a3e344c11c8d10a61b1584985c383248d4c2600780eaa60f170c403428380220262051c0a305054c163e984bca60711d429853018e5e4be61ee819292c7258c4b3802aa433486497c8ae49e1b154478652ff81523d2214dc0b70c1e0a6a0c8c72f07ba064297ec26504da01b47ba52fb8f0e106a97cc2e905c62b2297bc36b07214bd6038816e9e0f13bc78352f380d20262978c55f03e1143e2a58f570f96112c28784c0a5df3c4c1c852ed85c609c48bbc37501be45da975c37b03dd4b7629c842e9ff745647fd9016a49f493c8c84ef18e524b72082c0b3020934c61be8ef09a4f34c4693824d1a694ba6294851b09414ad622a8e909e3f3c7c1c74e9181be0422742d2cf00824ad2694cd291d0a3a4469f4d299a5209141278e78a21b154488652e781b649428f5d1eb15420b9c572510ba2160e6a694cd29047234ba1cec37b0739089e00c8226a5cb148405d80a6a5c709dc006527986ee155493c916aa5c313dc26a51e180d6478295ec0a925794b7e78092aca5bb20d435e40cf819e0a9a96dc1ed00e207ba96cc099259e010c0e952d790524b5641b8c2ca5a7047c28f81eca5a338346c382c31c513fa67f481e8a59f010404c52cda5962d0c1298b4ca5972d0462a825718d94b261a882aca58f0d4415352c5810e086c68952c3a01e01ac04c4ef18db20e72082c1cd1de20412960c54f06ee30b40af92788e2b1c5477552bf8ee21c7a831c06920c53c2e1ba862b0aa24a9478586caa57b3bdc0e652bb8452418436752b98f8a1c6a836c2d920da0b4a95bc06d20754ad600c80c89fc309b4132806d1fc14ace05f82a69e2f137c78b52a58c564a92958c155062d4abe1b583910f1220dc88952ad8aaa3e82955c4130d753c963738f24a553003c11352a7a0c23d7c113807709a94a9606f82c8a5471aec950c835253f1e4c94ec36525370c941c751398a7244e294cc325064626da3fac56107061fd294bc561172a07b4338814f062d4a562a886c6a52713dc0b381aca523141c357528f8c360aaa59dc0d10c5a2cea946c0dd1e41490e9218b84a51740dc5c252898c360aa2943c61f0ce2468a889c55122254a16034807103554a0e1bf82790c6a44d48d18f771e654a0687a8842a4ff05a41ec84d4a4fb1e2478091d0a4f70da48e852799dfe078a93bc5170a4e10da93ac37f1f4d49ce39082ef0f160e42938c279070218d45bf92150bd23cca937c63501a149961b592649eff45ac7bf91f6a1f3) (ReplayFast.packedGroup 6 0xacca4f44c78462097c2fb88071eaa52a42e785d7098e30f2a54d4a317e61acc35894ab0a4a4234a5485e7099a1a3aa54cfb304621cfc80f821f05661acc35894a90d1e178460a54a98d6a1ac425583d5295d423613194a88a4b097c5f644c784be0ec402286b50d66146c29481f9293a16a461c85c9189a16ec5da852503320454263908ca95752ac04194aca95f527c65a54ad84be30040338beca957097c13194a917d9454e13183e907621ad435981f90bc6454c2d454a997ea0c2c60f54a78bc618e2a52c1991fdd528e1188805294317dc606549f8bc218e2a4ec6b50d6607e41d785cb0b51526e2da8485081e0eeaa4cc2b30c71525e675904f193930f62ea85d7187952566218c670fce2e7aa49c5b10b5e3282a48c23f00ce10a27d7c2911f5d0186030823f057610a2a47d02920ad52361ae81d28bf314e42fc84a68853175c2144dfba61e093c1228dfaa9170d6c797548981ba115ca1b538d86fa4e32980c1551f420c849805015806a095c2ea90151f55521e5418e2ea0ab41542624fcb8bbe3f2a36dc41500721b6aa42c4dd17e1520e299849ea9030484252547f84060cb4741547d8a4e146424f54618a8e51828c6c539093d442e1ad910aa0bf150c8c6905f0ad148e61bd9238a8f705541b78d26a8f30ccc3709290a06f3bac81b81e2a8ef151c1b5856d0fd61fb43fb88371e0a1e4c8a386b9071e19c432f831b0d5551d61bf8561206207b40b0922ea8e70e04367514da28619a48a65133866a4a4286cc53b21b11cde1278736905b08fc41650cd86de43321cec35d0739444e09b913286a70dd4889434786a6015c304834705590276033809c8f07019c3c150bf8bae42fa850c07121412e2e9928b8aa8e315ec13353c183864f0238ec5470e3a15aa82dd05b0d5551be6168a6c9e3f3c7c0e64e8fa06e3baa69dcd3b046e3a3aa36c5470a92150c53f4f319e623e5a5d3c369174d51ae5c28a14a8d3006400780c69a5734ac2b654678bd616a2a0bc5490e3e1c8478087ed03ca03ec2b64cfba82e33ec68080fd1aa139ee1bb8f3c81f303e473d8d0102063632a32c5471eb5518e2938519094551865cc856ca8bf0b8c565545d85d20bbc560545b8dd60e4a699c233048e34caa2ac1f928a951661228c34a5970dac79e425184a24b2a966cd151c4a09147064251a59a094412a8c82a8af151c2b6545583fa0aa2a29c5c50c3951463048056a89f513c50582e91411513e17782e3142d51365b780fd1695512e51580b51605512651b84e3133d511ea2389d709c22c12a23c4e309ba2762a22c36b25dd33f667e8d3902023512a1ec8d305de236a5cec5471739482ea1e920aa88714f42175441a0b6133aa1fc0b513e1464e30486469d2b3a2448f82e312093a2617782e911fd39f6529860f14e1168e2ca85a30c3939ee07c80f701f6346a6a3d1bf0c3934b618d838e99f703dc07a8cfa9a571cac0f140f99b0e03e47104d278a92464c0f1424b849634b46958239049e349a696c24b04ae090c6934d2b9a56091473d424b9a5a351c11a824b1a4d351e74a82371a8d34b67448e7d048234b2a1ed43d1abe03f468d543d8202040c67d520b9c42482c68a543b82ce13d42684a8585c62b8a541ca83150950e67808fa09c2b0afc15d8e14951f3c4c1c94a85951e0b9c1718a84951f2adc1768a8ea5df4bbc35c54378a920da4a1ac56d0e560792a19c23f104544a61b69128a863116457f4dd3a85e34f40c48dd29be337c469e817d1ba52a0e17782e905e22a0aa17cea71a72062c6e8542da4ce0e4a4ddc2e905de26eaa15c5430979427e00c909e9f4b183c7d25429937a3e5c4ea53578cd64d5aa13c36b06d22a026f5c21b1bd550962808f6b03654f463908f05039a1aec05493d09e5b3cb435d53e18cbe4f82a11d0010e02074a958c36f2561508629d81d8a66f502c1ac40e781ce4bd2918d33724613f960518fe4a83f0c7c18e8aa0a5670824959541d8a761282a0dc0bf0276074aa0cc38305b605d29b6c36526d90a0e034828301d1505e6ad8d1501e6361a984c011261150560cf81eca827004400780e8a823085400d859105ed503e022809881cf008400d80e6a81b3ef417b513786de0c7c89b540b8236502632c82f6a80f0dbc89b53e38aa2037c9f1540584062a82a01c1b7037227eaa00c5c10cdd3b363348ecca7e714f409d93f28ff31fe461653ff863a450c789882aa7fb057c9bf53fb82d201a40d852398abe48e29fcc62b1fb548861af9220a70705549c142c986b60de41644c3b8a760d7c05f8c3aa63b0dc498e520586ea48129dac12727694fde2af901a83230dc42aa81550322078a161c2c31d254fd6090820106014fc632f84db27e14fce06081d48fe746d43f953f18ce21a929f5c68327d54fbe32f86a4a7db1a0c344914aa7d71a248e05237856a0c4a7dac5e71f6914862909236a7d304b48c652b18e5e1dd495853e784e21c22847c35d211d430630d90c0a5630c8495853e58cd229e29f1c62b27494bf62c685c525f94f860908304a7bf0c8418253dd86ca42948db8314a5174a2c8e85369a6d23baa9edc20b05554db618e936ca7b3082c13252598ef6080492c53d7866a09aa9eac127028636d29d1d3a326c94f4e011801d01cd4e66010801b01d54e463439398862f0c8418b450d86b64e42163c2c722ce)) (q (ReplayFast.packedGroup 6 0x1fac3bf81bb837606f43724189984a17741858b2d0d820fc422883a9006219042ba81891f56201c2d880310d622c8c5a786c30d3a2d4a0c4c5dd1f5620147d988071eaa16c41d4805d202a476c1ff81890ce618843fd88f10cd2417a596cb2d0c7e3052596c03119ea31441f8881b18f62d5c07b8bac8ffb31f43fe8ca69003094c62c47fd9936326459685dd08a20ea401886b10c8218fc2ba8c9d18b2327c2d6880104a6201c4028fb307e22d148ed84b90d861a7465046c38bf619343fd81f711ee23c436187fc96bb011464c85b10bba146c29483a3093e335c2f78807100a3d547d985bb00ca2f04a528bda967b013c10a47fda3e2159a3ccccf121be2f123a1cca719ba40cc67c42a5806214b428d8431184e10ba112c1f50e85087e01883550692083c10a85c50559060e3d48c3482f33d4c61c4031967a0a940188225043e05e411881f90f5217142e4820b041a1e6202cc059030643723cccc0d006a14b428d879901fa03dc3fe842f16d63f9c5cd47fd87ca306401a85f7100e3d547d6903308162dbc7f38b9e8f3331d463083e50bee319c3cc88068a4b3ce42dd42a597f600c6018817903f21ff2112c21f006205e40fc82250b921ea40818c5c844b087c0bc823103f208941528b3d0bd61ea4a4e85ab044617cc4038f55165e149259ec03118012cbe01a908a854b00c40bc81f9054a1ff62e587a918010a9610f82a50b8a16060818c6e854b1604112821f006205e411886b503f21ea465b8c911f8e00d441c880716d23d547d6840b054a32c23d4c6b50d660ec4a334581806205e435a86b303f232bc66f83b10bd61ea2112c21f00621ad435981f90b9e52741128581195e337c1d887a98b8a16a22c0c21f0b9e527411285d3020600c435a852d06ae148c28d81f918ba31dc63783b10b8a3ed2112c231044a14960818c58844b160401a840f077e3d5440385f70447040c636421f843e2cf2018c21f00622cf20cec4c91791057630580030ff500c660682310bee14940bc815d293a17a411282230d6a1acc2e583af1f9208c45f985d5100a3ecc8ed84ab10161c140ce8031207a307a0cec43b182900c602e8b2f00621ff407b87a918120fac0ce8bbe8ffb1ff40328cdb07d63332597c08902f606240c180f70f521ff65ed83eb17b11ea684f817501d604545be452582f20574a4e85e90d6a1acc2e583af1f9209741188c87191617dc4028fb3207a10ec64083eb18fd05760bc825d04621ff40ae8c7d0f5232220aec7fd0baa08c40ae8035101a2f5c597852503122d725ebc2310f512d7640c8807100a3d547d983ff1f5a476c232849107fa152c86347a98b921acc337847910323ce41ff415d8ffa32840ae817b031e06240c18c99177a2f5424c871682bb31642ea82310f5205748ed47a98f521e9c383880b195a20045b381b51939057625587fd194205e402e823116ba2f545e48ca5207a32645eb8b670bee202c3828089006205745de4bd7a1b632b25e4c6b30d622ea62f4868e96bb12cc0328c990d2632923fecbfb04621ff433483fe8ffb16bc824417997da087c0bc8b3c8bff182c1dd417982f21cfca5143ff8b6240e2152c2a50c3905e6606823117e605e41ff85ff0ff90ffe01a843882f330340bc8b5d0bfe0ffc60c45ff80b608c4606817917e603f4402901f0fce1c0c1598c9f17262d9c04f85ff06222f540388b97213a32425cbc6b50d62529a2ffcc9f0d6a1ac4a4f8ca487ff30340bc8b5d100e3d54a4985d703ea0e9c81c902f046230340bc8bf316ba00d408188071eaa016c7d680fd0e060ad480f860b07fe4bec2ff4b5da92608c487444398b621acc2e4866f08f20f0479c90e882f32fcc02d8231203e2e5c0bc8103199105e660682310bee30341188c3d0fce2e5ca4e85e117521c0c15990db17920c4407e88051f663f2c21c84ab181a30f45ae817916b22f5ca4a4b5d97b62f5c5ae4179843e148c1a78179248e482a5ebc1b519cd2f260818ccc975352742f1810319552e5e118805b203e30343f3949d0e060acc2eb908d100a03f45d485e30bc22f245cb8cbb16d20c4404f91ff17ad2f26a4e8231181a175c3f3805b203e4234402880b0e0a03f45d485e11f6630f410f843907d61f9c66d944d173e0c4404f90cf17b510e67e584ab0bae415c21c903d17ca2f245d580711f212ea67d98ba916ea0fac1ef809f19aa32d484e905700e22f82846c2312941409635a8355069e1ac41698ba30c7210f42f18cae99cf1a8c3254b29837606f459481f50de130f610f826a97bb175c02d880510163ecc38283d502b64372411ccd11eaa40ca292c5b121dd131e34484ce843f087c29284c7195d149610f823129461cfc12f8c4718da3ecc358806710463f2c80f82b3211a12ac8128ce2898f097c131821f0762320c623830917ba1ad429683570a46146c0fc84c707ce14941858fb519cd14962e28646898f020c8a9421fa9463ecc39f826304621ad43588bf30bee201c7aa84c70a4a175c61e821f0d66148c358852917a62f6c1858be529522f5c26880670d1e407c2f08be0a9531ad429683570a46146c0fc83b10bce3ed4a4e85c50b922f545ef8be329360f9c5ec4c3d987a2f4ca54830b17c952a635883e917ae019c4118fcb203e0acc255902517c130f62eb86b50d62087e03183090622087c80f8c871916) (ReplayFast.packedGroup 6 0x6260c4864118920f9c15e8703169d06265f682bd0e060f9c5ab415d8d4219ca032c6b528a50026004815d00ca33140c48031184e318412a8b49008a087a0c4c0090c8e0194004815d031233142d885d50062318412a8253047e2d2463f8c4120d6179466690e1037a2f62032c525006215d40328c2716e210f434e8b5880cb14940ae800907a200c40328c6d087a2e8c40d8c47047a08ec5a6821319050196292815d0d3a10f42ea8031174a1a5c5c685e504aa094c59a8b8f20d643845d58b812112019234ec15d00120f44018881b0d3a30d412a8253167e084c61b469d82ba00241e88031048a08fc1218b4118aa084e0348213281d15d60c4869d0aea31b234ec69d031214940ae80090062192c21e83d10aea2e8c40d8c4707e608ec3518c828d3b0624292863b0aea33a234bcba3171a08fc5c44525831200c421d852519d6309c5ba8ce30aeb175484145258c12002432341898312326a109c1a907e506260048c9502ba00c421d843d193e2e4c40d857482bb2fec0ae8189007a048400482a50062146c29482130b92129c29285d50d2e48f46654697a1163ce440c4525998a3394207848b1549084e0ae85b70c12062401e8009042617542f98825100e121c2458f550c96422c660869d1995084e0ae85b70c12062401e8009054a0f4401886b506aa1acc1a48cc5081e23841df83f50f2e1e6c022881504260a148218ce31f920ab481290cb188d05760c4800902ba33142ea8825090e122c6608ccb0d3a333a0d3ccd3184e2db20aec15d0312002415284fd034e149434b8cdf0d8300c46138b708d2f00c42088aa509163392292c189034e47a440c85250bfd069e34e8ce923d233bc0188c2716f1062601881a721be14a428d818909fa127a2ffc03119da309c5bb44af8c163bf20d2c039239906260d3800907a20fcc1fa81a5009e00c40c4415d801205721dccbc3184e2d6a0d3c009054a2efc0d3800907a200c410a804507e9069e018851b0a5217142e48bc3178e129c2078669154905761e883f2801300c4359815d09b600242e490df0ce5002660685d5001205741e89493034e17d44028fb320ae2f5465084db00620fdc02283b9177a42bc17e8c7c834f057426d85290a36127c60685d500120f4401884af07ee01140d385ff209620148328fb320ae42bc5d745ff8baa1a5a257cc0d0012057440685d5095e12142438b53178e0ee47d58be3100a3ecc82b44af981a524c0ae84db0a52146c24f85d500120f4401888e307ee011425783b9042a17142ff8697a0ca2f1a2ffc5d50752412c3318807100a41943738f550bfe2f0a257c6b1155e175426d83d10a4614a42688aab096212cc25784ad17c62c9c7e388070d5e3d541dd83fd0e9a20ec8a386e1153900260ae84db07a200241fb4673a5d219ba25bcb4f04aa31ba004c0310012437c1d18c0d096e19cc5dd8253177112de00483a3096e3032339c15d181a17541584009801230321dcc06b00620664a07400982ba136c294851b093e011401885d529260024650867320ae2f8c8578009077119ce3d18f55191e2f1c0d383b9877232220d3c031034d0026a4985d502ba523c00486730d2e30dc1298c348d2f090c11f8c548ce719cc5e7823f17a119ce0228031215d15d661c823f18b100260ae85d5006201b40048575090a12245de92b70b1a2cf22bac04500621a5c3d2400982ba524c2ba806d008a00c433990af17ca2f5424280090d2f05ec04c400989620024377467382ba136ca4986ab0aeb17540ae803120d641dc2ba905717a6094c5e845758baa40a225bc80118f90c2e0c387a482bb30241f8830b04a212dc18585750cbe1a9c60685af02ba1a5c3398c8c8d2f12dc1f88b568ce717542fa88051f66201c7aa880b194e017438283a900b219cc01a8b27033a2ca225bc3f10aea30342d7830b02ba1a5c5988ca5191612dc5aa88190d27201c402880b1eaa3ecc3828672896f12dc64545ab9eae4f8a2bac15d0aea16ac60c46738baa00d481c805923b60efc232854b07fa1f3a2d5c15d0d26307a2baccdb19ae1a4466e44b784a62fca1dcc25318e90c2e0ae8c1f0d360f4466885d5193233442d880310a3614a41fb83a3093e335c0d3830b1781069e02281a303134d640a4415d87a206240ae8cd116ba0fda0aec1890bba0ea401886a107e20ee425b8b4d16a616c42f78807100a3d547d985bb00ca2cdc59c8b3d034e1c5c23c815c896f06241dc85dd006212dc59e81a70b5630342f78807100a3d547d9903900ca11e438b8bcc896f06241dc84b70d4633a225cc013001e05d225bc03500ba1a8418d85dd0b6217bc403880510163d547d9870520720efc03291db07fa12e425b857521ba19cc2dd8b250efe1c640c94673825a2f1a2bac2550aea16ec63a457584aa2ee21dcc6a3194d0c2e3ce85ba82bb16c4018858d0b8a43840ae8b5319da313481c8f391e1d05762d8864d0bde201c7aa83ff07820eec0ae8b4e837b40a40324189981230343fe818907e209420c4c5b10bba11441d480310d623eac40388051eaa3ecc0c48b2b07e22d0c01a91db1f5a12e425b83fd0efe1fac2b481bd0ce63234320863f0aea321464388f10bf61fea0dec461156906262ee8fab100a11441d480310d62062447b845d08c213cc27e8aa9156a2acc55783b907fa151425b83d30ad2)))) (q (q (q (ReplayFast.packedGroup 6 0x30bc09487230f8e123a2bcc53309b617242bc85da8b9314cc26d85c90bb71fb42dd45c988a20ebc39081cd01523c1435d8609086614cc2f58487985e141c43242b18a66121c22893b30b920ac42ed87ed1e0a1aec1d78721039a02a430484330bd713f44ae45db89b616ea2e4c53308a213e42c0895c856325dc4b38539056116ee2a2856a8b0b0dac1c745818a6a0ac22bcc7211e0a4aac0e645758e423c148798eea8a671144903452588b222ea28dc439093d121e208840f04a110fe3908f051dd6122c35c42d1875e0ed429982d1087312841dcc65f0242495a168c3af076a520a158c3b3075e46ac2188609054b02a4128d26d0d7508ee1d78e4a84471174903421f8b621a4a109c5d3056106f609681271401069e7d98fc0834b0d74881419d8ab615e20c4c5b70349060e0c18de1096a39420c1c4b30962379a0bcc1791b7212146e241798912121c723407b887a3652032c03f078100c625590a08013002401890b480b311448c940098012114402c807f047601942f5807b1ec613cc1fd406580ca08ec02c8009044616b40bc8c591872016c12887a105662e5c64f41798012019402c8223165e3d544038f0f17d9019603280590b020022032c17904760ec402c800908a20a9401886b303f2309c2e2806522961ea42f1818308222dc45ba8b6516c616c4168418383f208ec2e287a900b2326c0d38c591872016c3ff41798476002422882a500620d541a781f9030632740d385c50c3e1ea462c817905aa30e415e8a90830701640c18cdf0d8203f4636418380b200d403f823b001211441fd85b11f5a1e7c7aa8707100e05e40c1904d0379060e2d88179030643a4624418382f208ec02c81f90f5217246768d031ce21a6c0ce821f190905e60bc823b00b207e46368c6f048a17140c1417984760ec402c800908a20a9435981f904aa08f466f8c4700ca17ac8a540598476002401881f900b206240bc8b4f168a309c2e281bd16661ea45a085d123ce2cfa0bcc179034e30440dec3b1001200c435a86b303f2309c2e287a90b52173c2f18b7518e6479c62541a787621ad435981f9193a327c2e285e30b5105e6004803102f232746138b67020231620bcc5d1001200c42d883e90bde201c7aa881f034e3f0c0bc85ff21be0ee20d3c0310a5a148c28d8529034d05e62e880090b6217bc4038f55103e01bc02283b108a20a9401881f909ae00040bc8c270b8a1ea45b28fbf16c505e61a4851b16e605e421f8ba483130164004803119be309c5b8810118d9016602c8c0d17f600c47a98009081e16b430483b108a20a9401886b50d66146c29481f90c8e178c2d485c9031230d462683e91886127ca4d848502ba1e6c5528585102a192c370861105d62bf20c4c5d7031208fc63a815d07d2319a0aec15d293506262eb85e30b5a1ad435885f3100e3d548458001293210a202cc059001200c45a68b51168a16b40c49085100e3d5484580011ea62cfc5a0823f08520acc5cb4189969a175c2e98b3f16aa01ec7bb4179813e3f5404c802b026a3bb20aecf55100e421202cc6090c3e4c54004c009180a01640ae8213195d057602c8009195e01640bc8c9b006a3014018815d1ea6320c6368ce3188e176c15e880f07ca063c668415d980a01640c48c6d02f2338c64d815d037a3394623805b203e1d041f28822831331b411e81bd188d05e602c8c050c7e33a202ccc050312002435a86b10b5a05e402c8c91193e0f9c2f18b450c720acc12881bd187101660bc8c0500b210e225bc06b208110e60048c0107ce2d4431f8b5680b305e46028059001232d431f8cbe80b305e460281890b5a00c402c815d087233c47a98c4b0bae17c41f28cd484a3091412844398d6a1ac42f18639056606f421c825528b110e65f6825180b610a202ccc0507ca01fc0bc8c050062094425b85d70ba614947aa85f710161c1421c8c811886336c02c907717b5149603f825120f512de03f8251031212dc7aa8807204d12de03f8251076206242d686b50d6607e42f9880b0e0a10e466a85e30b52172431f8742887300d48198fc3096e367c21c8c1882f305e45f94439806207e42e490df087112de0188c7d190232247e190df1775057601886b30b92437c0ae4179980a08ec1f38c05047617440c485ad006212dc5a282550be6201439f8179057a1c0a25bcc05047617440c485ad00621b6c25b8b3326a62d4c3ce80310a4a135c00087a11ea62cfa292c3e5169512de2d686db0ba218240188255209e201c7aa84b726a630642f883e5181112de018835506920ab48548b770b761c045ad44398f522ed21abcf05228508ee0048c008313002401881891962171411d9375168d08ee0188c2716d203f462e41898062062466f8c2716e231b407e821387ce2d320c4c3b10d6a1acc0fc81890bc616a42e2863f19dd06260fc818904261ea42e283e7096d084e5f9823f17d906260c48212843f01645ef421383f2327464f8c590b8a1ea461c87ff00b60f9c5a24189876200c435a852d06ae148c28d81f90312525c8278c270b8a2dd43d48fb50072312c67984391a0633c20c4c3b100621ad429683570a46146c0fc818918de309c2e28b650f523ed401c8c350c820f9421c86a48313201c7aa8031031233ac6138b7500720f9466a8fc309ae1e620c4c8050e7e06240dec0311ea5) (ReplayFast.packedGroup 6 0x5c7f6821511ea1b9c44d801f0e8231ac38c88748e83164c2d289770cde19a470347198132021c688442f8a0210ba21cc50708711b9e7f581c70052005c373833302851b9e7f5831b0dce24bc360859b003e1c64180833111ea08ac10d8dcd0492373a38ccfeb0dce24bc2c980170ede3bdc19882150e320db4137938e8e331c641ad86c122120a9a38ccfeb0dce0cc42c98017042e245c497859b003e23d4115870784060b7e16f821b1cf11bbe31a82d88dcf1b840e386c10b2600a400b912d0742245c10b83330662050c47a820305da372a360c6c1044621d437786e68d831b0444d46ef824213f436146e7825a25da361c3af076a5072360c223024e21d235ac3832341088e28382228d432fac34ec38324011a5e78e91428ccb151422991828a4b3d442b7447f9a4a08dc70c4223885e088c1d783b508fe4364158888e88ff0ec42178223075e0fdc23f85930b4a24fc33786690a4a4a4223fc42f0ce6088c4a783b1075e0ed4158888f21b224fc8a188330f7a1b5c1f9895708a2515a111c47f0b26005c21c8215066619cc1d885a5075e51e437083f30446197c337845112ce31ac1fe889b016a3bc47d286092216245a23fc333270211fa299d3a51eae1c7a23fc47f0cc2151c299856d0fda3c1435c865f28f11986158889e88ff164c2d283b5075e43643379478886f14f40628436885f10bc23f4525834605e4731447f88720ac423f84af110513e61ab87ec885f11fc27c842f075e0ed421c90d9095e23bc4748543228612067a7848089f319cc21c88f5095f0ca4852447f8ce60ebc1da878b1e0a11fc25790d9228625da257c47f0f221ef43c58f05085e0ed435c865f200e12042a1914312dd1206299856c88ff1e443de842f056219cc1d883af113622542a1856d08a20fca21fc5410a8e15242a1843e885f13e415883af076a11fc217889f0872436447e897b064611ea23fc2b10ce60ebc1da889b08724364915897708f742941ab878a885f0c742a3836507620ecc1d783b5214a46f43c487910c123c0441b87bd228e15b43388451099e402426a8515029e10bc7748524882f11642b6440d8a8e451a1d2c0d3020d04a6339894f0252223c29e893708b214ec49f8515075e15141fe83a508f6074420b85691b7e390c603840d0fd5105e339894f0762007c1d783b5004a138c26e817910c2251ca1d84cf116e03a434880dd1b2d0e96339894f0252223c29d893f0a2a0ec41da83a509c613744308947287613e426884cf116e255c0a7867120150e96094888f0a7614f449b8673129e15141fe893f108a15a43f687ad0f8a3c1423f83a5082a1af21d2c3b1074a0ebc76c8417091a3b4c2ea860d0c16119c792447f8ce6253c094888f0a8a15a43f687ad0fd614f449b83fd0a7624fc42283b1074a0ebc332866108fe3b6420b8ed30baa12bc2f7447f88fe301c3bf447b875e2d7c1d8847b00fe0fda23dc129111e14f449b83fd0ce6253c2a284590a7624fc24081070e161c34387877f0f5a1fc420c847b0ad1120628a80d301be03744918481116d04a63398129129d1a4e00f80171fa647ba339c6df08c215f22ffc66f0d5d17c61bd90e48bd70de47dd45b98b723eba2e4c291038916061bf91a08af31454776457586b6411a28dc029002e0ebc1da851b029115c60aa815b1185146e24f853b0285142e1ad907e89f315742b844ad89ee4022241c54906de34aa240c37f03dd116e21d8e7285a33cc48e142b182520b4415893b312ed1036240877e85634ecc00b81c7004a116c06482d10562257405a84611abd0b4620684f905a110362418129081a263415881c7076200a400f8017075e009428a853909fa258c2ba8b85016a20ec386872907ee20d403f86b9020e197c1a980dd094a24bc465814303320dfc0f6448389fa120a206c4fd0252120c28a840d0ae22602241c3af076a146a206c483081a04a42564483875e0ed47b283b9090512b60e381b7076200a400f8017004a258c06486d7170a02d41fe871f1af235d4256877e881b04a42a0850b05a215444c6840d0ae30ec41da8b828a1704a427684f9081b152c4c0412985623bbc094840d075e1fb43908f05039a1aec054860908ba10ca094c1290a161fb43908f05039a105435d450b85623bba21fc3b1076a230c5c188d0881b0ac421f856d0a82103221fc129075e1fb421f857112b910361d883b50ade15b426d85430a8e25845c1896a8477142c2b64129856208ec014801f002e0ebc012840d025215c43f68eef12c60ff45c280b521f504a62068129056208ec4bb895d0a8a15ce2b684878fda1c845c244838a724d3a21cc3b1075e025c1fb440d88ba1602094c58108ba11e421c82b10476071c0db83af0a7e04a42a2856d0fd61fb43908f051dd6073435c86bb090612243bf840d090e326464b8f188873160415881b707660ebc28a8541025215b43f587ed0e423c1477581cd0d721aec0548609086e10e424184890efe103424383b1075e3b7476984410c7e3b6a21cc3b3075e15041588515025215b43f68f050d76182439081cd015210dc2b880b512b904a6158823b075e0ed409493b312ee10e49a7457189fa15d211dc57904760ebc2b8857317f62fe478c4581856215e61d78e4088b7116c2c042b18a660ac42bc812989b613cc281850709fa260443a897708ca)) (q (ReplayFast.packedGroup 6 0xc1e00b8895004a16ec3f5883712ae0c1c1d9cc2d128d0c1e01280170b761fb478287ad0fd63c044ab82b1111e0ecc1d788a5060e242435d8f970c1224dc22e9442860f06fc78c801706be0c1c49b86610ffa02a42c948a5802e157c9bd88b6912b2254012887b11371e7c2dd4895981e22461b588838fee1e4c434c31d071d214e2b787eb106e0d4a3e4c87b09c625ea371d0870fd9166e1bf8f688053034c01445938c123382161cda705863b2a10bc3791e6500a670a92d0802f449c3708fdd0dc2005c1d0401f82aa120a00bc01f002e02642cd86e100523dd43718217004a164c10a847f0636007c00b809910a623f49cd88ef09e6475a014d12d005116862a384168053168443485930c3a00a43e4447f88fe382a434c45d10d121d6370839c90db0df4367486980521b8432448658dee1aea42dc4570ad91b6e2db86da90471b8484747ff86ea18ac06f910c8f931b8432246e38dc61f223fec3550ff91f2623080290c911b0e7008d331a751a4e232812d229919ce1238233049234d2330c01f23de3c641a4835500120a9a2d2c5050ce500a6014851b9fe2085a014c457108a00a2218c6e103490fd68fa8ba68053009401489570a360ac444f835d086225ac349863b0b42166c31c837924a624743ce82790ffe0d62014c029004a10c44b585a507620ebc1f983f509b619842b787f70f260bc447e8097253a21ea330c0250862114c4b545a588b2388228dc025086225ac2298e5b0053088c22880250c3e00a428d8451004a187c9658661065642943c587911e0a1ef435c91430ade197c4bd84db0931146e965887a80531144012861f005221ec2a3851b06e21b2228dc3af1076210478287bd22861ae42b388690cbe136c28d84a4805300a426d863f08a2009430f85a10b3616944ab863922060d7433045a58a8e15b43f587ed106e3c1436286b9076b19c49f74029856218fc22880250c3e00a400b85a5076a050c36189570a8e159c3f587ed106e3c1436286b90ce2197c27e86a48d8718fc0128822876b11441da8825113d0ed622883af076a14ec36184a709de197c7d491a722361ae22d2c63f08a2009430f85930052005c2d2866f0292216c448893f211e1f2242dc12d0cd2376242bc5252221208e2d0859b034a18e2218c457081600942d0859b07620ecc1d788570a7a1174a2184310c763b5c76f8eb31dc617542d888231c02309c1188f3b006a353412f86391d320acca484857804a1984427c457108b187c412c3711e7903c614880f0904716c401f82491e75203e9d890fc9003136c90347ff8052169417b47fd80120aa23e4c97b1cf622fa3cec00906aa0d24154476f9e4207922b8c34b0459126629d934e887f2e9c78191ca82e30df40b8422b86ca3d9a0b8c6d922b90096111822b0052007c01284990ede05c4074843f0f3a1f244278571115e037c3e7c2e91b0d15c636b8b7f0d360c942b88dde8f931dbc012801f01d21264014817102be03746bf479d8ede009400f80e9093200a40b8886d118603742b88d7e887f1b5c24c876f240e10fc3e4845d0f391f2642788c309c2399a3d4d0930ad11e8e3d887f089331b5c24c479fa53e1fda3cec22b0f3a114c3cf94370ada034c07087ed10b63c1431a92091f2e215a3cfc453045615b43f58f0117fd1e761b4896110ca1e6e27081571a4d1e5e1c086ee89b31bac1c7444b8a8a105a21cc61f089510de3f58f01214508ae2cd801f004a10dc26c80e90f2e10e4452879b045622bc3ccc2e701be366a21cc01f004a03a406e801f0f361b741be9169208e361c1ae8799269610e23cdc6dd0c6a2dfc7bb82d68f330bb41738900887310e446a479789b21514012801f01d210dc45b845711ba1e5c49186350b36007c81d82d68f2f0374173907906e63c045d987eb00fe475c26d85688873220c46c80b301be0b8c6a94437a70e00a400f8025087221843b788b701d2037421b81711afe055c4a3476f8dae00a400f80250ac22fac1c194192741136601284d88e83037c9d247198ad23d4488846e786664e02360c35d208d0c9e193820327991a8688894390e3d13662b086a08923080c1758e82883f4d943e48490842f088c10b88f510ea021c00f801701321b9c4a782f106521b0420f838b0f1a0f740cb84db23ad126616d8383086d085e373894f0d820ebc1da8217083e088c43a832b07161e2c390876b1dd6226c24c853b09fa127c32f830489331b042c98029002e16944bb866f029219a46ea4437876200a400f83b50aba1a1c0b784d8883f0d9c1b58369125e26345f588ca860f0ecc1d7861b086d085e10b828504621b9c4a786c10052005c111871908f20c1c24c814305d21d0420f892e89330ebc6498db8883f197c1008479050a08c41d88029003e005c1d7802506be3be429d81d91e8a258c77680a90c12126435e883119261ec41f98451083d0c1e11187190dce253c43a832b0d821d0432f83070eda1d0e41786b88e830ebc3a084fd09491d0627e851a8e331b042c98029002e16944bb866f029210be3348dc4842f1b9c4a7891705de005c2c982170d8236d46fe842f1c360ebc70e85bf0762387c1188029002e0cd471293071ff110be373894f0b26169419582fb10ea38ac217866e8dcf3fb4373912711ea166c00f801710ea02640438d15046640ec68946e78b26) (ReplayFast.packedGroup 6 0x25ce34f93a6922701940138015028636d40fc82ff1bf90a3e390911080cb08c40fd801d004e07e47f8828f274e244c7178e0d1c5637f434c85bd1c5a3894681880700ca387418891c91bba1e0c70f4913a74e0c6c177891312331e148524293852635641488d5a91ff0d945a9428fa74e16542d3866f08f200540fc80230d3e23fc065828e91ff11e411883c303f607e47058e191cda42fc725428fa08a12747058d651cda38bc725828f1a1123ae2a48fa0919b47dc99a916a918f05542a98b3090e3225c4c4894f10e1229e1cb84fd078651f243bc4e30ad51e163c887078f7a19820decb690f0a06f41bc837d06f60d8c3838919114e23fc46981b90aaa086c35c88c7105220dc3bd82b90d911c1e5b481bd06f20df443b89310e0e23e243bcb690f0a06f41bc887711ae080c18f8f350d7121de3838876918f07ec3708e9290ef2da40de837b114206e447581bc8e0f07ec0fc87068f0b231c0de837906fa0d8c37088cd037215243c28919126209c4384872d22423e8443b48558a923e7a3c2c8cd0dc206f43c2912106f20dec00e802702de2164428c1551bd11e1646388cd0a921b840de837b06c6007401388510d8e45ac890816f03f61e1474983111be51e160dc81fb03f20af415c8e811bda1e140aa883510aa0a4435d42bf8c3e0b0c15f82bd1b41214646686e110821ccc41d81b9037a0d8c9f38850919b1b8446381bd06f20df41bd836303f607e445388cd1156151c138897310521aec31586c910764f9c618829118f125ce41b877b0d9231e415e8c4e91d70d8c9f3883b06a5231e7f881bd06f20dec1b18913118e24ac33489730dc209c40dc877b0e3e4f9c3b988eb112e31ac438815506420c4c10d8fdd11e523ae888912110e12146956912110a90e5e22e91d2837b06f41a4911c837b06f47f583970662005400e8098872f3fac88e8397224106f60de86e1223a0e841ae8331224223ac42888d291d707ec0fc823690a3009c00a814303f2220442881271b6a0a446d946738ce634a20dec0571e5206f42d1c1f903f63ec20dec35d16d2234c4408015004e07e47f888f3224e050c42881bd024e13f46da8db31b8636fc14785a309c23bc429c938b11d52da619893a691cb07f40ff835b28aa51441ac442f86621aba0dec5950b4e19bc47281bd085d033e067945496cf21742ca8015004e169c337814916ce24ea14cc831106a1d543c9829906720e325b3c12d085d08de6fd930f1c2608dc7024b658e423c149b793691bfd2d7e18e8b5e96c70cd49d34b5596aa40c25afd3d126c52d76230864896b74d6c7754b598cf60c5a5abc36906d623325aac01d00462fac0754b53a2863c4c94d4b3f9e02491225dc669167d060e0c18e4d1cca12ec6f1483d851e2212134c4cf09a219c40a7883c849707ec0fc824b04d222025a8c55d27212d3e190831d10b92d2e74482bb123d221642a8127110903be46b93d301de22825a4c1271aa92d1e1b49318968b0b8c07742958c6a0b52149c295052637f25a1c31d280d2cfe18e93a28dab18d436a4b3b91de40c259cc0b7016a285259bc0190459194e32983f2966b0b6499288ee8033006400780c896674be47754b31a3e6078a597c0b51e3d2cb61b482e924823e7a299c53317092cae91a871e9653474422b928c964f0ba4748469d8ac21a7231bc6850c6e51ca592c3fd08aa1c3c3d886fb020e1064224807f076e0f441fb4b23a6f62aae3958660955307bc96d88e0952311d40b584d2931b1a3434585a8930313845f8497ba2760e424bbc0b324e6073237bc6f7228525be3908f05276d25ae25191df093d259e3158f3c92c70ba49574961a43604324aec2ef25ed255e2ae86cc929f0dac9d749478e423c147758f150d7124fe1b58b9c883f04c420f42a38f8e1cba14fc29f05460d6249bc093011a00aa00bc09f0092005a497c1ef06820762491c2ef241e464248ec279176e3cca329c6010bc616a224ac653092a19ba00bc0171e11245e00b94749213005c91c4901802e509247ec01726ad23de00b907491eb005c9f548f1802e4fb2477c017245d0a0600b828091d3005c91948e3802e2cea470c017187d237600b8b8a91b3005c5bd48d5802e452a468c0171e21232e00b8f869187005c8d848bf802e3daa45dc017238122de00b8f6c915f005c7e748a5802e3f222d4c0170b5100ae00b802a913f157434386cc90cb151c43245c3822a066402185c2912b1e4c447c31d214921ee5fa82fb18312186192933a89d3017427448018ba641923fec0dd14951f260048be88b6f16dc01f8291238d01967aa866900c9198622b8eee887f0cac21f4593802e0ab4154809f1edd146e6ef8d1702fa36da24cd447160e2c2c26f89da89032b5c27189c687674b341d88d1f047a384a1d8c255047e344a175c32905d60e4a1d7c3531dfe41e2183c2f107250ac61b592630fed088e17783908253115c7ad40178446005a012d2d50fd5005e28d82b10252136c00b8307004a0ebc44f43078252136c183849909010ebe1d883af07660fca240c129004a1f2400b84db10020ece2289476860f197c09484db004a0c1c43d854709021ae2183c01725421ae200bc12909b60ac400b8861111e138c012893f12ae12642a3865f0d7220cc3de885a8253005c44a80250b761fac41b8307025213cc00b83b312ad))) (q (q (ReplayFast.packedGroup 6 0x1fa471e830b01fa358a185ce510baa01fc4168de7115639941fc8427061611e430248ab87d60272416c03b002e03dc6ca47e984ba2cf22efc2551c5916fe1ef85b99cb2040c71643098b6e382202ec5cb167900ee01d8e2c80a7201c455403b9cd616fc6ca803b1c1201742dc8e5100a612ac1f68e590bbe0c2470b881b08b50c2611f83088f430e8c71e45df8462097c70b83099f2a3f2a029c5b91ca2017401d8e090b96014c2df8d951cd60854118826304be38f470b83090bee379c402825f012e428470b45b987c601766918e6b04aa436c73582551b8e040c72c83df07d63944732805d20b100ee2df8d951cd6371c01d82490b7239c42ef88070e7243240038d63050a01342168fe68bbf019c70b8e6b0492177a2dcc0671c2e39ac124803b0b721ce440385dfa14e17442bd8e728b7f03dc69183e31ca210f41f68e588b6f38b4033c5b71a46019c72885bf07c639222dfc5df0b7e39622efc5df1b2a16dc691823323da39ac85c8d628bbf20b473545bf8b6e348c03383e71ca116de73585df1c9216fc02d85d70b6e1e840818e711ce618f472c45df80ce069e72883df013b040c72c40679cd6177c4988e6b1ac616cc2ef80670466306c5488d2300662d3c39f87e90e063654159809f01d601c46f381a7013a02225a7c5b320592a462d982332042263639f90cb0fce365240cc5d5103241944028dc71f6612de25b90571bcd24ee0c581851b8e005c6f3443981a610e2498c249215524ae5038ab5156626e4492cb7b222124761b58547278523e629c9277279d23ce1b4929a91d7197c41486b891d323a48e58187031a3a3c77448e98f121e2c78087211dd20604775487b88ae2e321cbc539072d0a7e36f8b5c8013002414f47c990f61f22471c5ad2085237e190939a9157174481344018a92100225bc043096d229e2af8a908dab0e0436a471783361c5a1aac34d06a90276119809c912f0db494b4887863a4f7243ec375254921c61ba8f0c86ab0d5447448598dae238a425c55d131a1b42423c7eb1e024e522d3c13d244116763c4929a8b2b0df436c82da89b3491c8c2428184f24302067c4d90ad500a65c480cf00520a0215ac2bf1b5e0aec74f402986b6515401482b483ff249442c892b1156116424140298c12015c0ff81fb005224c435d88291e0220dc3708e19211e22ac6199348805307ec2ca837b27a6167431d80291749167670c82bb1b2d07fe0fe81ff0d620df41ac42b583fa07e41ad82a70152515430482510d7620a478091270dc23fc44239397112e23ac43e4281971200540fc802305025154155835f01520ad444581cd27661ca449d88350d72197c06483898a72229a15cc3b70fc90ad612581f916bd0a060678b8905020ad41b1860907110ad6304861b057216541af82b4857307fc0fe8057124a16742d1835906be221a15ac367049606dc30481fb03f21aec8de882910663bdc77582f90ef60ad415c8e810c7639fa2d1c0b504a116763588b8107130ba417886bb11ae4e9c41a831b21e90a065c483890501165630480571e5207ec5f68c25057a18ec5b94389815218241c4859d12650a063048b8903fa07e4153861b0b2a24ca067cb89019e0a040fc85a328aa0d7c44593d10fda3fc4330894a8b4707f40fc86090c3624cc2ca82a70152167691286ba8b2b0d7c35d93ab11150e2605480c504a2222a140cb8903f6085c5c988df0f39040614a8952819f2e241c485a30502071c00a81fd03f2008c0808341019d040614081c703f607f416a8101038e3fc40fc82950c360aac054887117360732080c1f926a20aac31d863d1aca040472d42818b3a16540fd81fd0b4e07fc12581bf06be515442582d50502237e31d8c249097092c1af94550c120dfc5d592a31095168e1c38b4e87132e24178838903f607e414a8ff10b46186c48e861f16c623e447984572595168e0fc85a3052a07ec0fe935105560a9c304834105aa0b4c30f80d311be0c6c5be48df852a2dc49d388df0aa214ca1c4c35f28aa1824178829507122eac5d692650d752eb618d8b70975744ec8e54389852a18241c48bab16fb2df419a88f897570a543048b7116fb0dac8de4389852a182418d838916e22eac7968b7c97570a542a88b7096fb0c6c0fd81fd0d92187c16a837f16f92e260de8bab1711233646691ca975706f441e8904974f00a49688ba59b260af46c24b839116005401393d510b921665c1885891cb23940de4ba386d249048514b9f863a0c125cdc721172f1fb4330429583f607f414a4b9386f223925c7c4571d212e3617180df1de92e2e1b59464971350f417882ed12092e0e0aa88aa97030dac1b3893086230c446c24b33824e2cca14ac3810529162e33386630b152df69d388a096f71c843f6898096f31b5c5ca421d843608749714b7788c2192a5bac551228d2dce0fe81ff182630541ac4b71a74e23e25b7d2d50f1123363c48f01106e23325b6c369118f0c94463424b8b46092c18d8ff11232225a5b5c785071d092e00a801d04964e9c04c4b538f0a0e422d1cb630b4622024c4c1f91f6125ce18e89139e461ae2442c60928a920f65b18231002a009c0fc802300ca4e9c0638143107a25cc34c8913110a37146e08db31b8e35542de91dd21a922161778884907b009c00a814303f2382c7178dc9107a3592489c9131c55) (ReplayFast.packedGroup 6 0xdfc59a861f08ae0a54412895280532da400a81fd004e00a414280eb018e254c171891f06fe213c59a409d81962da404e8ff101de252a04ec0cb00463fc45b4894b00cb2d8c1b281fd03f201941af82a90c1225ea00ec0f10196008c00e809d0a6e11842ac40eb852a3a5204ec1fb03fa07e404e828506be3be401482a9052a07fc717863b27a64b4204ecb69052a4f4c36b81fb1c5e38645a58d96803b032c01181fb03f24e9c133807f003a0cd4013816f16d20c6c075809d12a62d9c42e88df0a7606440aa8943024237a434f8f06813b2d5c04e40eb91660d9404ec065237a0d7c4424023819607ec0fc8023037a0a140148bf31c5e23941ca82648047027401180cb01d607e406383910f164f4441e40c780520a1441e402381e2222c00a80230202043c063828500522e0a087c1f9021e24141499226821f07e4947410190ba222c00a802712664d4405a8143169103c65b180ca81d703ac1b281bd01e103ae065836501d603c61b683710202247a075c3632739032e07888db06ca03c446d80eb0196234a075c0f111b603bc1c8878903f237f47178bef01d600540fe80270ef609c414688d71c4e0dfc31d8b3481e306f4075837b11ca0a140148bf281df0bbc01440eb914203ac46d81bd050a00a45f98b9301dd03ae0dc81f906d2032c46982ef1bfa25ec1c8828d0e121e2a065c1f9050a00a44bd83910c121e2ca2a93d106be220204ec24b111501ee11a8e9c80ef3b4474b82391d15019e48f8cc712a5018619a86ac80bf446c8a1405d8166359202dc55b08be15da028c20b1e8900fe632804f094900ee29d88b71e0d00e611490610d9900d632486010c9500c6135804504c9000e087805f0dc9000671680011a4602740018e17028a0004691803b1c9200d401880f71b2a01cc73588071eaa3eb4205873903f6307460f8039031217246b18e09013e3f4402580eb06fe23bc7ea80cb05960d7c1ac811b022e00f62bc81ec807311440018e170002348c01d8e49006a00c407b8d9500e639ac4038f551f5a0ffc4028fb303f616c460d8e710c7a39cc2e880391ca20f947328c8f1b8e03f46b18fd1002e08ba01cd1db0886110423280fd21ad00c60a285f71cd5000e01d8e49028a39ac2d890e90002348c01d8e491cd6040c72c80031ca20f9473280671c1207e402d8145100a202c39f87050fce437407e8d951276358a001c0011a4639ac2eb803b1c92051460d83d1101a0fdc001880517ba087c39f8fb31bce38f43f391db034200c46ca40039cd6051403b4001828a39ac01d8e491c5a000c70b80671c12000472c83e71ca200e48258ca90f4239d201cc0011cb20f9c7288e6b0006385c2eb8e2d028a00ec7248805007a263401c8d62800300047388e2d0006385c0338e091cd6175c0a2803b1c9220e402840019cd6000c70b85d71c5a051401d8e490b6217cc0308807100a36547aa80690312358c865809f1ca20f9c72c908b000240ac21440039c5a0514735803b1c9201b400185cf0baa39441f38e59007e39c420780f11c12097c81d403f9cd6000c2ea8e5107ce39641f48e650ba239cc0a2803b1c9218042fb88071eaa1ce440f8d6300ba382401f8c71038a135c20582851cea170430e405d84be309a001c03b1c92051473580030b6217cc01e8e591072358c4038f551c5a0174704901301f6365201ec03b1c9239ac2d888071eaa0f0423c88051f660fc41f38e651ca2323c82b8dc71bce06642e181150dea3822001c1451cd600ec7248039007e358c704825f184e39c4001840f1cb20fc41f38e6510323942001c1450076392473585b10072358c01f8e0904be309c73885f3100e3d5401e8dc721be39d400183a7077612148178e650bf60fa41f88e731ca2396440d807a828b05740a28d2282bb177c73541459cd605740a28e7104624de20a2c2311cd600ec7248e2d04aa08fc12482531a46385c7048e3d028a358c07a86db1b2a206c7394145874639d40368e6b007639248378e730ba2069c72883e707d2051472c41a79cd6174401d8e49087639641f892cf1cca05ec0cf84850f4a379a0aece09049238b20a2c15d1cc901de01d90e71c91017601d8e49077e103c2088e7100a306d46b1403b9cd601dc728805d1c1200ec3d3880b0b6617542f7403b828a014469183ef1cca01dc72885d5096e00ea0a2c05d1c12014469183ed1cb20fbc73280771ca2175401d8145100a3ecc82b843d1bce36542db8e1703f6005c71689311ac50516118805d1c1216cc03b8ff91ca101760288d230076017473a849d0a5e479486f8ef9012e051a02ec0771ca217540288d2307de399402e8de720ae1e9c405906680bb014469183ed1cb201dc728806b00ba385c12f903b0bca116a02ec0511a4600ec08a8199028a39d42d7806b00ee39443c1823100b9051624e86f480ef01441f18d2280a339ac01d81451c2e16fc72885d500a214bc73a85b907d639940d38e09049e1cdc825818f030a201471e8de71f6601dc8f18f9080a316e401d83eb084e10947328d631ce2069c704824f040e05ec0c280511bcd069e0a2830b1c2d05160d3830880a3045402883c3084e108c4018144834f38b407e8d63034e109c04e41a783f200ec0da8e710b5a38b40308d95002e379c78788051f66175c30284971cca415c0d3430b9c5a16fc0fd803b0b96)) (q (ReplayFast.packedGroup 6 0x15142e1456798d621e42b388cf0abe16c22b3cff113160eb41d581b90a92156628987351f4112364bc866912f20e9c1d6848d0f8e1d0a264c631113d0fbe264888d1fe222641f7854707c20eb41d590950ad60cec3f587ed0e3a2e747ab87711e0a187c33886b90cbe15642bc88888ab3224c0dc887f06760dec2af8ff11132115c22080d303e20b5c0a7821906260c6c37086a689933fc444c83ef0a8e172443f83e111260eb41d5893f212a170c2648325109113260b3830d17950fbe7f88899113a0fbc43f84bf8a9217221f7cff1113215142b583e111260e0c8d0884907de1e7c446444187520eac20ec54508910fbe1f0889307521d1436e8b950992133477043e187520f841f7888d088221fc2c9889d0e8a053c20e8561271a1b640418cbc888306e40af841d87c23fc444c854308810fbe1f08ff1097e22621f0c3e107de16a42ac841d0a860e9c1d584bf126a11642b391830fda241c3d6835f22e6106225fc543075a0ea42b585c30fd61f2ca15830d097d10762ac8ff1074e0eb41d58965129a1bd448a860f016e0bbc20e87b50f621d6480b833d0a961e0237acff11ee21ba236dc3a7075610f435d461d9fe202a405b81db06be24522c9c54d075a0ea433d9305185915662d48ff1074e0eaca4680a90ab225942c985bf88aa10622c9cff118d625d41d383ad0c3915662d4948d18d616fc37a84570a860eb41d585590db622e22accfa90a2a0ea41d5859306f615640f746f5a91a02a41d383ad0756116420c861d8f5e1f1c30e45bf8a8602a41d383ad07520eac4ad845908321eac3e5877f097e06e40a785be8b5304f47f886e9074e0eb41d483ab0a8616a484a46e9894e25d236dc1b90f511b360ae81e88ca70e9c3f289688c3b19a424645f382ba164a2f2cff10ca50fbe1f085f30a860fbc2f281b907560eb43a687ed0ad2114414a45e587de169c63585f30a8614d445a861d115114d609e81d727e617921f7c5f30a8614d429e83ef117a3be49f9890b0c3a24f47d48f47026a02f40ae87450b9625e466389268c3b0eb41d582ef212a0cec7a043ef8be6150c1d383a90b520fba29ac5f30372150c29a45f39fe2152c2f988c903721874329c3ef12e918767f88c6b0b4e253448a82ef0c030da493e83908be73fc49f984a712ea04f40eb85e5a30a0d0c05e911302ba00ac1a085010bbf4a140f445cb86fe045c0f444bd85de2e8a1f7c3a7075a0eac33483ee892f0e9c1d683ab092d0f8625e8ff110e6150c1d683a907c219c4a1586f90fde3fc42b5887287c33fc443983a9075a172ca1587cd0a860e9c1d5874d1972328c1f08cd88b9712ac33d88790bbe053c0b983830b95177e7f888730a860eb41d485e5097e057c2ef45e5875a0eac3e6874d0372177e3a2884c8b973fc44398543075a0ea41d584bf08821f440dc86fb109a15848d181ef0c3e034c22745c9875a0eac0dc9094897b056c25e45c3875a0eac067833b212916fe2c988bc897b12f42a183a7075216a422045b98ac216c225ecff111be262c25e88c90372153c0ab84408b6f019c82244258a9a0dc433d815b084a0c847a545b186ba0dec0e245af874e0ea42d4cc0717fa0f845fb459386f6008c7d4457987520eac22b80df0ad21edc22444bd8dae034430f8b950ce20eb41d483ab0a9612f43e886fb2046113a2bbc0831ca515660a780d30e7514d60af844080771b7c01d45258e9a142639690a2881f0eb41d483ab01ba154c20744d7a1023baa262c53722e911061d683a9088112de1b4842888870eb41d58442894f0e9c1d691430cd23ee2214c0dd085112762a9877e892f431c2474487a2f6472a242c32b20ba444222dc67102b64db2152c67b00010a361e1828d0cbe425ca3e8609054a3e8a221c3530aa2441a220c2cb0f9a12fa21ec8310f62107221dc65f0d76182484b405b8a6a016a214c3a90756154c7bd81e4884b0eb41d4867b0989078e0dc83ad0756144c39a81e2884711c405e80c100de00aa208c405018d103e374878087ff197c98d43efa20a1f021f5c55f2255065e043832d032d0fa61b38b5287cb045c0f843bf8ade46648d442419da2353c1208e9c877714ec03384a6872b121c2d0430b85ce45fa184d111257e0c5a165c3ab075a1d3214ac3c309fe14e409e90d91e5611c405e81fd07f50a3629c92570d72048441992bd1e55099622e83fa84ab138c8a1914d106614243de887684a70dd422b89668497522c3f6423f985e138c29242398c363d0a11ac2e91eb508be05b827105c6497480b42298056050c0a480bb2841087e1af81d8840f1b64436419d8cf624fa01dc5050339005600a803a83ff00544254017802a005a0fec015126d07ee00a865283f3005459d41c5802a2aa20dec0150b25069e00a8916834300544844191802a24020c4c01511f9057600a88f6828b005447a411b802a23c208bc01511dd045600a8858821f00544704101802a2362078c01511a903be00a88d081d7005446540cb802a230a063c015117d027600a88ba80cf005445b4065802a16a2015c015005500a63049268804f0e5c2939330804714540f6401583f6262400a401d8302062c6874015802a032c011801d013a00a403240158196008c00e809d00522da400a835f1df2515449984591c5e1904710401596d224145aa8b6900ce2da400a81fd004e) (q (ReplayFast.packedGroup 6 0xc3400041e589c613844bc893d12da1a1c0c38b791179061e1d683ab037215241b4877f03c61e240c391ca82f314ec26d83ad075605e47a380a905d613840f28349119e26140dc85490efe1eac41486b90cbe4c6c32943498b2a1b644608c210a921562175c8790b2a1b644358c21211e150c1658509109907962dc81e482f30e9c0bc834905d621e21a4c4db074e13840f282eb8dae04541e38e4a83cb02844c24179875a0eac0bc88cf10f225540dc854906d21dfc2ce417982f20eb41d582eb037215243bf82cb0f121cb40f290a310d50bae42684e11181079627088f3128905e623c85890b0e12ac34380010cfe20843f087db1012139c5a8814f0a8a05e40f183630b2505e62a283a70b0e160c45a8179082e22e42f783c31c8905e61d683ab0fd61fdc3bf879306764a6a0b8c54906d215b41c880fb03c9024e0b8816d0bca0bac20584db074e05e432f834912f21b5c725852f01250d261d383ab230a02a435c88310f6212520bcc2eb09b605e47b8813d230a12940548c5f0db6183c48d86d7200505e620583a7075225e436b8e4b1ca6181489983e311ce3d4c23f417182da179423c81790dd20d240b8947912a90d260b685e508f205e437484db06921592321c04d1fb115960b8895518b60ccc46781ad0a92053c1b781e282e30eb41d5855d0d6a05c434388b5037215243a6872d0daa41e449043498cbe0e9c1d68121069105e60bc849382420f3e1d383ad0cd20d268a18fb709250be636b86a482f305b42f2834905d611e420584db074e0eb42c383ab228620a44178831106a1f1c3d8879302f2124c0498c171c8e39a43bf86050aca381c20c82f912620e4a049c6a90b8e190c1e78651012601340d981d303aa1a7c1a085150da11aa61d386d71c95190e2e3866e82f30eb41d483ab0cbe12240bc8bb11b761dfc2b283df1b790d268a182eb074e0eb441788310f8e1ec41a4891b06be190c37c81d28c870e9c1d580a9092b116420c43499ffa0bae26d83a7075a1c1c24a834912d225e477c891b0cd2450c41788350f8e1e4c24982eb02421c7447d43498e0e125426d83ad07560d244ad86a912da150c32188290efe1b5c6104643874e1aec35c86090cbe1b5c22e8e4b0c861a941e2862d02011aa626d83ad07561ad445e81b90a921d343bf878b10521a1c8e586b90dae0c6c35443498e0e125426d83a7075a13741a4895f1df2243c3349143105e20d43e3879309260bac09088ed0e3b0cd477343498e0e125426d86b50a8a0e1c1d383ad07520eac8a1882906921dfa186c3ad075606e41b4877f03c61e24186838e892b1ba438e86b5092a15242ca88b4892b1ad41d683ab0b2a24f445a81b909291c7637484db12d2255429e93f31e923ea405e813503fa0ccc8be802a8dd31ba40b8898509ba25e2383cc6b0e0e0a5449a4707827a136c1d683ab0e0e06e42a4836903c61dfc0a787891a5a06b2383c545027a136c38e91851ee20f0c383471d874e0eb41d58bf7094a1dfc4754707874e25a445c90311fce1b5c0268e4a852b117414a46f9824219a424945e5874e0ea42f28bfd17ee0f7c22b8c028deb1164a3b46e9928a137449e45e58a8e0eb41d5877f0fd619822e4c707106516be33886c706ae20ea24bc09f03564a14020802a86932ff45fb83e3069112563bf882922850fbe32f83e18ce20c6c9164349874e0eb419d81b9116a450c3348829105e1dc43b687c7092604840d981ab06360cd40a786970606228c11983128143157c236853b037e0f847838eed09420754336834106920f2424a81ed0142032a1f0c55f08da04e40a0834f1b4a032c01583d907d50d3e2af846d0a7606fc0f581ef125e032c1a7905282db05b41f783e0891f14ec78344878f3e15aa1f7c547075a0eac2d7909487c305b41f783e11fe225fc243848f092e23242aa91270b9221ca2f1c6e11eb917260dc8559875a0eac2ac4497863621d2247cff112fe121c18e894c890f3fc424b894d091e23242aa81b9075a0eac24344979fe2123c46485550372125c4398c6b0bc9125e7f8848f119217244ba812d092d17268af8ff1091e23242aa81212601125e2aa81b9092d123e7f8855f0b9204842f1894d18b60dec2d8887303da25d40a7848f2572064a2f1c36b0b9204842af8ff1071e1e243c5878d106e1f141ee848f12ea04f44398193029e13bc87c901a891f0e9c1d6848e8b933fc4374855f1fe217242d8894c8b9314ec2e1cf070cbe244a24ec01703d9123624e882882db0fbc1f08ff1091a05b42e1897f0b2a25322e1c5c30d8225122e1c3ad07520eac2ae86870b2a1b5c8bc889f172a248430f88b50a8a03840dc90eb089d164e36b82da896f1a1c5bc416d896e05b425f859311821b5c93783e9125116a62a290948b271a1c2c991a30c3e115c2b787eb1eae15e22c9c6d7097e0b6c1c088ad07d30ba41f4416d9fe225944bf855d02da23241b486d722f224b418e84a785d24d0a0b6c6870aba14f435881bf1fe2468c253897508da2d4427784cf236a14c40b685e30312101400a44b79fe212dc4bf84bf08b21b5c2b788c10fee49bc3c98f99125112de7f886870b261b5c5ca88c908aa12da2c9c4bf08b215bc3fb87930acf3e642b3457987520eac2a284468acf1a1c2ae86d50dae2e54456448d87c226141f7848d1fe2262c2b38955063a) (ReplayFast.packedGroup 6 0x1b849cb414d8046024c0db854505961fb420b8023012606dc1d583ad0a8a1df441986bb0c12053417585130e52073405481eb0242136c35c865f28c60b2c3f6856d08a23e4c0938862829b024c01183ad075606dc2d4410f812612fc20780930a92008c0db83ad0756078c289877d05961cd439488330fda073435c86bb0ada02a4955814d0c12043c228895b127a10d436e9179030d078e0498549004606dc1d683ab0efa20cc1ff914903c5104e0a78b5087ff024c2a483fe83c7008c0db83ab075a024c2a4877d106644bc01180930a920eac1d681b70a261ca40e680a909b6518c16587ed0ada11443be88331f261aec01180930a920eac1d681b70a261ca40e682cb0fda15b4209810f126a0dbc01180930a920eac1d681b70a261ca477584db03c6053c0c08863066606b2207c0930a920d3c01181b7075a0eac0f585130efa0b2c25f81210e5220cc3f684db039a1ae435d856d01524aac32f814d0c1211444b4913912f10bae1a782eb01250ffe09081ea87b71fb420b43cf8f1621a21d3c65f24590d3e2f2809281073d8c0418075102d061e83c892682db1a243418064812705b47f88023030e2534049898b036e0eb41d5877f0e3e1e2441482398d72161417e8eea83d7008c0db83ad0756135a0d0c3cd0285061e7f883ab075a024c4c58023036e05b43bf871f232224545c281cd12ca02a411c8443125905b67f880930aa2262a079c15f0a9e2cc2049c6d71fe2024c1c185610da21b4c33886870c3e03cc4bf40939fe223247f88093129a043e01181b7075a0eac2a9877f0e3e1e244148eeb0d720bf48e54093804606dc7f883ad075616544bf810f01262322087cff10b2a25fc36c80d1172a187c33880f3804606dc1d683a90756152c3c080f30df6053c925844e81e7008c0db83ad07520eac82a40938a9e1492011cff1012603cc4ba8023119206e41d683ab091a450a011cff1012603cc4ba8899004605b47bc81d312ca0d7c48a80b7021d05b60908ff1012603cc1e7897480473fc404980f312ea124c01140c186f6157c24e85f080473fc404980f312ea22640b684db0046259429e80c1017a3bb41a18341079e04b4439815d25a60cea011c0931fe2226405480f312ea05b426d81870a2e14540878915017e02ec0d0894d069e21cc0ae802303d60d2c08f8496869f3fc404980f311fe25d20d0cff10126226405d80bf02da06842f9897f09be21ca087c3a70756043a0c3c0931fe222641d383ab1dda0d7c48a810f8cd2183c21e915881e73fc404988990a7603cc08788c91f5225340b684db030e21cc0eb834306820d7c8c29113122a3ff44b2833ba7e602f4186815d0bbd061e7f88093113214ec079810f11923ea44a681871fe20dac1b3898b17d624b20c3c0931fe20cec44c853b01e63ea44a6818725361e2c3d6845d069d0cee7f88093113214ec0798fa9129a0cac2e141879fe2024c195897f0a96043c46480f3113214ec1d683ab07b6262c1ff834f0f561dfc19d818687ff03cc0498ff1113205b426d922126620f0c8489371122a149c96e865f01520bbc30482990d6d0f6e0498ff102da03cc44c853b09b60dac94d878b0f5a0d3c99883c326e211c483883f307b60c321a7cff1012622641d383ab12ca115430e8418821f024c1ff80931fe22264087829510e5043e0498ff101e6226491089150a76043c4a6835d081e0d3c0ed440f86de10a21a7c0f31fe2024c44c816d09b611441e1933107f6108c1f9410f86562d1a079c0931fe222640b683a7075204f443980f3021e0d3c4c59031119203746c583c307ff06e47f8896508aa103a087c1cf002e043c03a80691bc2061468c434f9fe2024c1a788c90372226409e887310c225343708443034a24b21a7cff101262264079813d10e605b426d842503f3073c0a0834f002e043c03a83ea81e73fc404988990a7603cc7a3894c81e73fc40498899028204e4079836b06d20d9c4c588c903f224b2079cff1012604842208965092a2324079892d096a25fc7cc878b0ed60ffc5cf44b59fe2024c2208965113204f4439832b02da136c1d383a907861564a3e8403080a0624033850907b63b3c6fb8695096a3b522acc45d1f4514267f88093113205b426d806700f201ac1fb40f39fe2024c44c814102720e9c1d481171dca019c1e185091316205c8f080791a9636ac0798d708a13024c7f88899027a21cc0a08139022e0dfc77281f1084b10944bf41f18abe032c0f844959fe2024c44c813d118e21ca220cff10126226429d84410c1e087c48a44419fe2024c44c813d10e60d2689d929a830f152c36b83ad07522e54338815b1e9a0c5a049c4570a8a15b43f58f570af2187c04983491126061c44e83e38dae227a0c3c5450ada1fac7ab844101a620dc0c38093075a0eac1a9877f111206e493a887e869315142b687eb1eae15e430f883701260d240dc887f17ce30b444e434985961fb20c3c09302da21242708893069222742ca8687111a061c5bc887e8693024c0b6884909c2224c1a4887f0abe0eac22b87ff11120dfc33087eb1eae42f4220434986ee115c214430d817a030401541e58f461f920bcc1d706824682049c16d0bca024c0bc81e505d70bac27184e112f216544b642eb90f2219c2ca84dd10d507960bc81e510f2217c43384dd10d61a1c25b884d0a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0406b80d90256048c37844478c4a1b142ee8446886710cc5f58b0c8a17045c77244338cc21fb478286bb0c12494c57f8457267a20921dac6bb0c124f6c08a41c5876a2b1c1af8ae304a62c341c18561038a115c2a28b05288e017a1e2c0c5251d0ed633087f10e1e1fb47828ae304a62c3408791710d762e3c57f86090152117421983c502290e7630f8be6864f0ba41b382711f1e30aa182c2ef171505660a8801102b227644cd823913da0fa45f589ce847308e4330415982a200440ac8beb0e8a0e0c2b0909f240105660ac8513234e2c3488887210e521fb441a85a10ad615b457f84db288e0816228843a82b3144c5134151802205444f581590ac2072c221937d0c3e28e457b80df22221c7c3b8820515b20d6c698831b0dba2e54338937d15ee0dec1cc91291561081688887250eaa1c7c3ad80b305c609c408282c5052e01fc04382190402099c558415982a22c840ac8011040a208c51c420593d6444439287b10dc208141ad82790a160c6c9e6820105520a9c304861b0152448c58a42058dc227ac56c83a106620c9c55841598022054457b815913d6081477c8b1504974f8c3dd8352840b2b6413882e306ba0dd41bd86e10732508c1ce8ab10636021c101821b04b21d1c618877a82b30dec4f58a3922221c8c3b683dd0e3e1dc43ad81270dc24bb456c939d07422ac418d81972252136c1da830482a300440a8937d02a200441028159233a198412589c2840b05440088823040a115c299c5470ada1fb478286bb0c121b8442286448a4b1aec13ac6090dc23e72139c2ed28fd081622b837b1476444439287b10dc2151438c84db09c62c741028b17016a4544592912315b6034c304939d1fbe17ac7a18633003240ea102c45d07861924319907082a300440a88443040a273c221899b0db2034430f8561271a1a147cd854510f6037c4e1853301e23e744f0420588ae045436c80d10c5a15849c68685040a2874190854522aa4f3438c8af10402136c0c483c720e218f42e6420586f61b643fa80d1022a187c2b0938d0ce23e6c139827506b60814198826b23164bf435783f10c9509d60db86850ce20e6410280f11a620c6c1b691110e3e49649e6420590f6037c5448321040909ce1b6832101be0814501850d0662284417182711f89081604382e72252042c37e877882a300440a889cf04a627b20acc82313350546292835b06f61b849ce882307360c6c0a885470ab2114422c815908462baa0acc3750c961924304861f21761aea0a8c02313062be451d8ab3036e4444093808705ce0db410d871f0e4a1c8c38a93cd0ef61dc43a4876d02b20544102827304ea0c5412d83050de6174c2c545258dc2423c29284570ab3151c2b687ed0e4244441298a1c8a4b2be451d887b15b513ee5d4918a8023004427d89eb16162db453e44a786d2129a27dc0110a4a5224008852509f6276229bd4390fd5149653489ad0a27151422b84bf8f3e15b221dc43b0d7110063cf85a085930bbc22b8b8a851f036c1749250821f0bbc5424011802227ac53e810f051e18d436e81cb28e61504249428f96420a3c2188a38851f29f42aa837713d6049c9189036821f2bdc0878b21051e15d456c428f95ee0b8c9738a7c821f29f41b984bf24090046147801106f218d436e9473208e0e841a2913505aa0cc47bb401180220a3c28989ed021e10c44cd410f86ee0b244e19191282e043a197c6e12259004614789ad08020de431a85750dba51cc8238a53034a0e841a289f90f2e44d416a934d016603a47de9217024e00441978d548a133cbc3f644018dc244b40d28524851f14242ba828f135a273c4e1837305c6100443d8b2913c24bfc4cd428f8a121b0407685750a6e15d41478b45143a02cc22b80dd1aa2363422e80cc851f28441478abc8a6f27e452f887b14a51496a3689ad13f2294c8cf919b249e489c26d84e308a2197c3048e7d212e29da284c5090a4a273c1d789ec8a4b144c284428f90aa0a3c39645138dc205cc428450994be1b841d08e2f06620b9c52244fb88ae007a26bcaab10a912fe397877514fa06e44f5817324620c8424b83131bde086c1988ab0896b1b7c27d449d9fc21aaa24bc72d0e5e1c243ba9236892b151c22983fd20f20384315883e892719c4246d2b11f4100ee29b803a889f172c05e815c88871b748474441863a033a21ec3671eb510d63f693a90fed08e63f687f70e423c143c982388853114c212c62b2595108e30d8f9c881f11441ffc4db05190eb69b7838e875709e41c0863516fe3ccc9a686590bd203c479343a99f2e3d3c20b434f83720dcc83c93e70e59083e1bb9100807f083c854803e8597508c6fe41eb82724cc2087c6e11c5d024e8c28b1a8107179c0414023869e008c04981b7075a0eac087854503d61dfc84a87eb09b6105c165896883d7024c087834f0a8a25e40118093036e0eb41d581eb0efe425441484890d710bae3f5841683c71c7c3f58829039a4aac2b6410f821e1d1436b81e317290b2e0118093036e0eb41d5877f03d61c7c3f58829024207342b686b90d7602a4228865f0c1244e20a6c4a5078e0452087c10f0046024c0db83ad07560b2c460854322f6043c0a6888f11690b2e165834f021e233c0a6856711690b2e0118093036e0eb41d587930a8a144a0f1c3a90aed0536893814c830f) (ReplayFast.packedGroup 6 0x11f623e877e8c4f0b9c76645e989ee059c19a85b9812e06c22cec5490b131bfc42a457981de0b52208c67116fd081e00d800f029104060808631040d009e91f8397004e51a420844fb820251ca238c0bf005507ae23881ea823b195c08e8476881b021c196819487df22543fb42fd98ae18d41c086d7216e1b3c34080f0835f0cd440e86af09f61ab2087c22101164f5a011c335275900467f885b90046043c0498011035e0bf451c8a7d07c30da48e8872d1e021e249b791ca85fb0bc4a4489f9148a115c33087ed0e423c1477586b90bd2140419a82fd28ee38fc36b8a7e821f008c049810f035e0bbc529948915b10f363d69150821f008c12f810f14fa0eae1b491d11e021e24434410f84be0d7c08781bf00460044150857928da115c2b687eb0fda1fdc78088371e0a1e4c2c486b9071e0fbc20642a184f21ac41c083590dae0eaa12fc023035f0f34585410f8126043c2ce8023012606bc1748af72912297a0d7c02316162b8c53488551e021fac0d7423981e219120d7cb0b14d2152477c94310ad9008e049801107c208e40d7825f05de284456c890d17d62b6c1b5839508ae198479e87eb0fda189431088371e0a103435c86bb0c9a16d4011425f96162b1c8ce8a26835f0dfc15082f117d6189c51c8ab116420dac2a8884327661b2458d861f1e66487c7b4821901c6031c8dc8b5f029e097c12e81ae8c4f189c32cc661075b1fb43fb879306ca0eb2313ca3b0b57224433042a19616289c33087ed0e422e141504239821e08e42cecabd05d22b1a11cc59d05d20bc450e8af7152a16ac11c8af88b3b2c2c57182e7153e167408a83350b9b1fd49ec45ab8cc21fb49e8820b02290f8604980110b560f841778b0b24a60a861508afe87c300442d586010b9a2b6433087eb0fda1fdc41b8f050f261ae432f8beb15b60dac20683e1071d18061bf827906be17cc01e85cb022e057497281ee807b058409a803c8b9b2c2c56382810b9a2bfa2d5c0110126043c30082e905e22bdc55e8a951df23dc42d58aeb15e22be430ec4f90b411806049810f00222b8c56382e71df22a7c57f85ab04962c322d5c35f0ac21d1498581d30fea066c0cc826a8a2716ac38f444f8c1249da0d3c21b1e15024e7f88092827f04fc0d640938a261874049860114f9024e30e8513012600440d38b2106d625f415992f70f121e2c2a888370e423c1436491430c4a188458d844f147206dc4bb81cd0d7202ac2b386ed0ef5113e7b881d7230a2b641a18ffd22262c549f9844e834f0d940d386271471069e0d385f327e60d9418e8ad9162a0e2c8ab91508ca703c49a68f26812718740498a7d25ce2bda049c61d0a26004457b8093255e2c82049caf706ce0e0c2b0865314720c741c5878b1e0a491c8a180928ca70d9c313d2ef0722490c9d9897b0cbe1e2c58a8b1b0c121c8408a81cd1dd6188e1e580a911f11876289860586ca2d4a2f9c35f283517c63ed84328bd7189c31180238046410a2f4c66914ed179e19988748a27004489385128ba70d742e945e586b6174a2efc6dd22f1174e1998fcc8a272c2c28980110ba60a841e6ca6906771984395931085430dfc5f591a708ae19843f68f0505422b1c8cd86b9144e197c8a18b050a0204f48c2900708e20cea150cf050e420dfc140861b144e4f447978eeb0d720a841a193b30242197c5828501268e444c41383cb079a045c23780ef1ed1174e28985d3002117762b68f4f1f2d174e5858aff0b9a29a42a484590ada1fac8fd93c7161917365f58b0d0b421fb43908f05170a3e5c5138ac706be075c8a18b048a2716e428945c389fe0a322dcd1270021144e585851315c516a628890f08a27094c8fd8b0c84ef09dc289425784ae34da2cec2531619164e90287310df64f8a2c5c0b502a116268e88a7e8b0f15449934583837e0d7c910909906b115e61b5836914fd15de3088023902a144a001c0230005159e011858a843b008c10e41bb804606ea006c0230019159601186f28ab3008c372451380461f0a219c0230fbd0eee01187fa876b008c3ee439d8a061aba11dc6690d7905661718271202d054677981cc824705546bf40119fe20042062c3f30bce41c2008c01102a2048c4f58b0b018a056451c894f17d62c820accb0b0656056456c8beb16421544993861f1ffa2c5499f832b05de44ec1c941c5878613f4132415986564eec58d837f06be09e41408c3b17d62c54590845507fa15441b58349264e4a6c304861f0f163c9c59a87ad1e0a02a405d801b08e2106435c83b70cbe0eea062c12313d60544585832b15ee0d9c174838b0f161c8406291111471031609181511616004457b80df13d60d9c19582e907161e2441b83531642031456c839d064d031619593bb1636056422a8b150c36031491f415986ce0cac174838b0f1220dc1a98b2101be1e3c387878b1e0a2c9ca1680a9010e0ed4558412382a2004409189d907d2273c33087f70f262fac4f6836b10d1048e289815902a2048c00841338c1e02dc41888330f621ef411d841a82570db418b4123838a10cc56386610fe21c3c3f68f050f5a1dac3f58f57106e09e41af82b308ae15144a0828115fe0ff48a186bb0d721824305860d1e4e0aa405482010fca048c5f584471619048e01186630b161f7c3b3813302460bcc81c810c8247008c043832d020e)) (q (ReplayFast.packedGroup 6 0x157c0b383e4889b037406f8a5880f311b4267807920350be6277868705f110761eb84c688274a1c16242778a8a0ff4229844883c30384a1b406b80d60fbc13b841d03c219843f587ed1e021c845c28eeb02424ccc9888a6483c327d406e85450cc21fac780937b03c2104c515441d84ee13b423683ef00d6115c2a2841d0cc21fac3f688371eae1c845c28eeb2222048499989d5201219c4226915b0dfd107613b83ef00d6151422b855f09da11b433087eb0fda20dc7ab8f050d72197c98d8a2307fa12dc515825306e2209450b86c70c3e09e41bf867105b2133c069841c84ef0fbc03582770cc21fac3f68f010e424c4438c416386de058a13bc06b07de151422b82850e6206dc33087eb0fda3d5c3908f0526ca44440e6893913ae02ac226866f04a61ae4331866706e220943bd86210c4a09da398c06b07de289427c8660883b0f4420e43b9a6360ee4999472b86ca4eba1f7c3ef0cc1113681880d302ce1a1c8d192e10c3e0f44226471d87de15b238cca6726ca27d238bc4ef27ee1b9627786890dc919be5849365145516662cc858d0d1219bc35246ff96062e1451546d58a8e1b52374c21b110d1b562b6837117311b465338255134d194e53d82551361190e06384a28bd7070c98144d386be1004457813b03b50fee27986a483cb13cc269406b83ca0d7c035853b18762d441fd813d08e202ec0ed43fb96a213bc343855d08da133c03c853b18760d7c1fd813904510fee1af8eec82c71524a1a406b80d613dc0f2868706be49fc1fd81630802074c0b186b506be04ec23888af0a32194c07643fb89ee1a1c2ae86fd09a611d437f406b89e61c6477c81e50d0e15741af85eb0da201ac0e98eed0a2e133c03c840107f6190c17c43fb8d0e000422b83fb0daa08c49ac46d59caa39046de88011cad01ae2ae86870bd63dcc1ec806b07f11b462ae86870bd6000477c835f0dae1b540768e6712ae1b4435286ad1cda365c807863d069a3f6471782a91c9603dc38b90c504c6084c68545eb8bd6134a2cfc59f0dd2404238cc4b703c9167e2cc859f202118ee31d91a285ef0bdc2cc903a8e2b100415646eba53a1bac20b40a189e60282383c35f037e0d6493582790c711bfe200821e8dfb145c86146f986d64a6a1f5c4ef07d51bd620280668de742d41fb425784ae0902378c0df15cd0f961bf83e489c715142714255825a0952374c2f724d51b96236818902da0f2c8c646d38c820aaa340c2790d011b3e05f820905551a061af92b28bd302ec2384171905220cc41a8f010f7a1e4c0b8447182d21a02200c0bb08e107960f284010bd2522436744e393ca138c4f446cf8a923be44ee8b030d1b116430ec5370ad917ae1af851708ea087c77680bf029117a659181e488030794a44840106be075c0f285491df22c0c58484e388b21a32200c1e529121002233c5490ada0ac615887ea880307941bb835f03ae3be48e8872d1e023c143f585a10573450c57e42af80a203ba0f2c2b9055e17a477c835f080226c453a845908ce29ec236853b09de087c77680a902420cac887865f093e0edc0f2866088cf138c3cf856e88033be420084ef06d61b6c37a89a888033be4233836b0a8e10043678a6e88033be42008467935618744d442b9855e17a48c78a6d1df229942d087ed1e0a1eb4233846d0a7613bc10f80a90d72197c15c849e88cf3be453285a10fda116445889a714ce138c2798e671caa301c72e863f0c82398472f86210c4a183468283fd100e1d3423383ba8bd317a42f581f906be1b4c0b580bf03a6013c7c446d386ca1b4c36dc78525351b4e4e989e90d8b0ba49ff45eb8bd207e41af86c5017e074c0278ef906be0a147c485ea8d8b17a40b581f90d8917ae1b5854708f61b4c4ac8ae913be0c744b98349264e199c33185ea8d8b3be436286d304a62ba2369c36b08b216845c587f705d21e4c94d89cc8d8b0dac2a3861d0d8a1b3e19584e3019d1b1612989ca8bd307e42f489dd08fa2c22360c34d25b622ba0b5c55f06fe07bc0f6816b022d17a677c81f90d821fb4782835f0d7618242f480bf03a6013c15546c18a8e16842b58afd09c627522f4c4570a8e157c2b687ed1e0a450c35d8609104a094c30f8ae106fe09e479381ed02d6237227ac4f524fd0abe1af81d7055e17a4536847b14f517a627b835f03ae3be42f486b788ae51da346c4f90ad91a2e3348a6e8bd3299c30e8a64855f0d7c0eb91a10c0217a41b182af0d160ca45b5468b8d162a4c23dc31d08f51a2e1748f9925de1e24334883706a62aba329c2790aba0e0431a86d50d161a3432946a98c6a0202340c163005519fe1f6849e8caf058c09a81ac8b8313d42e0464d915e0d622e0c02b03fa45f20fcc35f0a7613bc10f81f91dd9146605d80a70a32087a23ec32127750abe31385f3234a13dc8d0834d06be0abc34c929327f604d4015809f02360ab2157c6270d0617cc2f484f7234a05e41af847d27f61abc862866f0b820aba313c4f70be646940b392e1114e402403a85170056027c10f447d863646942f4916d09ee05e435a8ef90c4e2b9c5818b09154619a48a1821b0a8a0ff488788291d36313c23e4627863617a427b91a1069a05e477c835f0c4e1a549aa90090b8211cc33746278c9a2b7c57e86271535193622c854704962b841fe866900be450c67b910f1052) (ReplayFast.packedGroup 6 0x135c29f844b0fda1e7c390864c8adf460c52644d7803e0de42f184d685d73dfc17543db86b60f6a26bc01f0b2a135c197853f13fa27c42a383a889af165416884d70a7e295c2a3867f222114fe2a4868c89af0d6c79787ed089512062ae85de8587152435042bd8096295c50a837b0abe0d742d8839909022b5c546812d0cd20b0c0cb4133836e0db439391c280bb06dc3939190803f04cc26b801f057a04cc26b805d0096007c2b78b2314b5017600f86e10266012c26b8ab9019a017450c44d789ae012c099801f04a614fc2ca856f15a221ec518453f809603b45278a7501be0b8c36e8da6857b1654577413388a6012c00f82bd0b2a14fc3188133158114fe00f804b057a16843f68f050fd63c0429f856f1f2e165a2b7c35d06f6157c97585b126123f9c2b7453fa4a60e5450442bd84a6007c2ca82bd09b61b84025853f211e16749298a568a7f2ce48b8946b0a8a037c29f435386a635922b7c1ed1fde074a15ec01f0dc2165402582bd019a214c59c84f31af10af627982bc86a702dca1f42bd86ba012c1a9837b0abe4bac0f69211057a145c2bf4353809603b41a986dd01be36b21a9c56f0fda3c143f588371e0241e41a986899f2e295a15ece551cce3844711863f057919fe7a884168cab1fac7ab852e8c633e5c560461d8c3a26c215ec2bd1cc1187642b89fc8b2f1ff48fb8a4a82ff05fc37140a7915e029a20ec00f083903ce1b780f28a5f114c297424d86be0932080c5970201162619a8f5888471b84211439d8dbe0e7226fc4df0d250f8e1b883e28993012c00844bf8dae132224ac069259d09a61b8826888cf0e0c44b421d83ee0872214c36916610f8e0ad8b5885f30dfc59a42c186ce0dac1b48a62803f115c00f4029865600a41a4406b8dae01ac44f41e186e606e4956815506421cb439792790e121dd4160406b899218b417c401f80d60f8c0f0842908ce007c25f8a6288cf274c23389a4885307841f1806b231e272430e8a5883c310a432a81e088530f8c214806b231e1622214c06b07c6463c2b687eb106e0d4c53641e187c601ac24a81e1135210a44d8449587c601ac24a43e387c618c42a4856d0fee1e4c3f68f050d72472c32f831b0d0e1b5c353463187c601ac3188655135118c61f1806b0c6219563cf8eee8c631b5c44f84c90a8a105c31682f90fda0d5c4d543e380d60f8c4e4801f14b117fe7d089d487c701ac2a2856d0fd63c042ff8fa107c618c431682f90da1193688889f48bff16744d3446b93aa17744de4425959628ac1688b02847f10942a3856d0fda1c8411f8a0b0bba288a11fc23f0c9a2bf2212ca2b047e2c22035c06b08d612dc2128aef139612fe2a384be884b10942a283670bfe15b2212c42513c911ae03583650a8a220c20b443388d610ca329c5450dd517fe3fb879325350b861b382e1072101ae25b806b0bfd19368e18c2f158910ce30684328c7325ac0f6449593aa27244d3849513b90b0616083128bff167c12985fe8c07517c57345ff956e2b7c2f5c5450bb900a601493268b3f2b9c56591711605135607e8d1687af317c1fb43478d321a8c26a4227a82208b202bc05707ae0d1a0f8d16d044e07c22ccd4090c9915fe7af944085871c6c1ee87c50fde453c2b44221981609e412e82211f123d1420093c101e10ad615a82c28a7f2c94392452f8a8a44920ffc37d03fd138e1ad82630afe0a9a239c2790442014420093c111491076009820905ed102602b8b6107af18248fe427d93ca51ec53a41f1a55207c212bcda91d4a03dc6a2424d9fc6100203ec3d900f9090e37e84a282df403c00c816e809701ac2ff912d09e601ac2ff83a10bfe01ac1ad859506620ccc9538257049a0e7c1a6804b0d120f5c35284d50bda4d54961863d0ca5012e1218645055a0aa431c804b0b1e0852126c46d06b616540e0855f06f6008420e8243049900860108013273207c212bc5ff00d6108c199833106b609f42ca85630b32138c29f81c10abe0dec12b879d0c8a093431c86030bd5095e30a8619023603c423986a50d661954298835904f61022126c79d0c8a18e42cf858f0e85090e30a811b03121a920b7d3bd02dd01ee0d9852f07ed01de03b807b0486093474042418482095c6a482451d2d196e06f887080f701ec74645ff8dc201aa295c27906b644c47a1417782ee342c68b818d1a3914a66e9942f031e0634686451d8a5614a215fd0e328121aaa0e1c1c30e7909f603586e1225a01ac37083a100d6208c07686e1084613cc890859506624a9c271853b187617fc329827d0de6114428e82bf010e4c3a13ecc3b0a7611b427983d907ae0f7c24f84a1031204e413e42bf857e007c52042bf8b3a0afc5244653a3f20f5c32d45ff88da13cc857809900de135408d86950cfe192a271c4f3254e03b42cc865b08a2138c329801f0bfd194e2ce82bf0ca5138e27186610fda3c1415f914313990afe1ba82be8cb7192401a86388a3b196c28e80df134a2c8c4e945ff8e8e297215fc2bf1e79101e40e85fe84fb09f40158407014d1d360b686ac8cb726cc2ce89a08b8b0ab42e282a68a5314a432d8358814f00ac20080a68a3309ec28c474784aa2692239c4730cb649ac032474382da502493542c581be0b1239dc0ef24991cc679a86bc8e33049c9ef466f866a4f6217cc18905f10f6e79783da898f))) (q (q (ReplayFast.packedGroup 6 0x42099c3fd01be11542a5916681373fc404d8133065e083a13ecfdf269a504c295420f813604cc0c389e313a2026c09989af041e164c4f7420f8dc227444d7837303720d6c1be85950a1a34c44f5923102e626dc95d831b2146125c6f54133813604cc4f189c508620b444ce4133841e26bc4e289d104e2026c4f1882302662672107c9c5069e274204dc9e313b609f4161815313de154404d89af06fe09e41b2831d111e25cc33493270f12197c4f3861f106e0b6461680e301ca27ac59780151339026e142886f24ca1aec35c860b05660c7444788cd0f120864780820f110e47dc04d86790dda159a161c9db13c63ff44e2427d93b6278c4e8827d0586258c4f742c3896e27ac2a58be70c3e0d9c18e82e90e821ecc1c5427d93b6274418e84a7135d0536940914682274f0417c411181ba20fa058c3d30ad1016600f808100b20444058801109c2150c0ad8321022605320f0c67116f1053600884e103c226043f687ef1e0a0f7435c81930cbe048427e814c822304440408443003e0044040805902e6056c36c83211bea0cc4270947b1302290c18587ee8223044415080808163007c0b9808100b20b0c270815b04fa02c4a3d8a64858729c40aa83210a9210a457f827d8db237a2088c059003e09f427089810fda1c84a3d811084fb28b41618a7083c32bfc26f8afc815b0cac177945a8103016400f8081015a02c458b40ad810202b4225408180b20204581842f0dc2423c00f8059162e138413e4081885e016400f808115fe10c43708aeb211e0784538442f889626043f687210fd620dc02c9111185a28c21e9c50f0fd50d4e0ad867b1e2d0c2e1ee840c85fb0c8459942cd89fa10ba02cc65300b1054e36b82fd24e1016602c815305431b5c5f590688257056c09541538542054c22584e108b2150c2b487eb1e024e542b742a182a6112c02c84e108b2150c2b487ed0e421fac78082cd170a27d40df835f05421134076925e859b1e6c661836301a6113413c86ee82a7007c00884e108b2150c2b487eb1e02054c02c837d0dba0d4c1ae839906162dfc83f900d0d360b32185c4e108b2150c2b487f10e1e0f4c2298597010e0c2a1e9c4e108b2150c423856886a703349ca8352859b056c6fc42778d36399a0a9c57500b3016400f8152833b15141d4415388b200443cf8ba082270d9406740b18a86138424340ad89c2067202cc01f00b2004427091a7086611642b487ed0e421bfc8d384e108b2460c565835f037e15a43f783dd0fda3c1426f8b090d761ae429d86090cbe02b413c879d28f6056c1908a6d03260dfc090835909fa0b32056c4e1234e11642b487ed1e0a1aec30584df16121ae48c18acb06be2b9c29d84e108b215a43f887eb1eae1fb44a886f10a5e09dc31483d30ace13f459280a9015a02c40ed8565024211a40a9811288d700942d040598866007c02c8011104605cc370854309c215ac3f783dd081a11ac198815b064237d2235d47b149110360ad840c80b301640668b390dc2359202cc4c909c211642a185690fde0f741ad801f0ac601641bd86e107320e84495831b010e3e2a02cc4c909c2150c22c80590c39114e2ee8a4a8897007c0084433803e02040084425804a15aa0bfc25d1e8901662708058810300944c040598a6e15aa00fc01f0d52020402c89e501020ac402c817f13a9105e0a782eb843246e215cc61f123905fe02582c9137d016602c83650db6016622b82b10102007c02c86a916060dc42a3817f0ada2094a3087ed0c3e19c478286b90cbe0ae42af837f0a7613bc78388a700f2050400a81172359016600f8081056229942a485ff02aa1cb478286a9160649e4241861f00b21aea0bfc2eb010205fc0258a0d07b70bbc30243d18f1208fe780927a82ff020402582eb02fe0f441ed84b7047d0f6e4a782ea87a3012c8ce8a4e85d70ac4025808115864674511417f8a920da4474856b019e05fc69342dd84060bb474342b188ae0ac215ec33109e61aba158c01f06f21b847ae801f010212040258533146208fe8ce8ad0822344444fb40b9937e466c4cb408188b202e425b85eb0222012c04089c709e651da088c0b90102012c2f589bd1046151420b87ed0e422e144c840818222007c05c80810c3e40c406985450caa105a088c65308a602e400f81110bd6208c0258acb0096208c2a3856d0fd61fb47ab87711e0a20941b8861f28c219c411f8255158908fe2af837f08da13bc26793f700f20ff41e8814f0642112418986b901a6086432f82dd04fe0052088c04b022217ac05c81dd0a660af40f1cb9b22210446255823f08f210942a383fd082e17743f587ed1206282c41b8f570e423c148d7882506e21b1c2238eeb0d76193c3108111086502e622581e30172269c0258ffd134502e600f844b03c60cbc4d1860f1f2e20c43d886e1034a263c05c8ce083c7007c354844b03c6012c15889dd1ffa271a158c04b08b215242b682b108d5078e225801f06f21b847ae854903c6267c16883db138d078e00f83790dc23d742a482eb07520de42a48991262e078a175c3790a9209e417544d78c664c82225c44b0d52007a225c44b0a7e135c025801f0fda1fc4782870f0b623e5c3cf8a4c8b630de4370835d0732116434485470b2e3cdc1b8946104aa19c452886b909de4fba2cbc5dd147d15fe319864889af) (ReplayFast.packedGroup 6 0x3c0493d87ed1e0a450c528447789e2197c4b94429863e0c0a1d4c7d509cd058e012842901da3ef40b1847706c20e0436b8b7f1846502481a83a882c710a401294131fe60fbc0b18fbd029611dc36b8d651b9204c426c44fba7662c2226cc0b3158912b69b28ae082c70fbc214802513ea034c22b8162894f11642b94429804a11dc1f784ad094e10a2256c9f5094f037492f4477804a0fbc23b8429233a1a6a23bc64f13e9114e04b81c48853467452643a98c6a140435086d70a3e145427d91bf0c890b2618e8428826f3c043c4888e804f06248694025804e009409b850106660b2209bc02707061584012813709b2009c1b0813708a64e641d48b7888a740c40134443a30a047c923443d8c762e521d4c3830d6207047f28be68593045436b9366826f2fac013c025004e00442af8167203a04dc22b86710da904de16480270022009422b8179026e151421e8a14826f0b240138011004a05e48ce8136859300940138011052f059c0e0853908da157c38b861308061fca013c6db075200940138c6b0a860a5c164871d15950a5e0138025075246140548c6b0a86115c22182ef0ada3d6c3f687f706721d447828793052e0e4c17d86b88887494c58143a9804a14d401342c988b22b42013c457004d08ae22c8a30804f449c16483a9004e150c21e86ef045510f62b98ad08753150c8cd82c9a24e0b22013c4570a8615b43f68f05004a1aec3048026860b1fac41b86f08593150c2b687f70f261fac41b871a804f13fc013422b872a2b0a09bca1524a628c2094c1ed03d2147c07280e3018e4cc205ec5cb026e06b2012c129004a1ad40348305059200442a184430456017c05e831d0dae0ba4229422b88ae08aa05ec0bd075108ae5668afd05de08aa1d4c66515890c1601286b50ded0b265f5802480d3047c23b405f95760ea45744025859204a4012805f0bce01a422b83050e4d0b26094802500be2b5c57a82e30a8a115c2f3843d161101a65708cc71589009622b805f0252047c2c0801100d2009477740bda4a61a72034cad724a62c4a02fc2c900be01a40088129234a46841a092110a2e0dc42a385af095901a696b914280bf04a429e811f00be46948d0939906820764186806900ea46841a0816718b605ec2538335068e2a0ca118ec71d0e350c39b8eb080bf04a4164801108ca137402f80bd0242453205ec451023e4fcc29e8f791dda02f41a0815d03d23fa40348075263d017e2a3805e823f4fcc08f81610a16057208fc37f0b9607b409a803d0a3e047a164c2c90d661bdc62d85810b3d1ace27c8011234216041b1945d0dc50b26094853d0dee316c8d281672342160427b93990682076418693fb00ea0cd41a3948682530b240948543096e0042094c2c90e7a04a43598ac5141e0ccc36c8e3f26de1bae3f6885a8d67467439e86eb02530b2425b86b30e7a00442a1874315760d9c17481288e87467450d878505c11cf637b84b705911ace5f582c98e86316c16486b307de1cf23a1c2c90d661bfc8ce8661004a2b4a39ed19d15891c9e1298aba8dff467456b42c98d66283c51b86ff18b60b2451246ff8d6628dc51986db804a1982359d3b30e4e1bfc2a286db18b61aca36dc6db14551c9e37f8727070e1514a2781288e4f0d9c1b58a208e37223c37846ff8b021bde2a286b38d661bda378cc2d14551bbe6168efb111d1bae8938a248dc719a497744f989f2521236dca0b198e285a368c31d099d1ace26e80108d4f0bb450346a18dae45e234ecac509ba2b1a34dcb231595193ea448b23145517fe2a2919e8853057c214435592ba2464614878881df007c32785ff133502761aa809d01de4342349c0250ad91a3634c864a8d130dfc98981e8813311742bf809d1f3901b603680988d0b42c40f3467982e6056c6f44655a146269a329c2e31fed176e29c896f0bb5193e02c89e08c9b13dc8c445f9878648fc7c085f88bbb07042f9835f007a4c2c36081d306b2177484c443b88ba13b421d46319fde081c7f4462989e61d32227c1cd0d7602a4227461d812e129a158c2b1018314f47d480c103b1181627084dd13d115de2da85768bff470c4e145eb89fa10ea2f1c4db09ba10ec4cc45e1824216222efd3091fcd11de3a2816120621ad42b086b1038214f429a869d014a14c423b85dd8b2204522d8c4570455165e41d8c2c8b271ef42dd43a7874e4bba15dc4f31c450ade0dc8155092e077c15d82b722c50fd61b483f481470704358838301a22e5481880a30e89079e1b981e685134ab4144872c8adf188431283ba84230844322456982be4c8c866411f8686047a051c0a3266d159672f8d210316370a287c50f14a90d4e1a987d3263900766f8801d1b620614686454d8bc2019229fc00f02850d4e2a68352875f0ebc5874537a23e1e52248c32909210a263b591650e1106d6144828b050e357471d81b51bfd14ce956935d173d14be57d821b1569143e1018a46864b0c9426744df8f0e4ce2225c3fd0895133e1b587f8894f059c92a4487863a0c0a21cc43905a507de0fb877a8907037c06e89a489030ff4225882888cf4b5c7cb445390561e243b884668897152c8c04433a7c61d8c43e442f8c6a2dfc342921486170bc4185441f8c32192a172c36705ca0c2a1e9c669083d0c8e616801086170c8c1c542c3868a09fc909420f8cf6)) (q (ReplayFast.packedGroup 6 0x251c293839685ff01e421e82c10022150c17f83e904690bfe08086e108190b86013843d0022150c58984a7146d0b06013843d133e279410584a6846b009c515944b160619fc0e64079858201e411a83e9004e277477c8f49138e02a4171866123322e3a11ac101058201e4013843d13ca082c22c8235058b208c4ee42c18202009c16084c113d213e48a189ed106a0ac43c989dd05c23be44e342c18202009c21e80110a8613e44f48b1308b208d42f38b08846b0d9c11a4101804e0cec08082c1134a020412a8a5d058a27cc49283b914bd0b16080833b004e0b044d2825503d62972160c1010676009c53181e5804a1b6c2644101867604040f282c104a6009c4d8808104aa249453d83b914fd0b06013825313f9079612980250992150c080833b004e27f42538a7503ca29ec160842314d90b060138543094e29d416082e925de498432f8121239d079601284f909910406129833b004e04040f289b084ef3c1421d41e5804e09540f58a7a82030cec01380250992079453d810118d629d4536845905820ba47b341e5804a132419d8027290a1fdc3c98f99224e29b208cc9c904aa2b82080c5a70049019e0af8316804f1b5c03381010656009c3548b7f002238fc2708276804f019c0bd82a10202019c395806704aa009c0808119004e004403581e482031b5c033817b02021aa45f586790021040636b806702f6040415084c28233150c21f84e10ae627ca033c0670542019c1f7811883cb0fa450d4119822a00945f587f50cde1b5c5ca8671004e040430c8be70c3e13242a183830ac2046427c84a703ca14049b3866d0636505437587211dd604842528085079611fc54d41e5953a2bf425686608233285c16289fe80cf0fbc08080270dae130c0a98025137a46744ca402780ce009a03ccf710049009e03c802702320794037802500b226a47fe846883cb52240134119804e13242a184570e3902b63c2839280f301e42ae8687009610f4012853d0dae0b6c1a087e31dda3fbc0a4811903c901e6008802700f2009427c948913562944056866080f3009c00881530a8613e422b856d0fee1e4ca448f9914b9019e03c82a0804f019c25b810100ce01e41c186b117d61b5c5f38115172a187c338802680f30e0c2b086b1004a18042ee4067837e1ac424182ff0aba1a1c21e846d1f1a13bc03c840500ce16dc2108f6485ff040400882ff0dae05cc6f4815b0676269a17fc483004a04f40a9810109b2115c2b687ed1e0a03b436b844d1afa1ae432f82ff226646cc85a8d988907040424186d70d52130e076844d1b2d120e08085450ac6004424184990ad61fac78086d70cf21952241c48309833be401244838202016421e84d909061fb478284c1004a50a2260c101087a004422b84f914ce054c2ce8ae0890710f400894850ada116457e4469804a268a21ec01f0096009218cc43d055909f613c827c8203040418c82a082030c642ca86dd0022040407681731b2e37a40ad8482881b4e5c01243198aea009218bc1b90d0904067ee810106fa18d42d79102858f18ac9f187bb263908be19a8501027a3b9a112c0d31649082e2a1854713d903ae277833101d5026604c866b263503ae35786ad103a19b40a280ea83d70204037c45d038a0f0c27e81eb07e601bc1868fa30dea4dc20cbd0010e02076a01ec1c106be4b6c2f9803d0b31065639183dd032d035e1b7928a8163449c1504085840242d4a4085f0804f004401384e10a860c840ad820b06da115c2dd80b10fd61fbc06b87710f960f7418c84c1098610340ca8469010a0892105c15b09c20c5c2c98778804f16444e480df06da115c01389d5058e26f42c1826f045e0b9c1e2820b13690b1e06f827105c608be2d482c6804f115c06f85430b1e16342c8822f0e8226f43dc86fb01e21dd43f886170b7626d4a23820b004d058e19a864d02a618dc0878f630a0e025c0b144ad8b1e16343f587ed0ee21c8430b8a17095a073477581890c450b1630b821b05ce1ddc3b082c48c2f0c7c8944613a0021c040ea460388e245bc01545f1a6be3baa2e5c31f01c2086c23b43c7878e41c21e9c4dd07a516c6851815f03722e8c18e83d687a711941e945af868a4852058c5430161020e0418b948b3f237c510457386560d9c067400b8e961dec00586ec8ad3199c2f8450b875a15b224bc37106da2b9a23bc36f0ad111cea2e8602889f185c7ce42b186ba0ac2223c457013503061ae80c082031634080408182f6020202cc17b00b1089e1a88226859f0b3c23943d786da125a110c35f04410a562a8844684db11442b687ed0e423c142278946833b317c38090a92365058e1eb826c804b449c012405f8c1e080c398402580be0a540b18025033a2b0c52681b90a9211642b687eb0fda3c148a186b9158a197c280900708c645020cec19d08ed13662a1854914d111de02f8295004a0cec5324429840610a202fd48900bd08de7a9823680bf151402f8295004a293c1aac4590e39017e0ce81630a1611dc14a802502c6142c26c854908f62cb41aa805f0d522c4a26cc4770b921362285c01105de16c2273c36b16de088a26ccf970d161ae214ac66109b2058c01287eb0fda3c0478282952622450c35c925b14cd0a5600887eb1e02428c0b184d9004a13e414a8a6689b3136414a816289b319841ed80250fd6) (q (ReplayFast.packedGroup 6 0x25bc5cb407980b213249d981e3010101669d9854709b6138403c8059010346744e040798a8e136c02c84ab0ac6108c92482b9093101661468539078609b2010c04b004e009400f80590022136c010845d015a01e41e1931b232e19b4335809d031101e603c86610fda020415840ad80f2115c33094770fda2654040cf050a49016603c84e108ba17242f1404b804e151c012801f09b601e402c843d0022012c1ca8081088e02e2040c059004202044ea835b1e5e165a040c059088e51da025c43d0022016403c846b132d009e012801f00f2020402593b3004e132400883b9062d009e013860508ba0ffa025c08100f2009ca24899f09c209dc008402583ca009401085e5015a012c00f84db01d614e41e78543019d03ae025801f079e137401386591611033e1e1826d0b8502b602583cf0a86009403c8021015a179411a40ad879e150c22b850a8097007c26d80ad01d6009402580ce81d703ac1e784dd004a01e40778423144903be26d86b681d70f3c26e80250096136c03c8027146e033e1e181c508ba023484d907d07e502b600f80250042179405683cf0a86136c03c802708ae15b4a3b8304815b01e41e78543004e08ac2b687ed0fee3c143c986b90cbe51e44478a2a810301e402c82c0803f007c2a380ad0ad61fb43908f050d72197c04080112636033a040c197003f02b409f81710102040407780110bb6007a040c13f00f20084013899f01020c840c984c90022285427786e101d61a9c75e4193804e02044c0815b0fda1fbc78283dd0d7243fc0c94171815a04fc01381a103d613240088171003e11b4277831d0a72251c491878b253a271a0f5c027124a2fc41d689dc834301e4013899f113628aa09fc13f079e2fc43f687211e0a4dbc9b486b90cbe140471b8e03066a02120cbc543084904fe1e78543004a01e401080270ad61fac3fb88370f26223c2f286f08203008410284c8817b04fc05e40ef804e150c492919f138d02b608085470ad61fac41b80ad185a0682056c1010a8e15ac3fb87930fd620dc077888f185a0f3c056807905622652080c1eb020207ac01383cf0416065c27d4101820215140d0420b83d6008401283cf040b0d6c2848bf083d701e40138a3704aa13e41e7899e834313241e7856b0fda1c848889365233e27020cbc54306ca1102080c027124a04020b8c079004e28ac2ff8aca82030f4c4f440ef887a00442a1856b0fd620dc616807909f20b82067c05900f20f3c26480ee815b09d4432407982020084013807901020a0406783e90656009c12a8ad705de02b208cd33327c24c6a067c0cf023201e2065c0cb07c90466013808108ba198422b87ed1e0a1aec30488450c8d040601381eb00f1033e010843100f2009c12a81eb161101e606785ab00f10306377801080f3115c067854700f200842b687ed1e0a1ae48a1865f02021324008801f0a7a2c8c0b8837906ba030423483990dc204644d04171a636275a080c7eb106e30b406740cb822e3b9406540cf80f200840138101019e0a041ed89c6819f009c03c80cf058a26c2080c02700f2033c4d882c500f2009c4f2843d04160d52067c02700f2033c08089dd02e2450c03789e8820301e406780270a7a00841bc835d0202271c1cc86e1137204660cb82dc8203033c1408020819f15240138079087a27940088459086e15b203cc33b00f2033c37783ce819f009477c8021004a18041e785e5004e2994a37849b0b4101e619d8021004a180401380791df229d203cc33b079e150c01080250c02009c22c856d0fee1e4c03c888f14d901e62f2802480430bfc0f181190202033c1bd802705fe02040bd807904aa198450d87ed0a723c1435c865f040a2874277802108da3c1c0d0918c840b01e408c82ff004e167a08cc101019e0bfc060801111be0bfc0678101018200442708027010214f47a380a906f63be41ae80791582115c1df83991531033e01382ff010201e408c82530a8e0f14195836b0df21e2c3c887211e0a1ef488888771436033c2b684db04090f1608c82ff00f2078c50b4119878a046417f83e98f0a1be208cc02705fe02040bd807900de04621e2c3c5004e0bfc03c8ae706561324330847328b50f1617f88df0789014e2b78052878b009c17f808100f22b9c195845717421fb43fb876b0f260e4c23983c527ea488217fc07902020bfc1e789cf003e0fa4060899327660ee44e643e980f20bfc1e7802713a62724264845713762e2a1e7c4c900490bfe03c80270a860bfc89389d308ae1a4a17fc6db04a701e401383ef15cd01e6129807885631fb43fb87210f26444437c82551449030662d82b080f301e412a80c105fe132400883cf062f009c37f8a3685ff09540138081124a260451b87ed1e0a11742f540c18202009c03c808102f60c5c1bd80c105fe004429089810fda3c1435d8609072d0f3e013808104ef198413b87ec862f0c5c01381eb00f10c5e03c8255004e0fa458442ff86f614f41ae8f491f521f8c3184079804e01e418b899f05fe13248ce89c685ff0c5c01382ff00f2267c9d989e90a860f3c4e3919b081e467a1e7c317004e0bfc1e7842313b90f3e17f8027062e01e44cf93b313d214e41b38435079e27b41058bf1081e15b21e7c96f079d0c5e89383e9004a132427c82ff00f2009c5158b090a0214e430d86610fda) (ReplayFast.packedGroup 6 0x79600f8a3c83c7007c51741d9803e28d20ebc01f1569074e00f8aac838b007c50241a7803e2a9a0d0c01f15d9066e00f8a1e8333007c5724197803e2c3a0c9c01f150105e600f8b1882e3007c57d4169803e2b720b3c1670492093c5a04167969a091c63641658c324f6a0b1c09f273d04fe1b58f1e827b386c26a8d5c823f0d048594081803e28f425d8b1e80fb0d3413d86cc805300a400884f700f2047c03e8080823f04f49994081803e00ec03a8ac90052004404086b50d521b5c53580e9089a2b9444f81b906e609c430f90f08103007c03a803b159200a40088b0f010216046638ae4810300a400880750076047a03cc029002213dc03e801f00ea00ec5648b0100f22c1c09e858901d6023405640798c1e43dc11d40758052004427b807d00ea1b5c014801100ea1ad401d82db230e0d041b180e90c9a0c6c19a9343014e0b2a03ac029002213dc01d8081234a05e48d0858106ca4e641a080e9027e14f40ec830d27f601d418d867100f104fe01d8029002202042c080e923420d048d2817902ce13dc90886fd0ce204fc1b28078827f007c18d861d283d020601d8029002213dc09f813d09e211b49988080823f007c5838a6b02c61aa408f4163803e2c3c9bd83570e5904ee00f813a827f007c09f8a55150229e41778669288904fe00f9427003e04fa040c01f0cbe02049958ac88103197c04e80810d71056600f9143163d04fe040927b1e021e24111813ba2862b5209ac01f15922c048b88ae48267007c9978ac8823f007c5648a6b069e2b92080c5d120c903fe00f921c8173007c05c40ef9a723a9407f8d6a81d7007ca028ac881d3007c90c40b9a6222a02053c01f0a1d023600f932d1591022e12b80fb0206341a01dd127005700a4008802b0c0209e42f9835f09ee00ec08d8f27055202ec0458335011a180c0748570811b0f6404686f2811700a400886570b8100ee014801106be13dc01d808b026a066c37e81d909ea1002045c5f306be3bb40e985e90df900ee0148011005617cc13c835f03ae13dc32b85c10176087c0e986fd03323c9c2e2920b0c82101a015c01f06be075c0148011014e19c4343802b007646841b1808b06360cd48f58079003e47ac5728b0f034e2a82045c0290022029c015811b23420d348d2939906be13dc9fd871480f30e343c48837252a007c03c8afa805700a400884f7005601f62ab84c4805700a400880a70d0e0e1408d85f31df20d7c27b80ed0a3211c4015833520c201f407780eb1dda06ac28a84d107ce1a3203ec0290022006c0fe807c8057007c014801108e203b432b81b10056022c8ea941f23d602e408040a78052004431380ed005200442f9851908e213dc37e919506be3bb427a80a680eb05a403a92e08203007c5728a6b1542036c6ce40ef86be06fc09d8135014e14b42cc40eb86be145c23a84d30a3902e61c983d10171029e09d8135014d01963038064819f007c57283af14d502e600f8a6114e6092c54040298b4a00a201ec365227d00a601e85d3005102b68a88ff5053500a600f8029007a02e408f828106ca02b452a831d05de1a5c89f84cf14f2197c540813d0a02209c28f86a0815b02b401440b9803e02e405680cf01d62c642738ace81d7007c9298add0da2012c1788669151608bc56a40cf97d6027205cc01f0c02054c0568a8100963dc49f240ad8a9e0b2204ec01f14aa494c5394081847e20a2033c2ef0c1e02dc14c8f968053007c01e80291592019c58080810cd201bc5834081803e00f40148ac900ce2c0408f8a6b01ba433439687330ed621042148aa100d230b458740698dae058a033c01f2652197c3348b070a02401c28f86a108ce2c3a030c3350d5d00a600f803d02a62c3c02586690051012e96b86b8807b012c01d801f00c2019c572803d15f61b4461682ef10762afc7828f7122862bca01ec01f00c2019c572804b206215841c1803d157e01a457991850886177a034c01f05de19a40348aed1ff6456419e8480807b1d140b0816507061584358835f0be600f436084010631019e2f3804a80c3007c025806105d2019c04e80ad010214d43688b1e81030ba41b386d1003e2c6458f8add027a0202056c6c500c1027603380611ee2007c17486d100f34ffc58f4067803e018402586b100d21d14818856107062f9c36b814f01a6491c30f8b95230a19c401e8067162245c456a406786ce119403385370ca5019e00f82e906ce2b3c3ca854b02660ff43bc833d0ef9018600f804b0bce0184587867b00ce2b2417182710cb5019e00f8ef9058e2c02030c01f0bce1ac4034856107061b5c5808b9522e200f4564404b9fe2007c030804b247629841748067027a3dc452a8079010309c430780b71ff605643a7865f0eae144426f91b280f301bc539406780c2012c00f8a790d8a2982030cff1003e019c03c804b00c24b0457d4061803e14041c386d716862e8c338806123d501e67f8801f00960da40338af308ca153c0dc927b1e021cd43c48b9115da3be41118abe80cf0a3c025405983720162025cff1224e007c535801f15ca0dcc06d81b900962b2413880598e121cb4866404b803e00a400f8ae508ca3be4580854f00cd00a67b88b06804f045c169402586fe07a40f680e301ca147c28a864280430dac014401f803e0094013804b0042016400880790a72))))) (q (q (q (ReplayFast.packedGroup 6 0x135202cc36f00b10b0e13c82c2848713bc12142db870e00a2167c365092d0476265811c85130dbc14442b788ba17e2122c36d056d089e1c0842e840f0d2c113412d86be0b3a035c31d063e26d200dc01b0a7d00e67f8806b096e00e4343800109ca157425f86d70d420b6c07682f7068204b41038f731eea0c446bf412d80ea3bb46bd853d01362db409682dc80eb051c00f8d7a807313942ae85950d0e13dc03a86d70d42137407682f700720e6432686a51b22361421a82451b060e8c68044e58b2a1394014827700d61132272c59500d610da270c357275e0a621a8c28d04ee0d440f544df88fa2db416e4491869e124411744dd866a1b5c32644db84f20d6c1bc8358889707ac136825f0592112c0e644d381363f9c01d8fd48117022c70d40ef81de134c67e41b384da0bbc1234177836605dc04d44d9803e36d226acf6120a20b4a1a8c12706de05542a9903685eb0d4417a857889a7040c07e8d6e85fb0bf423393f10611103e102840f03ad13460f5932703c9133e12f88df032d13260e28203215a0acc8ea821b1d01131605a912289874efc9e5444b88961c7a260c147003e026c6db84b5865a0cac102401f803e093c09882ca895b053c00e44ab8aa20532253c127054906c610b822a80f7141c03d905b0361126e898811e893319c40a6448b8706158431a920089131784775448785ee10fc6a8448381ba029a10dc21b033512060e282e7033510ce219819688ff0e640d381c5040a11d69078b8488e703b417b8d8888e349ec10543e5890e3c6c447426184c2386a17bc0dd01be0cea06bc28d04da035c0f5422d812e33ea0b3c24905c60cea0b1c3b72689015e13c837906b608047c483e5277e006402b822d02c6059c1ac82f70ce5090e23686830cd6090a235c2e9033511a606f819881ff03fc0464457819a356c21fc43f08ae091a233cf3f0e311196124882303f9105e22b80b710460a3a202c555091a19c4980853309b64fba1dac72d0e5e1dd418987bf0e110b461b781b90ef609bc9c142a59a2a10146da40bd824e02cc6da87d91ab500961bf91a104be1d140cb8501004a02f434a82a4825314041bf8128852b0ff42df400b8016097c20b81eb0a2a10dc29c826d016a2e1438f87250e523c0441b87b1106a1ae432f83fd08aa10641db82d1051a0a5436b82a10e8a40c46b2801723650b469bd83d10d42065a14acc2d032d002e20b84ab03d606dc13a843708f214e4035826d032e02d45c282d104a21c7c394860b0c1a20dc7ab88350d72198c2a883fd08aa092c5c8829506e2159c00583b4833b06740cb4417805214ec14dc44d04ed0676125819882270dfc1af8681022603c202fc37f25e2105c16b403f80be00a41cc819d08ca071410182ef053600a41cc819d08ca07141018753007e1db40ec8301038a080c2058285019a02dc233405f80520e640ce846500be071201fc0290732067423281c504060bbc2058285019a02dc280803f1acd119e24584890a0e35a46328d7288cb0bbc5c28c450e4a0ce43aa9016833b0a140148399016e03ac0f581c902620b240ce8029016e0a14075808d081603346b341c9a6be072222cc22b0652066222bc0b70166078a226c47d05910dd6226819906ea065a226c36b06ce05c2223c31908fa0b1a221c2e902e1110613682e9034110fe05a80b703f90fce17183f2887b2e14775813105c110ee18e826c886f07ac9d982c8886b08140e281d306d2483c9b24429a25246dc8a24425838a02d40d3442196da0cea1a9c19706a60b22207c13f038905361b5814c87bb0d949d7819a858305a41a788df05810d564a78178832b05a411f894f069d028e7f880a303fa09241aa819504690d560938eeb0e3e3c041aa816900d6428c1604355824e3bac96f871e8147028c7f881fd222205ec150816903fa0654391876d0e3e1dc441b840f06aa136c1b883e30e320f74182865f0b7a1f5c35286710cc615442b786ca832b0c848aa40a38842140c0fe840f01463f741118127032a3baa051c23f03fa0d844a780a302d110860fe812702f636fc0a384210ab612d2210c1fd1cce103e36b86e102d2253c11f42418aa612320fecff103f901de12090ad00ed1036093939307b9101e6db8d17080b4d649b0418f831e0bfa200c17924a605a21ffc0e30342494c19e43f385ce088a1f7c0df04550fa618c8253198e0d3a1f2c35b25110f7609393b881c30c64070835687b719c45ba43d9843606621e9c343258d0f4683c8198879f06645958eea878b098403643bf9cba12cc727401f803e4ed21dcc01f0a5d026e00f809a875f007c27443ad803e48c21ccc01f283d0e5600f9426871b007ca014385803e4a621b4c01f23d50d5e00f89ae86ab007c488434f803e271219ec01f157d0cee00f8a608633007c4e84317803e261a186c01f12e10c1600f84e485ff007c27542e1803e2c4216ec01f14f10b2e00f89e68593007c58342c7803e2bca162c01f163d0b0600f8ad88573007c51c42b1803e231214cc01f13f50a3e00f8a72851b007c5354277803e276a13ac01f129109b600f8b0084af007c4374255803e27aa129c01f13dd093e00f899c8493007c52a4247803e2b3a11fc01f159108d600f8ad4845f007c4db422b803e2a5a111c01f1515082e00f8a46840b007c55041fd803e284a0f5c01f1451) (ReplayFast.packedGroup 6 0xbbc124840502d1027e19082ab023e3c9c100835f06021da49e682d1053101b6029809b0642003c074806d09860aac039820106a24f3423540738556047c10481431ffe4e640f4406d88820484029809b064203a41af806d0556087c08f82ad04021454005826f04f60c04174836524021da4880833a80db03a430f8053017601b424580ed05ee00e41d681731afd01b6167806d00e30ba42c3817080db11a488a819680d70d7c7a2405587be0f241e18fd501dd01060358461001f035c02080e3070a0da400792f31a2e0154039807101ca383c6ef823d045e055410540558082038c1c2800f25e604f404f8d1701fe01ac22e809b0192021c12693bb03a5003e02080ff050a038c1c2806b001e01540368d5d027a03f41f683f1281e101c71c8e311c6e4f146ff406d870a1254061804902ee026c260851b09da12e202ac00f06be02fc96c813c8083035c1b480ff04f2038c1c2806b05661a246c480f701ea345c6ae83e707e24b0c02092cf1c6638e471b8ddf00da01542ea84b31c1e0f54215943280d7038c7f8838500d6035c6c480fb1c6901ae7f880d701c6040c24a8ff1070a01aa081c0e31fe20e1419b8d6c80d701ac71a40d780a60cda035c06b08a2482a035c10300d6014c1c28d1680d7035c087806a81af040c68b8503026d01ae035809b00a6141c228813f053e1b7c1ce86ad083e00d406b406b82f601ac0ae413f827e2a0a0aec15d02f611446b680fb092a36220aec1031a2d01ae190806a827f1b7c281829f073a15fc5bb862f103a0624a00413780a60e12087c6df04ca10b45bb40f3819a09e459b40e39fe2014a060c3f304560bb419e406983fa0bb40e24053a24e00960298369066a014c06080250a0e01a4090802903d6066414680db06e60e340d6814f03be0f5c9b7872c818300940298369063a0cd4239406980a60da40148507004a01a4174819b063a2d6c2f8865f04020cd424e406980520a341e781ea80a7014c00880c1004a0a349608069032d03060298011004a01a4377831d01e6064a034c06902a603fa029c039018200a40128053026e0e8a029c02505e20e541f0820b0562064c19a831d12e6161c8de8e390b6a198c02940c180720094014828d03d6065c06082c927924d92060c02903d60094146800b262225bc396404d809a109c7ea4047808201141e940259fe2449c01280e906d20cd402385cd0229011e02382e9032e0304315802501d20da401d81eb01c6004414b843681c74c7441d872126ca114c16440c1804a03a401d82e903d611042898b84808f00941ba80e9007606640cd817127660b1c0608047088103060cc8297018100967f88024818f2fac04880c703fa1bbc011831d0022131c27b85510932229a063cbeb0122031c21d80b5039a1c7c3948837106a1ae432f832309ee0f6c35540c797d602442c2813f0f1610fc3908f2f00461bbc21e83430022444c263409186ca07940bc8047863a2cba018cbeb032e07ac0db800b06fe09b405a8b850e4a1ca43d888350aa22e4414a803108c60edc2809149093d00c613681eb016a2e1439281b708963e9c27b8224804b0dfc2c08507224e2fac008803101fe09e418880470d12039407180030636449c07f8025029e024483b8001021e0bc4063410f8cf6065a063d37f03ad024679983b30c3e08142c381d6804b000c18d8029030606ac0128f77018e0ec40af91550389011e2c09127006203fc00885070b020dfc13c831117d6449c1cc86891c6638dc07184b30962377c000815d20ee3ccc31990730c7e011a018d12700522fac283858106fe07040878335033e07bc0f484d70a46053c0b0907303460d8415f835904fe05740188091043206448dc843683473da431f809701f1067e19a850701c6067c011815d0b71067e19a9127005216040088beb0a0e0d840d7819f00021aac33d865f03ca493c0b4419f866a1a443e485b901c60cd41bf81c102ba502c7be803082bf0ccc014808d0636057c19982c90dbe14142be84610591057e17782e905e2074c5438a9314021b7c9388aaf027e02a405a8cff08be2a92098c7db203104a666381e4820b3fc416e40d78ca2153206ac30705e22582046cff1000500ae1a68341093500961df8de480070c7c10e8333004a08fc00191d5033203ac85682de80070ccc10e8025047e00ac0cf81a9063601fc01480eb215a00fc13681eb016609d40bd81c9025e04c41648129051a04147018ddb01aa000c0af83a8804b00ac199821d063e01fc01283d923b100960158333043a067c0d481a3005207ac6da8ddd02620b24012828d02be0044121846d0016128425185c70d3e1cec06b402b866608740cf81a306360da40468279001600ac0f58227032e45541648025051a4ff400882431e0e035c34f866d0e75087616d840f033e1d1418f831b060e1e243ad842f036e0872217c2f103ca1bbc0088581043621f40cd440f863e0c6c1c683070f123c0410e83a3a4f60a6210ec31f063601fc183878f0e921e2c78287210f120d9417891bd12463bac0e693690ef617f409781250156087412c42b781520ada18fc19f06360ccc10282db038a0c7c8aa81d308da004407986ef04161d140eb431f8666081416d81c50352068c18d915503a64cc410281c51246088c0d3847f016a0da40a9840e844f1b5c11343119f06)) (q (ReplayFast.packedGroup 6 0x111c48980110a7613f432f846d0abe127c1ef8268801f11840218365004e1174029809b001e19143048348801f11840218387001e014c18e82e905de0024013845d0c8242943c5876b00e20c04100806b063a42943c48f011226197c04d847d046a49ec36b809d0582487c02f83ff002901c6230805300860c74852878f0e1e244c32f845d013611f432082ef0012009c228812100e208d424786d7058101c6090835f1e4e02a4038837f1fae137a038cf331ed2086406991b902fa041a028c82306f201d413e404380a200240218823038e1184013845d00a6026c228832100e2027c1bc80b9051e11941fe84171f4902e60dc815526220dbc1da409f80a6026c0b39311048a1cb40d083cd067901c6230845d004e00240e3804310460144038845d08c2014c04d83210dc211840048823004e01d417b80ed00a6191430c8615066218a41d681731b0101d61ae882306f2085c13c934d04423d0c320907e80e3014c04d832100ea0554988836f048a1cb4397876b0f5a1dd418180710626086411981b10445014632f80090086208c23081c7004e1174029809b0cd20144008854b0172027c08286e10599027e32f86e1013d02e62a5805301360c8403a80dd1f424ff424684770e5a19c410c87ad0dc201c44368169042e0ee203ac0d700ea0de413e409f86424ff4246867110da1a9427e82c480a3117423080530136197c00480431046071c01380510dc213cc32286a50ce2046c120807584160bb423240518cbe010c37082bc80871184013845d00a6026c228800f04da09d4005823107fa0c84028865f0cd2199c33182c909fa01d40cb8551013e0044236849f07be494c125826905e6157c3b2856f0085027e1908fdb27f20f8c2b787730eca1eb48a882f280eb00e45f386d700220a34352854b09250146230845d004e014c04d80750dae0144322407588c21174029809b00160024190826d099e113409986b9221e13cc236835f1062048425087b103b60edc054829480a3182432086bd01a220a459f828c801311840048053004e117404d80490dae1904028814f00ea0ba418e836501222db41ee838f09c20dfc3c481ed106e15042af820f0d8d01d6029809b0812133c2268133001607ac1a884670abe13cc23683eb0f3a14c432f83df28f90146230845d00a6009c00480490c821b5c04d840900a2133c2268133001607ac1a8819706e2119c2af84f308da1e7429883090cbe25ac338919480a3014c04d82ef05d20d945b680a309c20f7413c837f05d60b52024c09b0c8a182400d82a100720eb40248b6d06a10126146829906ca0bf200dc01b03ca07ac1b583488037444439287b10036253c26281788037131413640098dc21174230801b004e0dec22880490c8a182402880a906b60e6c18d84090662015c05a809f1e663e24295841d0011015e029809b0172069c0f18057279901461ad839b00a6026c02883310172069c03a81e280a3014c04d80510f6a448a03ac057081901461ad839b06621c4c39481cd038a027c04383a51ed1012622e846100a6006c0ee8027009210fc02e80750f6a1ca40e6846500d20cc4307805080eb0ff40138451270a106a02ec43f00a6026c0bc824703c60dc4206828700b901463da87b10e5220c40e686bd0476197c91481d88037118422e805300a21b8406480ed05ee01d42768d8f003635fc0b78cfb1fba4b0a00dc2f701da014c1d0809b030206146bd8d010986006c25484e3090d032637080c880a3014c1d681730dc237a2024c1cb0ac215742ba83ad02e6033421f8d56804f118401380490c6a03bc2ba80c080931144230845d0c3e0124074805101df3fb4013405180a2035e19d82e70415014606b82e7034201440b840e9804e18fc230845d034a0322071c0e31e85035e06b81a681c70d743ce8279017e136c1548215040e1644a0640d780a2075a064d12d087e03346b240c3904607740cd82e308c902e60d082e71fba069a04fcfdd090101260138fed004e18fc1bd8049073d01c6176804fa2a2069a024c45d08c2014c04d8027104618f41ad80cd087e01a40938d610146355438082928087013c146402788c21174029809b0c7e0c8402180270092187c150809f00e211a204fc0530136187c190809f001e08c46cb8e6d1cce37242bd818b1c3234942eb83ed20ca392a04fc4f309fa00441a98fdb088501b60988304809303b417b8d96804f1144230845d00a6026c190861f0c6a009c024826d051a065c028c3fd009f4c442a8811080932db42c38192804f18d431786330086118422e805301360c84007863f0c7a187c1bf80490022056c7ed819701760d943ce827901720bf40f286cf06be009c383404986fe003c029809b0abe05ac0f780950af6099c104820d09e605b40d985650d4a183c32f8913047d009e028812d05ea009a021c45108c2117431f863d00da18d404f837f0c6a18bc029809b0642003c30f8049017202ec7ed80110abe05ac0f78043009e51c205dc19705de05a205cc05301360c841558f27040208241af816b00224f347ed81e480930dfc30f805301360124261816b03a2073c00882c31fb6065c17781690f3a04b40e18026813f0484029809b064202ec04f84c306be3d1410083010ed21dac780878b01724ab4852828c81770c8405d828d032e08fc0dc82888177) (ReplayFast.packedGroup 6 0x400a8451002e069c0d08027010e037c93340178002118422e80130052026c25a8009002a005c043822b06ce0e2c3c48f570ee24f8c0eb80310ce200e40958010802f0004230845d002600a404d84b50012005c19b8d38802f0004230845d002600a404d84b500120f9c8318017066e3a8c2228eab0c7e3ab200bc4b5066e368a00ac451040a09b4014809b010e0054234819902161c2c7808f570ee20f449f1828d032e00c43388616802b08140438029002a0a3406e8d150506361a00ac01506fe0814043832d005206fc62a8d39002e0d7c13c906d06b2011c9794017840a08fc8568272802b00a419b40138002002422e84610026005418d802d0726118422e80090002004c00a80170046078c016831b0f121e2c780872124f610f414784ff039a00be0f18721087a10fc9418179288a4f4432f80848047069c01681a1004e1e247809079051e258c37481790ce200c200bc46108ba00240008013002a00b418d8033038a005c0cd82e50f123c047ab83a327c6079401886710851005e2308009000211740098015005a1144019803f03fa008c05483fd038a0c6c0bd8017095e1e243c78f011eae1c3c1d1810b250607941b58551029a44f42248609082a0ebc28382ab216a3aba011c1c508a200bc0cd801702121c2c3878f010f1e008a019c31b08e900b6228820504da07ac01980b5005a054413c80d301ba0a341bf859b05a618cc87081e8806708fc01f826c805f4ad490d82e4805b00b42348150805b00b4387810901a60bdc01780330f161c845c280df034100ce013838b256a1162017d03106e900b6392878f170a009e17281a0804707ac1d1830b25060dac0f2401784f2034c3cb81eb03ca037419485510532166c30f84d0802b118400080090732386a009c4610002002422e809b096a386c0008336800f021c253400188c2117400380010012115a003c46108ba00047f6800700121144009823f04da02b405b915107fa08047d287ab0f6a197c17d86690ee21c4c3ac82c9021a405c27e807f06721a94133867104320c52009c00108c211747f6807901362db4004809d0026100422e8fed00f2026c195800906d6001c192801109e644fc32f86a50ce212aa009c0390062116c008400788c2000422e8fed02661b5c200836b0c8218fc11880090052026c1c887890f163c148a1832b06d60c9400884f3000e1a6434f801318d23ad475f8ec11d8a3b0c0fb83050bf6176433a8568802717dc764880710123e141828ebb1d6e318c75c86750b5a07dc2fd83ba800f3aa40368ea680033fb400a835f08ba008c0178461000209e41bf800704423ccc169863f0025001e004845d01360c8470d4001802a00ec22e8023013600bc00484611c5e18fc3208001261a23fc01381988003389471385ad1c5217ec14282310ba217d440388091f0a201439f8739017e0d7c04d8001248e14547768017053a37f402f800707da00cc68a401797e6070c15482290292023c27e8d151c46063c0c28e1b1bba097400b8e0d174e1c0a000ce2f01360d3415483211c36097435186991c1a388c00081f5060a19dc1dd401580761174011809b005e0a14118800908c2130c7178e251b6a18fc320801f1c52389c23c85d10b5a17d440388131eaa238c016930d002900b622e93bf001209e41bf859b11ba013401683c11c3900ee22e8023013600bc004803b009238bc31f8641023e0aac0398f330642097470d4049804600ec01780091c5e087c32085150a76047c3678fef03d900ee22e8023013600bc004846100920fb41f88095007618fc0328dd7031a3af201dc06b00fe059404d823108a20c8401d8071078a098c08a82ab004e1904a1680d3056901c66e88ea91d4e3a840808eaa80d7026c1bf832100ca098479940658c7a18fc15582631d5901260b2845d0046026c017800908c20454032807509fa14a4038837f1e6601ac12e86d3009101d614d836507221e243c588371e0a05642a886c90c3e1364035c37f181609e41af81131e4d0196017845d0046026c0b2811508c200ec23e802700ca258c1624065801213f42568064804f009c136406589fa0594004936d237219c410c826704020f9432f86a528c6129431f864107be17b4032865d06864b2201dc19907ba111c1af920280632e5431f91a28047008c19a809704d615ec10c845d08c200ec017828500122f9c0188b87059e0e9c0354031818e00c2032c0f100c9008e004802300e318fc7174023812e00ec017845d045a46949df833527ae008c7b0807d05f201ea017c2310012118422e804f005e01c40bd803b012e33ec71285f7277e2024283858900463e14711814b08f20bfa038c27901360c847178e1b0c7e190416c82d7068205fa017c461001211747de8071282608c4004845d02f6025c2698d151ab638bc712802f000a18fc32080891c52389c38285d10b5a43b2038c09b25ea0c847178ddd1c360eb41a383e700e9004e13c80e500e2004c3408023037a18f4024407581364bd468a8ddd075a061415d407184f20dfc08b8c0b278208e407882ae80d709b4219819880bf389470e83bd0bed013e07682f71b0d010e0278222802b0dd400a93af0339009e1258196802b066c12581e4801f088c92981a680130024230802708ba014c04d804305d20c740078b6d06762f9c0b885510dde))) (q (q (ReplayFast.packedGroup 6 0x5c127802d111d0116013804504a600c404d93c70e3e20a48a182cb0a724edc037801c808b0eac13b401f890a007200cc01f008a11ec1658019058a00862a880010041011614d801f805210dc1b28029003a014c00c808127664bdc18692430059006600f80450092000401c86bf0032483407682f7008e361c1748420809300040228053241a013a00fc6dd208e0d74373801f028e3722023c28d0592097c0cc81570cd24fa415181e6808b0a843a2814f206202c402985610706070436b8beb172a4804338811d014a01149b6800a808b1ac42b08530802f208c13b8027002e0a044b183188013011c0048823066d0026004853d1df2184c41180450082011c70d8dfd096a12440754047904600a2022c05b00130024411807880133fc44118008807f05a410181d68067049c00e402f8b1a0f1a00ec01d0066079401781fd03d6258c2a8819b0dde0c7444782b9029a13443c4878b0ce2187c7808f050746450c1bf855f03b23ccc27782192036053c8dc4033807e00cc0cd403f803a07ac159888f0f121d6c78080df07460e0c2b08045038a00fc3a292010072427a022c01d03d60ba415986e90436104a01fc2b3003a07ac44787891e020e8c3fa802f03fa19bc08a4033805e054c0fe402f803a07ac177903f0f123c041d1801d03d60bbc18e803d0cbe0d9434b81d900ce078c0198beb17ce066c30f802e806714e400e81eb05de04a4019819b05720dfc2af829709de11b431c4033803a07ac36881e4803b00cc19786e11fd60ccc12781fd066207140348087040600746fe403380660a6401f80450dba4e5a022d127049e0c84019829906f6066c0f2939d0dc20714240821b010e011404981f11a5e418c3cc40459fb6187c0008648807f00cc14c819b03fa030c1389127049e00fc0f286e122ee0c8406181fd06f6066c1b6875d0ebe4f9c3ba8c5307c60cc404981c5099207c4962403f86da158436e81cb172a187c316917101be19c47fb81e30ebe113c3ba81ff02560ae2019d1270336036c0ee824f00660c841228ddd01ce361a01dc03b1c4e08fc307826d032e0a349bd872d1e0a450c03782c8807700a401d803f0519010e000864a807f002c88c802904ee0c8405d8377037209dc01f865f0cd20b2405d81b9047e133c9b58288807f08fc01f80431cde0a44145833e80871a7c71d81b505220cfa01fce770c8a18cc3178189053500ee177824916da0d3a01bc31d064209da019c155053100c6019834f0062208c12780b31fda0d3c117820305da37f48008d5a806300cc01883568067108c04d4031869e07741d681731fda3774176822e805f037c193402d8aa20dac3c4878b106e1c8478291470d9219d42ec862100571ae435d91910aed009e35f80170032458404d40198032005c013834f00560c64138835700720954070805880570d3c1c0803904aa0d5c01586d90c6e18d47ee80dd242a09bc02c402b807209541ab84bd04ed009e00b801902a600e412a83570632009c1be85b104ed009e18c86d701da009c286822f25761e62013c35701b61f3c13b40198542005e7f88252802b1154136401388aa05e2007c001001e004c05a80530136049c22a8dbd0986357a007c26d001e014c0d984410136054c1aa400f801e09b4000843b06ca12ec24282e10136025c19a931f268a0154045400f800e003c0298507002a0e6423f801704da40fc3c4878b1e021c8493d81cd051e00bc0d08963085207840bc4017801e014c000801508aa0ff405a8b850e4a1c3c3d8810d083201fc0b14015800e003c0f581e3038a0ca422a8053000200540468ea4802b000498f93451ea642d4361400f800e002604d84b500820cdc70d4007a24e000404d86e10c9618240078009000e078c009c4551c41003e0d385a30389002600086e100120e8418d864b0c12026c007912d0901003e37091112446015a004c0010dc2192c304843f08ae0944034400188ba004c04d8461001e1024000800908a21b8400a882306ba00641bc907f002e0c6c01380870416010c16887aa804f00746fe8483014e042c1b78155061d00768568d4280330bdc0768da6802f208c028863d01c50056007845d0026026c23080010012115c00a80a9084a021c1ad86e122d20d340158d15008a0a9a00ac00f08c2117400480010026115c3708451002a07748b4836306f2154c17b876e802b026c6ad8e850032130c9df8015010e069c0e2820b0b160dec06980f307dd005604d8d3f021a3434386801f024e1eb427e81e3052a34f400e83b7042605d41fb84cd1a81004e893800f88c21174004800100260054014809b096a005c007835f1c5e114431f864107263c9c3c4878f01523c043878711021a034c043859b08e1003e230845d0012000400980150052026c25a801700620e4c3c7802d08c2117400480010026005401480170062026c25a84510c7e0e4c3c5878f0e92009c007840106fe021ca1680d501a60b5c16c821904de096412d81f30b6600dc1b5858701b218942f7880503761c22018c09b0dae18d425a8211230e49bc6fe801107ea029a016c09b096a1d243d88043066e00c4547802c8063021c1018259043201da016c13b02d2154427e93730299009e04d84b5072a0e2c3c4878f1e021c3c2388b6d051e3cdc124401788c20024027845d00261184014809b0012) (ReplayFast.packedGroup 5 0x20c00e82a10cda2e1477585010d5e048404684a507f20f2c011401b801e0e6401c801b003a0b6c19b83ad2681006e0078039002201041b2839907161e24780801921461e2c7828721170a3bac0e6828f0027048415b400f801e004c00e836500364ebc00b401b80260074007836512ee06dc00c80250a020cd41c8924312f64bbc3c4878b0b6a197c3b881f70e421aac0e68671015e02ac006c7211dd606dc0928709110e1e542fe80630c2220540064013801e004c36b82db002e2db400d80218042064a00dc00f05b6006c009400f80261b5c0cb8019001e0a341bb8027002e033c06e91d11966445c39686710c3e1dac19084cf017200048dd81190c8e0d2c099937701e1009e00780130dae009419a8029003a065c146837723a24e24396400f8026006400d8029003a009c14b800e804f004c36b8197003600a400e81b7066a0064280837104ea002c0088c2d009620ec32f86630e423c1438486ab0d7617f44a38b8508de00ac2e7868e80371b5c0034013804e004c15080068027006427e8027002e00dc0008013006a192c324802f0c12000400c80390236006c3528c3b06be19ac7ec81fa806b00dc0008027007a00d401d403d804e00be1d681731bd1004e01b8001004e00642c78013005e00ee00b8019007211b401e8351001604d46a3803a807b2db404e40378032009c01b86a50cbe01bc00b8467003900de01b86e5028a100c1cb403780020f0c062402780321404030865f0052007402186090d7a20cc77b84888027000420f4007802e004c3c4929d000e00744118013004e1eac00c801704da454411f81f9099d009e003803d0039004e003801d104600647ab8771004e065c01b817105d201bc00080131c4100de411819706ca00dc00b837f007e00442a5815b06260864018801302f20ff4200827908723cca01fc823003201bc411801903f21002013c771000e007400b83e3004d00f6411803180de0062013c823003202840084007802e06dc0e3812722220c845ad85f10e3e4554003802700620654491819706e21dec14380bc806311743708771106e197c00b86490c3e00c401f82cd058900c61f183710aa21b2c008867107f5009e0e38001087e033401886e11ab6017422a8d76800f071c01380310dc23f740034031838e003a013c0170642049c5ad865f0c36108c1c48018802f01141ab8017030e01141ab80171046093c1a780b3004e203c1654027802e00c404d802707d21b8404c4017808a0d5c0138253013609dc00c8539002e0d3c1778037007a1b44491865f00220074783855f0272050406583e8802f01141ab802704a609dc04d840b04ae)) (q (ReplayFast.packedGroup 4 0x5c019801d017a0a940438222800b000c411800505ee03b48938fed002e002400080f92586048a004c0031fda208c00282f701da035c6c340058862000e0048017000a003c1028019000601fc000934523f242d411b40038012005c00783990082386c0018d1480130014005828d001e0e64004820502f6021c0198337080d002e002800d032e0ddc00c91d10e5a1c84782800b005200749458eeb039a004c136400b800a00340cb837723a21cb4390800f040a002c00c8017070a021c888801d0036000400a8d1b0022471471a401b800a00340cb837723a21cb4390911100620072008c1d51dda0d7c802400d800a003c10286d7007200442e5913708220662002c00f00320d94020839907161e243c587211e0a00340dc8b6d03ee005c2808029003a2e1477581cd232204bc09280ab0d761ae49b485b50cbe1c2404285fd16ca184404688111a2200142ac400d801e01041b2839907161e2c78287210f121dc400d801900420c5c0c98009003a007c04881b7170a3bac0e691910d761ae400b82970e1204bc05585b50cc600442fe800d0cfa00aa010c00f00820d941cc838b0046007416d80090041008e3c587210f120d940db8b8503ee00b2010c01716da008400dc0390dae0d94007801900820e641c5878b0e42006c0048beb022a) (q (ReplayFast.packedGroup 2 0x26001800d224e0022002c003224e0014001801700660034007835b0dc2440c008820b01ae021c1524011800a005c00e8003001e444438f8f0106b61b841cf836323a1003e0068005003a005c001800901820de4888871f01460c8417682d1041500367f680028017000c82383450012089c0604009800a) (ReplayFast.packedGroup 1 0xa0004003857d0005001e2818002800b1b7c001c003000a061c0018fed0012014c002800b000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30490 : (runProg 6 (evenMask 217) (s30490,get4 s30490 0) p30490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 51] [12] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h27 h39 h46 h62 h64 h80 h88 h91 h100 h103 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u90 := (R u26 Z1307 26)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u26 Z1507 26) 29) 62)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u25 := (R u29 (R u27 (R u26 Z1255 26) 27) 29)
  have good : Claims4 f s30490 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z5081,Z883,Z883⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6316 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2708 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z146 8),Z4126,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u93 Z1083 93),Z5306,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2145,Z6508,Z2145,Z2145⟩,⟨(R u124 Z3026 124),(R Z7500 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u8 Z369 8),Z4316,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R u26 (R Z1328 u25 25) 26) u30 30),Z5720,(R (R u26 (R Z1328 u25 25) 26) u30 30),(R (R u26 (R Z1328 u25 25) 26) u30 30)⟩,⟨(R u124 Z2284 124),(R (R Z6733 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3351⟩,⟨⟨Z569,Z4676,Z569,Z569⟩,⟨(R u93 Z1594 93),Z6108,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z7057,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3856,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z968,Z5114,Z968,Z968⟩,⟨Z1957,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1957,Z1957⟩,⟨(R u39 Z2801 39),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z227 65),Z4190,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1138,Z5368,Z1138,Z1138⟩,⟨Z2184,Z6560,Z2184,Z2184⟩,⟨(R u124 Z3094 124),(R Z7633 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z459,Z4379,Z459,Z459⟩,⟨(R u27 (R u26 Z1416 26) 27),Z5856,(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R u109 Z2319 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3452⟩,⟨⟨Z601,Z4921,Z601,Z601⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6146 u116 116),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z7106 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,Z5194,Z997,Z997⟩,⟨(R u39 Z1989 39),Z6420,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2880 120),(R (R Z7445 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z291,Z4231,Z291,Z291⟩,⟨Z1161,Z5430,Z1161,Z1161⟩,⟨Z2212,Z6604,Z2212,Z2212⟩,⟨Z3228,(R (R Z7674 u88 88) u116 116),Z3228,Z3228⟩⟩,⟨⟨Z503,Z4529,Z503,Z503⟩,⟨(R u93 Z1484 93),(R Z5984 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R Z6827 u88 88),Z2382,Z2382⟩,Z3500⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4959,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1736 u36 36),Z6208,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2553 113),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4080,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,Z5230,Z1023,Z1023⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z6464 u88 88),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u62 Z2952 62),(R (R Z7470 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u39 Z320 39),Z4280,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1203,Z5535,Z1203,Z1203⟩,⟨Z2249,(R Z6658 u116 116),Z2249,Z2249⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7781 u64 64),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z539,Z4600,Z539,Z539⟩,⟨(R (R Z1552 u90 90) u126 126),(R (R Z6042 u16 16) u80 80),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u109 Z2424 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3540⟩,⟨⟨(R Z746 u16 16),Z5023,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u100 Z1846 100),Z6280,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2612 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3797,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z921,Z5088,Z921,Z921⟩,⟨(R Z1920 u103 103),(R (R Z6324 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,(R (R Z7409 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z165 u36 36),Z4135,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1098,Z5321,Z1098,Z1098⟩,⟨Z2152,Z6524,Z2152,Z2152⟩,⟨(R u124 Z3033 124),(R Z7516 u116 116),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4328,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u27 Z1368 27),Z5737,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u45 Z2302 45),(R Z6742 u116 116),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3366⟩,⟨⟨Z579,Z4706,Z579,Z579⟩,⟨Z1611,Z6120,Z1611,Z1611⟩,⟨(R u49 Z2502 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z984 u91 91),Z5143,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1966,(R Z6354 u88 88),Z1966,Z1966⟩,⟨(R u39 Z2806 39),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z247,Z4195,Z247,Z247⟩,⟨(R Z1143 u88 88),Z5389,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2188,Z6570,Z2188,Z2188⟩,⟨(R u124 Z3101 124),(R (R Z7637 u88 88) u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z472,Z4399,Z472,Z472⟩,⟨(R u26 Z1424 26),Z5902,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2323 109),(R Z6794 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3458⟩,⟨⟨Z611,Z4928,Z611,Z611⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6156,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z7120,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4051,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1002,Z5207,Z1002,Z1002⟩,⟨(R u39 Z1999 39),Z6432,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R Z7451 u16 16) u80 80),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z295 u72 72),Z4235,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1173,Z5459,Z1173,Z1173⟩,⟨Z2225,Z6616,Z2225,Z2225⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7683 u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z509 u90 90),Z4533,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1488 93),Z6000,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),(R Z6838 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3512⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4968,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u100 Z1753 100),Z6228,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2557 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1039 u116 116),Z5262,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u45 Z2096 45),(R (R Z6469 u88 88) u116 116),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R (R Z7476 u16 16) u80 80) u116 116),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4288,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u8 Z1209 8),Z5552,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R Z6672 u64 64) u116 116),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3319⟩,⟨⟨Z547,Z4619,Z547,Z547⟩,⟨(R u29 Z1556 29),Z6068,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6952,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3563⟩,⟨⟨(R Z771 u80 80),Z5041,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u100 Z1853 100),(R (R Z6296 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2616 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z931 u90 90),Z5096,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1937,(R (R Z6332 u16 16) u80 80),Z1937,Z1937⟩,⟨(R Z2757 u56 56),(R (R Z7416 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z181,Z4164,Z181,Z181⟩,⟨Z1108,Z5331,Z1108,Z1108⟩,⟨(R Z2159 u46 46),Z6536,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3079 124),(R (R Z7572 u88 88) u116 116),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4349,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1380 27),Z5797,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u45 Z2310 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3397⟩,⟨⟨(R Z586 u16 16),Z4906,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6130,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z5164,Z989,Z989⟩,⟨Z1972,(R Z6397 u64 64),Z1972,Z1972⟩,⟨(R u120 Z2818 120),(R (R Z7434 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u8 Z260 8),Z4209,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R Z1147 u88 88),Z5403,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2197,Z6584,Z2197,Z2197⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7659 u64 64) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u26 Z478 26),Z4418,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u124 Z1457 124),Z5946,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2328 109),Z6807,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3464⟩,⟨⟨(R Z616 u80 80),Z4936,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6173 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7176 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4058,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1006,Z5215,Z1006,Z1006⟩,⟨Z2030,(R Z6448 u64 64),Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4252,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1193,Z5480,Z1193,Z1193⟩,⟨Z2237,(R Z6632 u116 116),Z2237,Z2237⟩,⟨Z3260,(R (R Z7722 u64 64) u116 116),Z3260,Z3260⟩⟩,⟨⟨(R u27 Z515 27),Z4549,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u93 Z1493 93),Z6016,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6886 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3528⟩,⟨⟨Z715,Z4974,Z715,Z715⟩,⟨Z1765,(R Z6248 u88 88),Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R Z7227 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4102,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z5279,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2116 109),(R Z6478 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,(R (R Z7481 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z352 u103 103),Z4293,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u8 Z1218 8),Z5566,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2272,Z6692,Z2272,Z2272⟩,Z3325⟩,⟨⟨Z560,Z4653,Z560,Z560⟩,⟨(R u29 (R u27 Z1566 27) 29),(R Z6080 u116 116),(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨Z2469,Z6992,Z2469,Z2469⟩,Z3572⟩,⟨⟨Z776,Z5058,Z776,Z776⟩,⟨(R u100 Z1862 100),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7336 u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z5106,Z936,Z936⟩,⟨(R Z1946 u46 46),(R (R Z6340 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2773 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z188 u72 72),Z4171,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1119 u30 30),Z5339,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2178,Z6544,Z2178,Z2178⟩,⟨(R u124 Z3085 124),(R Z7611 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4366,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 (R Z1384 u25 25) 27),Z5810,(R u27 (R Z1384 u25 25) 27),(R u27 (R Z1384 u25 25) 27)⟩,⟨(R u109 Z2315 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3432⟩,⟨⟨Z593,Z4914,Z593,Z593⟩,⟨(R (R Z1653 u80 80) u88 88),Z6138,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R Z7094 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,Z5178,Z993,Z993⟩,⟨Z1976,Z6412,Z1976,Z1976⟩,⟨(R Z2839 u103 103),(R (R (R Z7438 u16 16) u80 80) u116 116),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z267,Z4219,Z267,Z267⟩,⟨Z1152,Z5422,Z1152,Z1152⟩,⟨Z2206,Z6593,Z2206,Z2206⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z7669 u88 88),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z492,Z4525,Z492,Z492⟩,⟨(R u29 Z1474 29),Z5968,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),(R Z6818 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3489⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4951,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1730,(R Z6188 u88 88),Z1730,Z1730⟩,⟨(R u49 Z2529 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4066,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1010,Z5224,Z1010,Z1010⟩,⟨(R u8 Z2045 8),(R Z6456 u88 88),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2934 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4260,(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨(R Z1198 u88 88),Z5494,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2241,Z6645,Z2241,Z2241⟩,⟨(R u124 Z3297 124),(R Z7748 u116 116),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u27 Z520 27),Z4593,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u93 Z1499 93),Z6032,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3534⟩,⟨⟨(R Z721 u80 80),Z5006,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u100 Z1800 100),Z6264,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2586 49),(R Z7291 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4119,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z5293,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2136,(R (R Z6489 u64 64) u88 88),Z2136,Z2136⟩,⟨(R u27 Z3017 27),(R Z7489 u88 88),(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨(R u8 Z360 8),Z4310,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1321 26),Z5576,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u100 Z2279 100),(R Z6708 u64 64),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3333⟩,⟨⟨(R Z564 u91 91),Z4671,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1581 93),(R Z6100 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2484 u80 80),(R Z7021 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5067,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z6310 u16 16) u80 80),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),(R Z7382 u64 64),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3774,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z894 26),Z5082,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u109 Z1905 109),(R (R Z6317 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z147 8),Z4128,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1091,Z5313,Z1091,Z1091⟩,⟨Z2146,(R Z6512 u116 116),Z2146,Z2146⟩,⟨(R u124 Z3028 124),(R Z7501 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u8 Z372 8),Z4325,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R u26 (R Z1329 u25 25) 26) u30 30),Z5724,(R (R u26 (R Z1329 u25 25) 26) u30 30),(R (R u26 (R Z1329 u25 25) 26) u30 30)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6735,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3352⟩,⟨⟨Z573,Z4689,Z573,Z573⟩,⟨(R u93 Z1595 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5139,Z969,Z969⟩,⟨Z1961,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1961,Z1961⟩,⟨Z2802,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z232 65),Z4191,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1139,Z5372,Z1139,Z1139⟩,⟨Z2185,Z6561,Z2185,Z2185⟩,⟨(R u124 Z3097 124),(R Z7634 u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u26 Z462 26),Z4380,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u27 Z1418 27),Z5874,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2320 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3454⟩,⟨⟨Z605,Z4922,Z605,Z605⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6148 u116 116),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R Z7107 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,Z5199,Z998,Z998⟩,⟨(R u39 Z1994 39),Z6424,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R Z7446 u16 16) u80 80),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z292,Z4232,Z292,Z292⟩,⟨Z1167,Z5455,Z1167,Z1167⟩,⟨Z2214,(R Z6606 u116 116),Z2214,Z2214⟩,⟨Z3229,(R (R Z7675 u88 88) u116 116),Z3229,Z3229⟩⟩,⟨⟨(R Z506 u90 90),Z4530,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u93 Z1485 93),Z5988,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4960,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u100 Z1749 100),Z6216,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2554 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4087,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1029,Z5234,Z1029,Z1029⟩,⟨Z2083,(R Z6465 u88 88),Z2083,Z2083⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R Z7471 u16 16) u80 80),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z340,Z4285,Z340,Z340⟩,⟨(R u8 Z1204 8),Z5536,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2255,(R Z6660 u116 116),Z2255,Z2255⟩,⟨(R u124 Z3309 124),(R (R Z7807 u64 64) u116 116),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z542,Z4602,Z542,Z542⟩,⟨Z1553,Z6052,Z1553,Z1553⟩,⟨Z2435,(R (R Z6944 u16 16) u80 80),Z2435,Z2435⟩,Z3543⟩,⟨⟨(R Z747 u16 16),Z5024,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u100 Z1848 100),Z6284,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2613 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,Z5091,Z922,Z922⟩,⟨Z1924,(R (R (R Z6326 u16 16) u80 80) u116 116),Z1924,Z1924⟩,⟨(R u62 Z2742 62),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z175,Z4146,Z175,Z175⟩,⟨Z1099,Z5322,Z1099,Z1099⟩,⟨Z2156,Z6528,Z2156,Z2156⟩,⟨Z3037,(R Z7521 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4343,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u27 Z1369 27),Z5738,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 Z2303 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3392⟩,⟨⟨Z580,Z4707,Z580,Z580⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z6122 u88 88),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u49 Z2505 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,Z5147,Z985,Z985⟩,⟨Z1968,Z6362,Z1968,Z1968⟩,⟨(R u39 Z2807 39),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u8 Z249 8),Z4198,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1144 u88 88),Z5397,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2189,Z6572,Z2189,Z2189⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7639 u88 88),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u26 Z473 26),Z4402,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1425 26),Z5910,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2324 109),Z6795,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3460⟩,⟨⟨(R Z613 u80 80),Z4930,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z7128,Z2522,Z2522⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,Z5208,Z1003,Z1003⟩,⟨(R u39 Z2001 39),Z6436,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4236,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1186,Z5463,Z1186,Z1186⟩,⟨Z2231,Z6620,Z2231,Z2231⟩,⟨(R Z3237 u61 61),(R (R Z7684 u64 64) u88 88),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z510 u90 90),Z4534,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u93 Z1489 93),Z6004,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6839,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3521⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4970,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1755,(R (R Z6233 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R Z7203 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5263,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2107,(R (R Z6470 u88 88) u116 116),Z2107,Z2107⟩,⟨(R u124 Z2975 124),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4290,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1212,Z5553,Z1212,Z1212⟩,⟨(R (R Z2268 u36 36) u60 60),Z6676,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3320⟩,⟨⟨Z551,Z4620,Z551,Z551⟩,⟨(R u29 Z1557 29),Z6072,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6971 u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3564⟩,⟨⟨(R Z772 u80 80),Z5042,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u100 Z1855 100),(R (R Z6298 u16 16) u80 80),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2617 113),(R Z7320 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z5097,Z932,Z932⟩,⟨Z1940,(R (R Z6334 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u120 Z2763 120),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u100 Z182 100),Z4167,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1111,Z5333,Z1111,Z1111⟩,⟨(R Z2161 u46 46),Z6538,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3081 124),(R (R Z7577 u64 64) u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z429 u25 25),Z4350,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u27 (R Z1381 u25 25) 27),Z5801,(R u27 (R Z1381 u25 25) 27),(R u27 (R Z1381 u25 25) 27)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6780 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3399⟩,⟨⟨(R Z588 u16 16),Z4907,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6132,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,Z5172,Z990,Z990⟩,⟨Z1973,(R Z6402 u88 88),Z1973,Z1973⟩,⟨(R u120 Z2820 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u8 Z261 8),Z4210,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1148,Z5407,Z1148,Z1148⟩,⟨Z2198,Z6586,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7666 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z481,Z4518,Z481,Z481⟩,⟨(R u124 Z1458 124),Z5956,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2356 109),Z6810,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3465⟩,⟨⟨(R Z617 u80 80),Z4938,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6178,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4060,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1007,Z5216,Z1007,Z1007⟩,⟨(R u39 Z2032 39),(R Z6449 u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2927 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z300,Z4254,Z300,Z300⟩,⟨(R Z1195 u88 88),Z5488,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2238,Z6636,Z2238,Z2238⟩,⟨Z3261,Z7734,Z3261,Z3261⟩⟩,⟨⟨Z516,Z4550,Z516,Z516⟩,⟨(R u93 Z1496 93),Z6020,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6889 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3530⟩,⟨⟨(R Z718 u80 80),Z4978,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u39 Z1783 39),Z6252,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2577 49),(R Z7231 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1056 29),Z5280,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z2121 109),(R Z6480 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3011,(R (R Z7484 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u8 Z354 8),Z4294,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1223 u56 56),Z5567,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6696,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3327⟩,⟨⟨(R Z561 u91 91),Z4654,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1567 29),Z6084,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2475,Z6994,Z2475,Z2475⟩,Z3574⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5059,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R (R Z6304 u16 16) u80 80) u88 88),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R Z2651 u36 36) u56 56),(R (R Z7342 u64 64) u88 88),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z5108,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1948 u46 46),(R (R Z6341 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2776 120),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4172,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1121 u30 30),Z5364,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2179,(R Z6548 u116 116),Z2179,Z2179⟩,⟨(R u124 Z3088 124),(R Z7617 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4367,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z5838,Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3433⟩,⟨⟨Z594,Z4915,Z594,Z594⟩,⟨(R Z1654 u88 88),Z6140,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2513 113),(R Z7095 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z994,Z5182,Z994,Z994⟩,⟨(R u39 Z1983 39),Z6414,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2868 120),(R (R Z7439 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z281,Z4220,Z281,Z281⟩,⟨Z1154,Z5424,Z1154,Z1154⟩,⟨Z2209,Z6596,Z2209,Z2209⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z7671 u88 88),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z496,Z4526,Z496,Z496⟩,⟨(R u29 Z1475 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2362 109),(R Z6821 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3495⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4952,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1733 u36 36),Z6192,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2530 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4068,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1014,Z5226,Z1014,Z1014⟩,⟨(R u100 Z2067 100),(R Z6458 u88 88),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u113 Z2939 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4270,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1199 u88 88),Z5498,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2242,Z6648,Z2242,Z2242⟩,⟨(R u120 Z3298 120),Z7750,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4595,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u93 Z1528 93),Z6036,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3536⟩,⟨⟨Z722,Z5007,Z722,Z722⟩,⟨(R u100 Z1801 100),Z6268,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2588 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z5297,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2138,(R (R Z6492 u64 64) u88 88),Z2138,Z2138⟩,⟨(R u27 Z3018 27),Z7490,(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨(R u8 Z363 8),Z4311,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1322 26),Z5580,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u124 Z2280 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3335⟩,⟨⟨Z565,Z4672,Z565,Z565⟩,⟨(R u93 Z1582 93),Z6102,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2485 u80 80),(R (R Z7038 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5068,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z6312 u16 16) u80 80),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u49 Z2682 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z897 26),Z5083,(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u109 Z1906 109),(R (R Z6320 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z152 8),Z4130,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1095,Z5316,Z1095,Z1095⟩,⟨Z2150,Z6516,Z2150,Z2150⟩,⟨(R u124 Z3030 124),(R (R Z7506 u88 88) u116 116),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4326,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R u26 (R Z1330 u25 25) 26) u30 30),Z5732,(R (R u26 (R Z1330 u25 25) 26) u30 30),(R (R u26 (R Z1330 u25 25) 26) u30 30)⟩,⟨(R u124 Z2287 124),(R Z6736 u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3357⟩,⟨⟨Z574,Z4691,Z574,Z574⟩,⟨(R Z1604 u91 91),Z6114,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u49 Z2495 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z972,Z5141,Z972,Z972⟩,⟨Z1962,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1962,Z1962⟩,⟨(R u39 Z2804 39),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z233 65),Z4192,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,Z5383,Z1140,Z1140⟩,⟨Z2186,Z6564,Z2186,Z2186⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7635 u88 88),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u26 Z465 26),Z4386,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u27 Z1419 27),Z5886,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2321 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3455⟩,⟨⟨Z606,Z4923,Z606,Z606⟩,⟨Z1659,Z6152,Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R (R Z7112 u88 88) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5202,Z999,Z999⟩,⟨(R u39 Z1996 39),(R Z6426 u116 116),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z293,Z4233,Z293,Z293⟩,⟨Z1171,Z5457,Z1171,Z1171⟩,⟨Z2215,(R Z6608 u116 116),Z2215,Z2215⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7676 u88 88) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z507,Z4531,Z507,Z507⟩,⟨(R u93 Z1486 93),Z5992,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6831,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4961,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u100 Z1750 100),Z6220,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2555 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5259,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u45 Z2084 45),(R Z6466 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2963 62),(R (R Z7472 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z343,Z4286,Z343,Z343⟩,⟨Z1206,Z5537,Z1206,Z1206⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z6664 u116 116),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,Z3317⟩,⟨⟨Z543,Z4603,Z543,Z543⟩,⟨(R u29 (R u27 Z1554 27) 29),(R Z6056 u88 88),(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨Z2440,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2440,Z2440⟩,Z3546⟩,⟨⟨(R Z748 u16 16),Z5028,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u100 Z1849 100),Z6288,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2614 113),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z925,Z5093,Z925,Z925⟩,⟨Z1934,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1934,Z1934⟩,⟨(R u62 Z2751 62),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u100 Z176 100),Z4147,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1102,Z5326,Z1102,Z1102⟩,⟨(R Z2157 u46 46),(R Z6532 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3042,(R (R Z7556 u64 64) u116 116),Z3042,Z3042⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4345,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u27 Z1370 27),Z5742,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u45 Z2305 45),(R Z6752 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3393⟩,⟨⟨Z581,Z4708,Z581,Z581⟩,⟨(R (R Z1628 u30 30) u64 64),(R Z6124 u88 88),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R Z986 u91 91),Z5159,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1969,Z6366,Z1969,Z1969⟩,⟨(R u120 Z2815 120),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u8 Z251 8),Z4199,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1145 u88 88),Z5398,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2191,(R Z6578 u116 116),Z2191,Z2191⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R Z7642 u64 64) u88 88),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4403,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1427 26),Z5914,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2325 109),(R Z6800 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3462⟩,⟨⟨(R Z614 u80 80),Z4931,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6168 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7157 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,Z5211,Z1004,Z1004⟩,⟨(R u39 Z2002 39),Z6440,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2895 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z297 u72 72),Z4250,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1190,Z5474,Z1190,Z1190⟩,⟨Z2235,Z6624,Z2235,Z2235⟩,⟨Z3258,(R (R Z7686 u64 64) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R Z511 u90 90),Z4535,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u93 Z1490 93),(R Z6008 u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),(R Z6862 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3525⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4972,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1756,(R (R Z6236 u16 16) u80 80),Z1756,Z1756⟩,⟨(R Z2574 u116 116),(R Z7215 u88 88),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5267,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u109 Z2110 109),(R (R Z6472 u88 88) u116 116),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4291,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u8 Z1213 8),Z5554,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u100 Z2270 100),Z6680,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3321⟩,⟨⟨Z556,Z4651,Z556,Z556⟩,⟨(R u29 (R u27 Z1564 27) 29),Z6074,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6981 u64 64) u88 88),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3566⟩,⟨⟨(R Z773 u80 80),Z5046,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u100 Z1857 100),(R (R Z6300 u16 16) u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2626 u116 116),(R Z7331 u64 64),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z933 u90 90),Z5101,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1943,(R (R Z6336 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u120 Z2764 120),(R (R Z7419 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u100 Z183 100),Z4168,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1114,Z5334,Z1114,Z1114⟩,⟨Z2170,Z6540,Z2170,Z2170⟩,⟨(R u124 Z3082 124),(R Z7582 u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4351,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 (R Z1382 u25 25) 27),Z5802,(R u27 (R Z1382 u25 25) 27),(R u27 (R Z1382 u25 25) 27)⟩,⟨(R u109 Z2313 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3403⟩,⟨⟨(R Z590 u16 16),Z4910,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1639,Z6134,Z1639,Z1639⟩,⟨(R u113 Z2510 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z991,Z5173,Z991,Z991⟩,⟨Z1974,(R Z6404 u88 88),Z1974,Z1974⟩,⟨(R u120 Z2822 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u8 Z262 8),Z4211,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1149,Z5411,Z1149,Z1149⟩,⟨Z2199,Z6588,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7667 u88 88) u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z486,Z4519,Z486,Z486⟩,⟨(R u124 Z1459 124),Z5960,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2357 109),(R Z6812 u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3467⟩,⟨⟨Z618,Z4941,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6184,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3679⟩⟩,⟨⟨⟨Z88,Z4062,Z88,Z88⟩,⟨Z1008,Z5217,Z1008,Z1008⟩,⟨(R u39 (R u8 Z2034 8) 39),(R Z6452 u88 88),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u113 Z2928 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4256,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1196 u88 88),Z5489,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2239,Z6640,Z2239,Z2239⟩,⟨Z3263,Z7739,Z3263,Z3263⟩⟩,⟨⟨(R u27 Z518 27),Z4551,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u93 Z1497 93),Z6024,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3531⟩,⟨⟨(R Z719 u80 80),Z5003,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1789 u36 36),Z6256,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2578 49),(R Z7235 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),Z5284,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z2122 109),(R Z6484 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u27 Z3012 27),(R (R Z7486 u16 16) u80 80),(R u27 Z3012 27),(R u27 Z3012 27)⟩⟩,⟨⟨(R u8 Z356 8),Z4296,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1299 93),Z5571,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u100 Z2277 100),(R Z6700 u64 64),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3328⟩,⟨⟨(R Z562 u91 91),Z4655,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1568 29),Z6088,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2478,(R Z7008 u64 64),Z2478,Z2478⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5062,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z6308 u16 16) u80 80),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R Z2652 u36 36) u60 60),(R Z7352 u64 64),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z944 27),Z5109,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R Z1949 u46 46),(R (R Z6342 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2785 u126 126),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z218,Z4187,Z218,Z218⟩,⟨Z1127,Z5366,Z1127,Z1127⟩,⟨Z2182,Z6552,Z2182,Z2182⟩,⟨(R u124 Z3090 124),(R (R Z7622 u64 64) u116 116),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4368,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 (R u26 Z1414 26) 27),Z5842,(R u27 (R u26 Z1414 26) 27),(R u27 (R u26 Z1414 26) 27)⟩,⟨(R u109 Z2317 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3434⟩,⟨⟨Z595,Z4916,Z595,Z595⟩,⟨(R Z1655 u80 80),Z6142,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),Z7096,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z995,Z5186,Z995,Z995⟩,⟨(R u39 Z1984 39),Z6416,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2869 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z282,Z4227,Z282,Z282⟩,⟨Z1155,Z5425,Z1155,Z1155⟩,⟨Z2210,(R Z6597 u64 64),Z2210,Z2210⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z7672 u64 64) u88 88),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z498,Z4527,Z498,Z498⟩,⟨(R u29 Z1480 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2364 109),(R Z6822 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3496⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4955,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1734 u36 36),Z6196,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2531 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4078,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1017,Z5228,Z1017,Z1017⟩,⟨(R u120 (R u100 Z2068 100) 120),(R Z6460 u88 88),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨Z2942,(R (R (R Z7468 u16 16) u80 80) u116 116),Z2942,Z2942⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4272,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1200,Z5502,Z1200,Z1200⟩,⟨Z2243,(R Z6652 u64 64),Z2243,Z2243⟩,⟨(R u120 Z3299 120),(R Z7753 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u27 Z528 27),Z4596,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u93 Z1529 93),Z6040,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3538⟩,⟨⟨Z724,Z5011,Z724,Z724⟩,⟨(R Z1817 u103 103),(R Z6272 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3733⟩⟩,⟨⟨⟨Z139,Z4122,Z139,Z139⟩,⟨(R u93 Z1077 93),Z5298,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2140,Z6496,Z2140,Z2140⟩,⟨(R u27 Z3019 27),(R Z7495 u116 116),(R u27 Z3019 27),(R u27 Z3019 27)⟩⟩,⟨⟨(R u8 Z365 8),Z4312,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u26 Z1323 26),Z5718,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6720,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3337⟩,⟨⟨Z567,Z4673,Z567,Z567⟩,⟨(R u93 Z1583 93),Z6104,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2486 u80 80),(R Z7052 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5072,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6313 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2688 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3794,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z906,Z5087,Z906,Z906⟩,⟨(R u109 Z1917 109),(R (R Z6321 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,(R (R Z7408 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z158 8),Z4134,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1096,Z5320,Z1096,Z1096⟩,⟨Z2151,Z6520,Z2151,Z2151⟩,⟨(R u124 Z3031 124),(R (R Z7511 u64 64) u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4327,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R u26 Z1333 26) u30 30),Z5733,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6737,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3359⟩,⟨⟨Z575,Z4705,Z575,Z575⟩,⟨Z1606,Z6118,Z1606,Z1606⟩,⟨(R u49 Z2497 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z983 u91 91),Z5142,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1963,Z6350,Z1963,Z1963⟩,⟨Z2805,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2805,Z2805⟩⟩,⟨⟨Z244,Z4194,Z244,Z244⟩,⟨(R Z1142 u88 88),Z5385,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2187,(R Z6568 u64 64),Z2187,Z2187⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7636 u88 88),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u26 Z471 26),Z4395,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u27 Z1421 27),Z5890,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2322 109),Z6793,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3456⟩,⟨⟨Z607,Z4926,Z607,Z607⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6154,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4050,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,Z5203,Z1001,Z1001⟩,⟨(R u39 Z1998 39),(R Z6428 u116 116),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R (R Z7450 u16 16) u80 80),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z294 u72 72),Z4234,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1172,Z5458,Z1172,Z1172⟩,⟨Z2224,Z6614,Z2224,Z2224⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7677 u64 64) u88 88) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z508 u90 90),Z4532,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u93 Z1487 93),Z5996,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R Z6833 u116 116),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3508⟩,⟨⟨Z671,Z4965,Z671,Z671⟩,⟨(R u100 Z1752 100),Z6224,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2556 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5261,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u45 Z2089 45),(R Z6468 u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R Z347 u72 72),Z4287,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u8 Z1207 8),Z5541,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z6668 u116 116),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3318⟩,⟨⟨Z545,Z4604,Z545,Z545⟩,⟨(R u29 Z1555 29),Z6064,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6947 u88 88),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3551⟩,⟨⟨Z750,Z5037,Z750,Z750⟩,⟨(R u100 Z1851 100),(R (R Z6294 u16 16) u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2615 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3808,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z930 u90 90),Z5095,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1936,(R (R Z6330 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u62 Z2754 62),(R (R Z7412 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u100 Z177 100),Z4148,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1107,Z5329,Z1107,Z1107⟩,⟨(R Z2158 u46 46),Z6534,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3051 u91 91),(R Z7570 u88 88),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u1 Z408 1),Z4347,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1377 27),Z5746,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u45 Z2306 45),(R Z6767 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3395⟩,⟨⟨Z585,Z4904,Z585,Z585⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z6128,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z988 u91 91),Z5160,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1971,(R Z6378 u116 116),Z1971,Z1971⟩,⟨(R u120 Z2817 120),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u8 Z258 8),Z4200,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1146,Z5402,Z1146,Z1146⟩,⟨Z2194,(R Z6580 u116 116),Z2194,Z2194⟩,⟨(R u124 (R Z3104 u116 116) 124),(R Z7645 u88 88),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u26 Z476 26),Z4404,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1456,Z5942,Z1456,Z1456⟩,⟨(R u109 Z2326 109),(R Z6806 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3463⟩,⟨⟨Z615,Z4932,Z615,Z615⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6172,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7169 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,Z5213,Z1005,Z1005⟩,⟨(R u39 Z2003 39),(R Z6445 u64 64),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u49 Z2907 49),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z298,Z4251,Z298,Z298⟩,⟨Z1192,Z5476,Z1192,Z1192⟩,⟨Z2236,(R Z6628 u64 64),Z2236,Z2236⟩,⟨Z3259,Z7688,Z3259,Z3259⟩⟩,⟨⟨Z512,Z4536,Z512,Z512⟩,⟨(R u93 Z1492 93),Z6012,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),(R (R Z6873 u64 64) u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3527⟩,⟨⟨Z714,Z4973,Z714,Z714⟩,⟨Z1763,Z6244,Z1763,Z1763⟩,⟨Z2575,(R Z7221 u116 116),Z2575,Z2575⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4101,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,Z5278,Z1042,Z1042⟩,⟨(R u109 Z2115 109),(R Z6476 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7480 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4292,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u8 Z1215 8),Z5558,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u124 Z2271 124),(R Z6688 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3324⟩,⟨⟨(R Z559 u91 91),Z4652,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z6076,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6984,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3569⟩,⟨⟨(R Z774 u80 80),Z5050,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u100 Z1859 100),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z7332 u88 88),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z934 u90 90),Z5104,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1945 u46 46),(R (R Z6337 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2772 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u100 Z187 100),Z4170,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1116 u30 30),Z5335,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2177,Z6542,Z2177,Z2177⟩,⟨(R u124 Z3084 124),(R Z7587 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4352,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 (R Z1383 u25 25) 27),Z5806,(R u27 (R Z1383 u25 25) 27),(R u27 (R Z1383 u25 25) 27)⟩,⟨(R u109 Z2314 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3413⟩,⟨⟨(R Z591 u16 16),Z4912,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1645,Z6136,Z1645,Z1645⟩,⟨(R u113 Z2511 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,Z5177,Z992,Z992⟩,⟨Z1975,Z6408,Z1975,Z1975⟩,⟨Z2831,(R (R Z7437 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u8 Z263 8),Z4212,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1151,Z5420,Z1151,Z1151⟩,⟨Z2203,Z6592,Z2203,Z2203⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z7668 u88 88),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z489,Z4520,Z489,Z489⟩,⟨(R (R Z1460 u90 90) u91 91),Z5964,(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u109 Z2359 109),(R Z6817 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3488⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4947,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1712,(R Z6186 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4064,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1009,Z5221,Z1009,Z1009⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z6454 u88 88),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u113 Z2933 113),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z4258,(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨(R Z1197 u88 88),Z5493,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2240,Z6644,Z2240,Z2240⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7747 u64 64),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z519,Z4552,Z519,Z519⟩,⟨(R u93 Z1498 93),(R Z6028 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3533⟩,⟨⟨(R Z720 u80 80),Z5005,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u100 Z1799 100),Z6260,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2579 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,Z5292,Z1065,Z1065⟩,⟨Z2133,(R Z6488 u88 88),Z2133,Z2133⟩,⟨(R u27 Z3015 27),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u27 Z3015 27),(R u27 Z3015 27)⟩⟩,⟨⟨(R u8 Z359 8),Z4309,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1304 u90 90) u91 91),Z5572,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u124 Z2278 124),(R Z6705 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3331⟩,⟨⟨(R Z563 u91 91),Z4656,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1569 29),Z6092,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2483 u80 80),(R Z7015 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3577⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5064,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z6309 u16 16) u80 80),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),Z7353,(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3855,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,Z5110,Z959,Z959⟩,⟨(R Z1950 u46 46),(R (R Z6344 u16 16) u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2787,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),Z4188,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1128,Z5367,Z1128,Z1128⟩,⟨Z2183,Z6556,Z2183,Z2183⟩,⟨(R u124 Z3091 124),(R Z7629 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z455,Z4378,Z455,Z455⟩,⟨(R u27 (R u26 Z1415 26) 27),Z5846,(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨(R u109 Z2318 109),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3451⟩,⟨⟨Z599,Z4920,Z599,Z599⟩,⟨(R (R Z1656 u80 80) u88 88),Z6144,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R Z7101 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z996,Z5193,Z996,Z996⟩,⟨(R u39 Z1987 39),Z6418,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2874 120),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z290,Z4228,Z290,Z290⟩,⟨Z1158,Z5426,Z1158,Z1158⟩,⟨Z2211,(R Z6600 u64 64),Z2211,Z2211⟩,⟨Z3211,(R (R Z7673 u88 88) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z500,Z4528,Z500,Z500⟩,⟨(R (R (R u29 (R Z1483 u25 25) 29) u30 30) u61 61),Z5980,(R (R (R u29 (R Z1483 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2381 u126 126),(R (R Z6823 u88 88) u116 116),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4957,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1735 u36 36),Z6204,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2532 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4079,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1018,Z5229,Z1018,Z1018⟩,⟨(R u120 Z2070 120),(R Z6462 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2946,(R (R Z7469 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4278,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1202,Z5533,Z1202,Z1202⟩,⟨Z2246,(R Z6656 u116 116),Z2246,Z2246⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7775 u64 64),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u27 Z531 27),Z4599,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u93 Z1534 93),(R (R Z6041 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3539⟩,⟨⟨(R Z745 u16 16),Z5022,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u100 Z1845 100),Z6276,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2591 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3735⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,⟨(R u93 Z1082 93),Z5302,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2144,Z6504,Z2144,Z2144⟩,⟨(R Z3020 u60 60),Z7497,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u8 Z366 8),Z4314,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1327 26),Z5719,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u100 Z2283 100),(R Z6730 u64 64),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3339⟩,⟨⟨Z568,Z4675,Z568,Z568⟩,⟨(R u93 Z1593 93),Z6106,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2487 u80 80),(R (R Z7053 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3593⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5077,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1879 45),(R (R Z6314 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2705 u61 61),(R (R Z7400 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30490 ok30490)
