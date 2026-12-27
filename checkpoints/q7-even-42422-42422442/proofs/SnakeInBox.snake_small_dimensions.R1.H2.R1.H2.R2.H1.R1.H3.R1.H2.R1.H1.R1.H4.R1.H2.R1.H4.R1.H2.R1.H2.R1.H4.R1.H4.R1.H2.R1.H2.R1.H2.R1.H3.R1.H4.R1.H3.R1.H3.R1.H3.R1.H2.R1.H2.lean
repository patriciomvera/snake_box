import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s13212 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153051258790969392) (lf 155653) (lf 155653)) (lf 1548443) (lf 892973) (lf 900814488306450476)) (node (lf 13624270987) (lf 57729259970569) (lf 17249067233) (lf 1130517865209397262)) (node (lf 1677893641) (lf 7986667591) (lf 3441021) (lf 140754334695542)) (node (lf 3154485291) (lf 140752589668572) (lf 86866519113752) (lf 9076734911060837531662))) (node (node (node (lf 1409359877) (lf 9076861041537218084932) (lf 1409359877) (lf 1409359877)) (lf 4362592311) (lf 7315726417) (lf 123151745286196)) (node (lf 11745222791) (lf 1044949476249731208) (lf 3195173) (lf 1130537657895387172)) (node (lf 1302559) (lf 5839069209) (lf 5100822552) (lf 8560081958509419560968)) (node (lf 103915728511117) (lf 1925315) (lf 1008901980485435416) (lf 9076680871163843870740))) (node (node (node (lf 13221666949) (lf 1153051262549065832) (lf 13221666949) (lf 13221666949)) (lf 1630403) (lf 2023543) (lf 1144031961552699456)) (node (lf 1204243) (lf 16040648847) (lf 3522881) (lf 1130538758212337712)) (node (lf 794649) (lf 1826971) (lf 95668450803758) (lf 9076734907762302648328)) (node (lf 97318524510351) (lf 15906676901) (lf 116553870311448) (lf 8707908120375079010326))) (node (node (lf 10134610055) (lf 14430052551) (lf 2105577) (lf 1130531058946473992)) (node (lf 116558702747794) (lf 8929188018558074372242) (lf 3178857) (lf 1130538759688732742)) (node (lf 11745419399) (lf 15101321431) (lf 109964249628744) (lf 8707655913298387664908)) (node (lf 401453) (lf 16577847527) (lf 783712101364776988) (lf 9002947947960004640806)))) (node (node (node (node (lf 1204357) (lf 8560181070686570725444) (lf 1204357) (lf 1204357)) (lf 2056383) (lf 130307833233580) (lf 1008900880973955116)) (node (lf 5167751181) (lf 7047028745) (lf 3260675) (lf 1130500273425743892)) (node (lf 1286299) (lf 118211661586583) (lf 3359103) (lf 7674512142180183867400)) (node (lf 8633859947400709554314) (lf 827459) (lf 1144001175226662936) (lf 6493992585651732906004))) (node (node (node (lf 2483134469) (lf 8781695123058330501190) (lf 2483134469) (lf 2483134469)) (lf 8523341879) (lf 1657385143260282928) (lf 963880277192015926)) (node (lf 3288457229) (lf 100344827939109294114947140) (lf 3162407) (lf 1130512369261789222)) (node (lf 999903581552459926) (lf 1549291054145536024) (lf 734173611149213724) (lf 7674728314962298044424)) (node (lf 130303739076749) (lf 1876069) (lf 116553870114840) (lf 8560226080294565445652))) (node (node (node (lf 1543577607) (lf 9076897092324469669996) (lf 1543577607) (lf 1543577607)) (lf 46734412161093) (lf 16577880279) (lf 1130481580922486792)) (node (lf 14161191059) (lf 1712209) (lf 3260743) (lf 1130517868833275972)) (node (lf 1351843) (lf 9224371956932425629850) (lf 10939269172) (lf 1153049057083326472)) (node (lf 131403384971407) (lf 9003074085041038983332) (lf 1008922871206674456) (lf 7674728330355460833316))) (node (node (lf 13355901063) (lf 1646665) (lf 2056427) (lf 1107970729612066824)) (node (lf 84023517438318590189256710) (lf 5704818709) (lf 3285391) (lf 1130534362313244752)) (node (lf 11879637129) (lf 1827031) (lf 711654505045000216) (lf 8707908114877520871436)) (node (lf 3691421747) (lf 15503777959) (lf 954848888547180572) (lf 8560172052492199690288)))) (node (node (node (node (lf 1204359) (lf 8560226106682844512324) (lf 1204359) (lf 1204359)) (lf 9224227824150015983770) (lf 8523735087) (lf 1008901980485500974)) (node (lf 85771370446980) (lf 128106595147913) (lf 3178761) (lf 140747891458070)) (node (lf 103914386137229) (lf 1108007568553951430) (lf 89620666875928) (lf 8707538817509052563464)) (node (lf 59926403915789) (lf 1925349) (lf 963864884028997656) (lf 7305703368091958116372))) (node (node (node (lf 9463472261) (lf 9003056057440805912656) (lf 9463472261) (lf 9463472261)) (lf 17114325167) (lf 16577880275) (lf 1144024264971190336)) (node (lf 663567) (lf 14027415751) (lf 3326247) (lf 1130511270421233712)) (node (lf 253977) (lf 1827037) (lf 1008895937198424092) (lf 1153029265873731592)) (node (lf 8707709976289488486540) (lf 7047258149) (lf 109955995140120) (lf 9076861015148939018260))) (node (node (lf 4764852231) (lf 954873085387358340) (lf 1144050111280365782) (lf 1130500272620437512)) (node (lf 46731190542357) (lf 663625) (lf 3457357) (lf 1130537660042870852)) (node (lf 1351717) (lf 761933) (lf 109964249595968) (lf 1153055654153191432)) (node (lf 8781505959783715651726) (lf 7047274535) (lf 6346391615862070296604) (lf 8781587017975575740452))) (node (node (lf 9740205143286557491204) (lf 57729796874311) (lf 1720444884026638398) (lf 1130500272888872972)) (node (lf 86871553228934) (lf 117112149942421) (lf 3277173) (lf 1130534363923857512)) (node (lf 11879620745) (lf 1826975) (lf 85767007469592) (lf 9076473702282449567758)) (node (lf 65424633159703) (lf 1908967) (lf 774706002426953758) (lf 9076689893756261417008)))) (node (node (node (node (lf 1335443) (lf 8707908145663846449220) (lf 1335443) (lf 1335443)) (lf 499765) (lf 7449976937) (lf 1008901980485582894)) (node (lf 96217938911371) (lf 1044949476249747652) (lf 3277077) (lf 1130512369127571492)) (node (lf 990878240020267148) (lf 1108007568553853078) (lf 10939269144) (lf 8707601867903835865096)) (node (lf 97318390292621) (lf 1925351) (lf 900815587817930776) (lf 9076590799171296296980))) (node (node (node (lf 10000375941) (lf 9076897076931306881104) (lf 10000375941) (lf 10000375941)) (lf 565315) (lf 13724904574675183108148) (lf 963886874261880896)) (node (lf 663565) (lf 14027382927) (lf 3424567) (lf 1062946276330831899)) (node (lf 237593) (lf 1810587) (lf 1008895937332641822) (lf 9076689871766028861448)) (node (lf 26941189316623) (lf 15906709733) (lf 123151745286168) (lf 9076590800270807924758))) (node (node (lf 9597689991) (lf 12027736550504451858498) (lf 2105591) (lf 1130512367248523272)) (node (lf 117108525670547) (lf 14430150867) (lf 3342681) (lf 1130531063107223622)) (node (lf 1026915284114751620) (lf 14832803997) (lf 117658683621440) (lf 7674512144379207122956)) (node (lf 4362477615) (lf 6912794663) (lf 774704902110019612) (lf 8707908128071660404772))) (node (node (lf 1006739467) (lf 5436416069) (lf 9445881521099734106334) (lf 1130534357749841932)) (node (lf 1677910037) (lf 1098999269653364932) (lf 3219847) (lf 140754334613612)) (node (lf 1450121) (lf 141302345490641) (lf 774706000279355416) (lf 8707655914397899292686)) (node (lf 516139) (lf 16040960235) (lf 1008893184392560670) (lf 9076734929752535203888))))) (node (node (node (node (node (lf 548869) (lf 1153052358302613552) (lf 548869) (lf 548869)) (lf 2056381) (lf 7315497005) (lf 94563100786732)) (node (lf 7453250302387237781643) (lf 7047094345) (lf 17249059040) (lf 1130531059349127182)) (node (lf 204821) (lf 5839052823) (lf 3473789) (lf 5534689829625983565832)) (node (lf 11745468587) (lf 140752589668560) (lf 954849988058529816) (lf 8707908115977032499214))) (node (node (node (lf 2483101701) (lf 8560226107782356140102) (lf 2483101701) (lf 2483101701)) (lf 4362592303) (lf 7315726385) (lf 963880277192015924)) (node (lf 11745353871) (lf 1925323) (lf 3260709) (lf 1130538757407031332)) (node (lf 105014031999119) (lf 6510256153) (lf 123156241842200) (lf 8707655911099364409352)) (node (lf 130304812916909) (lf 1925283) (lf 1144009971319816216) (lf 7674737328758622568468))) (node (node (node (lf 13221798021) (lf 1153052362060709992) (lf 13221798021) (lf 13221798021)) (lf 1663171) (lf 69826975031351) (lf 1144037459110920256)) (node (lf 1543675923) (lf 1071978771065159878) (lf 3195205) (lf 140754334122032)) (node (lf 794689) (lf 1728715) (lf 95668450885678) (lf 8707908112678497615880)) (node (lf 105015240155279) (lf 16443547845) (lf 117653516156952) (lf 1153049058022850582))) (node (node (lf 11208351879) (lf 15503909063) (lf 140753999134952) (lf 1130533257969762312)) (node (lf 116558232961156) (lf 1744981) (lf 3211625) (lf 140754334302278)) (node (lf 1035923583015338118) (lf 1843423) (lf 963880284506996808) (lf 9002803818478277361676)) (node (lf 532529) (lf 16040911047) (lf 85766202359836) (lf 8707908129171172032550)))) (node (node (node (node (lf 1335429) (lf 8707755023276515573828) (lf 1335429) (lf 1335429)) (lf 1400987) (lf 15906717868) (lf 900814488574951468)) (node (lf 95118293049483) (lf 114912455614661) (lf 3285391) (lf 1107970730417373204)) (node (lf 1302683) (lf 135804116164759) (lf 3383707) (lf 8559955857719852957704)) (node (lf 1417261) (lf 827427) (lf 783720896249823256) (lf 7674584206371291693076))) (node (node (node (lf 2483200005) (lf 9076843028238220197958) (lf 2483200005) (lf 2483200005)) (lf 8523341871) (lf 1657384043480219696) (lf 1144037459110920246)) (node (lf 122889) (lf 100344827885064449117683724) (lf 3211559) (lf 1130531060959739942)) (node (lf 999903581552459918) (lf 778333) (lf 89620667170844) (lf 8560172030501967134728)) (node (lf 6936768500368374268044) (lf 7315726437) (lf 123151745187864) (lf 9076734914359372414996))) (node (node (lf 2617319431) (lf 97926681079912863791333380) (lf 17114783975) (lf 1130484879457419272)) (node (lf 12013723795) (lf 5436448841) (lf 3293511) (lf 1130531062973005892)) (node (lf 1368227) (lf 1810525) (lf 4496818228) (lf 9003074032256896827400)) (node (lf 7010555477762724118670) (lf 7449944167) (lf 1008923970718318616) (lf 7674737337554715590692))) (node (node (lf 13356032135) (lf 4899528773) (lf 208914994659388) (lf 1130538755527983112)) (node (lf 84023517546404981246148614) (lf 7852433429) (lf 3375473) (lf 1130537660848177232)) (node (lf 1368201) (lf 17114587351) (lf 783712100156669976) (lf 9076861010750892507148)) (node (lf 133052920774802) (lf 9076870068535266164902) (lf 963856087936139292) (lf 7674737344151785357360)))) (node (node (node (node (lf 1597575) (lf 8707800059272789360708) (lf 1597575) (lf 1597575)) (lf 4362575925) (lf 16040943791) (lf 900815587818078254)) (node (lf 94567463469188) (lf 114912455598217) (lf 3211529) (lf 140754333909014)) (node (lf 121506572181645) (lf 999917328870719638) (lf 89620801110040) (lf 9076473698983914684424)) (node (lf 90673421184014633310388236) (lf 1990885) (lf 1144008871808172056) (lf 7674638249566820237332))) (node (node (node (lf 10000343173) (lf 9076843033735778336848) (lf 10000343173) (lf 10000343173)) (lf 17114325151) (lf 16577880243) (lf 116553870311488)) (node (lf 106505) (lf 14027415695) (lf 3457325) (lf 1130512369932877872)) (node (lf 4362330137) (lf 1810643) (lf 878296495940796446) (lf 7674737322161552801800)) (node (lf 8707709974640019669132) (lf 7852564549) (lf 5100797976) (lf 7674584207470803320854))) (node (node (lf 2617434119) (lf 1026930679425286276) (lf 17249001717) (lf 882790748243132424)) (node (lf 46732801155093) (lf 794705) (lf 3490125) (lf 140754334285892)) (node (lf 10773348923200854310916) (lf 761885) (lf 10939367488) (lf 1153056753664835592)) (node (lf 8781505959783715618958) (lf 7449927751) (lf 711654507326717980) (lf 9002947946860493013028))) (node (node (lf 13490004103) (lf 7047028807) (lf 141304358887647) (lf 1130512367516958732)) (node (lf 117658348609682) (lf 134705007206597) (lf 3342711) (lf 1130538761970434152)) (node (lf 1351817) (lf 17114587295) (lf 963856087935844376) (lf 7674584203072756809742)) (node (lf 11437512784544503578646) (lf 1908965) (lf 900806791725056030) (lf 8560226095687728234544)))) (node (node (node (node (lf 7158066364012550996100) (lf 9003056050843736145988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 499757) (lf 7449976881) (lf 1008901980485681198)) (node (lf 10671480971) (lf 936859236700815496) (lf 3162391) (lf 936838892849070116)) (node (lf 990895282651873428) (lf 6510272597) (lf 13086752792) (lf 1153011673687425032)) (node (lf 130304007577771) (lf 1892547) (lf 95662612267032) (lf 7305793440084505690132))) (node (node (node (lf 11074117765) (lf 8781713156148537688168) (lf 11074117765) (lf 11074117765)) (lf 581699) (lf 16443662549) (lf 1008922871206674496)) (node (lf 401417) (lf 16040730767) (lf 3359035) (lf 1130533260654116912)) (node (lf 532509) (lf 1827027) (lf 94568939257900) (lf 1153030365385375752)) (node (lf 61026184060967) (lf 15638241477) (lf 139646432968728) (lf 1153029266813255702))) (node (node (lf 10134560903) (lf 12027736542807803314182) (lf 2023657) (lf 936833943771676680)) (node (lf 117108525670533) (lf 16309215443) (lf 3318163) (lf 1130533262130511942)) (node (lf 1368103) (lf 8523620447) (lf 123156241842240) (lf 7674584201973245181964)) (node (lf 4362477615) (lf 16040927463) (lf 774704902915325980) (lf 9076861023945032040484))) (node (node (lf 9597722763) (lf 57729796874309) (lf 9445881521099733975230) (lf 140754333827084)) (node (lf 1677910025) (lf 990909030104334484) (lf 3375485) (lf 1130537662861443182)) (node (lf 1908913) (lf 141302345474257) (lf 783713199668314136) (lf 8707745986390446866446)) (node (lf 11584834534455200006170) (lf 15906726059) (lf 783720897457799212) (lf 1153035865627951152))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9076897059339120836656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1564843) (lf 7315497005) (lf 954857684640202796)) (node (lf 1155085) (lf 5436416009) (lf 3187075) (lf 1130537656418992142)) (node (lf 1677893641) (lf 7986667543) (lf 3506557) (lf 6493920521460625080328)) (node (lf 11611234443) (lf 140752589652176) (lf 963857187447488536) (lf 9076861011850404134926))) (node (node (node (lf 4630585349) (lf 9002947965552190685254) (lf 4630585349) (lf 4630585349)) (lf 8523358271) (lf 7047094321) (lf 123151745384500)) (node (lf 783713206178758790) (lf 1663115) (lf 3309861) (lf 140754334023716)) (node (lf 855771350710796430) (lf 5704851481) (lf 123158389325848) (lf 9002803816279254106120)) (node (lf 130304007577741) (lf 1990819) (lf 4295393304) (lf 8560181044298291658772))) (node (node (node (lf 1105927) (lf 9076870070726705397868) (lf 1105927) (lf 1105927)) (lf 1728707) (lf 13798700558169410289718) (lf 7896161336625625464904)) (node (lf 10134659219) (lf 999913480043151502) (lf 3162439) (lf 891820488761327684)) (node (lf 303139) (lf 2056403) (lf 900815593925050414) (lf 8781695088973470040072)) (node (lf 131404458762415) (lf 16443547813) (lf 123151745384472) (lf 7674593222366639472676))) (node (node (lf 13355835527) (lf 14430036103) (lf 2089211) (lf 1130534357481406472)) (node (lf 116558702747780) (lf 6241820741) (lf 3309929) (lf 1044949473161969744)) (node (lf 1368229) (lf 17114603743) (lf 1144024269602144328) (lf 8560226075896518934540)) (node (lf 11879702701) (lf 16040911015) (lf 900805692213428252) (lf 9076861025044543668262)))) (node (node (node (node (lf 1597573) (lf 9076689904751377694788) (lf 1597573) (lf 1597573)) (lf 2056363) (lf 15906668716) (lf 954857684640301100)) (node (lf 95118293049477) (lf 110514274869385) (lf 3350935) (lf 140754333892628)) (node (lf 1269907) (lf 122609976533143) (lf 3441023) (lf 8707529810309797806088)) (node (lf 26941055082509) (lf 106994141370981130044981282) (lf 94562295316504) (lf 6494001592850987663380))) (node (node (node (lf 4630683653) (lf 9076861042636729712710) (lf 4630683653) (lf 4630683653)) (lf 8523341855) (lf 1990771) (lf 109956263641152)) (node (lf 3288457225) (lf 100344827939109294114947084) (lf 3260711) (lf 1130538757541249062)) (node (lf 8191210140077751713934) (lf 761931) (lf 900827138327379996) (lf 8707745983091911983112)) (node (lf 8707709976289488486564) (lf 7852597349) (lf 4295409688) (lf 8707908119275567382548))) (node (node (lf 4764803079) (lf 97926681115941660810297348) (lf 17114783959) (lf 1130493675550572552)) (node (lf 14161207443) (lf 6510223437) (lf 3342663) (lf 1130533261996294212)) (node (lf 1400995) (lf 794717) (lf 10939269174) (lf 9076861008551869251592)) (node (lf 8781505959783715651750) (lf 7986815079) (lf 1144031961552699416) (lf 8560226089090658467876))) (node (node (lf 1122313) (lf 57729259987013) (lf 208914457788476) (lf 140754333794312)) (node (lf 118208171532435) (lf 64327135043605) (lf 3408241) (lf 140754334384208)) (node (lf 1908903) (lf 14967038111) (lf 85766202163224) (lf 7305586271203111387150)) (node (lf 64324987297813) (lf 1908841) (lf 1008892084880932892) (lf 8560181059691454447664)))) (node (node (node (node (lf 1204363) (lf 9002947964452679057476) (lf 1204363) (lf 1204363)) (lf 4362575917) (lf 17114718383) (lf 954858784151830574)) (node (lf 1171471) (lf 128106595131529) (lf 3293449) (lf 1130494776941264932)) (node (lf 121508719730837) (lf 1108007568553951382) (lf 95668450738200) (lf 1153003977105915912)) (node (lf 90673421238059478307651596) (lf 1876163) (lf 95661135872024) (lf 8707655917696434176020))) (node (node (node (lf 11074084997) (lf 9076861048134287851600) (lf 11074084997) (lf 11074084997)) (lf 139650795946142) (lf 2007157) (lf 117653516156992)) (node (lf 3288440841) (lf 14966988999) (lf 3359023) (lf 1130517867491098672)) (node (lf 532511) (lf 1810635) (lf 89620801388574) (lf 8560181037701221892104)) (node (lf 8707709976289488437388) (lf 7852564517) (lf 116553870213144) (lf 7305703369191469744150))) (node (node (lf 4764917767) (lf 8412670170696942895236) (lf 2023669) (lf 1130511267736879112)) (node (lf 46732801187861) (lf 15101206729) (lf 3178841) (lf 1130517868967493702)) (node (lf 10773348927598900822020) (lf 15101305045) (lf 5100822592) (lf 7231790286609372577804)) (node (lf 1450033) (lf 7449927719) (lf 8264852999531353325596) (lf 9076734923155465437220))) (node (node (lf 13490004101) (lf 4899528713) (lf 141304358887615) (lf 1130517865075179532)) (node (lf 117657878806662) (lf 121510330671253) (lf 3449251) (lf 140754334580840)) (node (lf 1908901) (lf 1843297) (lf 1008892084880637976) (lf 7674593210272011567118)) (node (lf 516157) (lf 1908937) (lf 954849988058808350) (lf 8707800048277673082928)))) (node (node (node (node (lf 1089541) (lf 9076843027138708570180) (lf 1089541) (lf 1089541)) (lf 499741) (lf 7449944145) (lf 9371954891426951331886)) (node (lf 11745222795) (lf 1044945627757707400) (lf 3277079) (lf 1130517866685792292)) (node (lf 990895282651873420) (lf 5839167513) (lf 109964249595928) (lf 7231916385199915925512)) (node (lf 130303739125925) (lf 1892515) (lf 954858784151683096) (lf 7674728321559367811092))) (node (node (node (lf 13221601413) (lf 9003074085033454960744) (lf 13221601413) (lf 13221601413)) (lf 614467) (lf 16443547861) (lf 1144030862041055296)) (node (lf 663561) (lf 13624729743) (lf 3350935) (lf 1130534360165761072)) (node (lf 794653) (lf 1827019) (lf 107213927055404) (lf 8560226073697495678984)) (node (lf 61026049777679) (lf 16443613413) (lf 109956263641112) (lf 1153030366324899862))) (node (node (lf 11208302727) (lf 98531217821732469624815622) (lf 2105589) (lf 1130517864806744072)) (node (lf 85771907383428) (lf 14430134419) (lf 3514795) (lf 1130534361642156102)) (node (lf 10847144907794593103878) (lf 8523604055) (lf 123158389325888) (lf 7674638245168773726220)) (node (lf 401455) (lf 15638257863) (lf 8264916049926136627228) (lf 7674638259462424887334))) (node (node (lf 13624254603) (lf 7047028805) (lf 9445881521099197104318) (lf 1130484879860072462)) (node (lf 204823) (lf 1098999269653364884) (lf 3391869) (lf 140754334629998)) (node (lf 1908873) (lf 1153045214564942032) (lf 86865713807384) (lf 7674737325460087685134)) (node (lf 1564861) (lf 9224444023324234301610) (lf 94563100688428) (lf 1153049059767681072))))) (node (node (node (node (node (lf 1106053) (lf 7674737355146901635140) (lf 1106053) (lf 1106053)) (lf 1564827) (lf 15906717924) (lf 963864884029161516)) (node (lf 5167620109) (lf 57729796874249) (lf 3195139) (lf 140754333843470)) (node (lf 204809) (lf 65426780905495) (lf 3539325) (lf 7305577260705321746440)) (node (lf 15772016811) (lf 942181) (lf 1008893184392282136) (lf 1153003977911222292))) (node (node (node (lf 1409392645) (lf 8707908146763358076998) (lf 1409392645) (lf 1409392645)) (lf 4228309039) (lf 1657385143260479568) (lf 123151745286198)) (node (lf 122893) (lf 59928551661581) (lf 3326245) (lf 1130500274633703462)) (node (lf 999886538786652302) (lf 1549285556453179416) (lf 139648916504600) (lf 7305793433487435923464)) (node (lf 130304812884133) (lf 8929278100447367282850) (lf 5100699672) (lf 9076689878363098628116))) (node (node (node (lf 1006706695) (lf 1153052362329145452) (lf 1006706695) (lf 1006706695)) (lf 1613893) (lf 17114783987) (lf 1008922871206674508)) (node (lf 12013707411) (lf 1071978770662473870) (lf 3211591) (lf 1130512371275055172)) (node (lf 319523) (lf 2056395) (lf 900827139535339566) (lf 9076842994153359736840)) (node (lf 131403519221903) (lf 15369543845) (lf 139646433067032) (lf 7674638258362913259556))) (node (node (lf 11208417415) (lf 8486466154191170060422) (lf 2056435) (lf 1130537656016338952)) (node (lf 47832447000599) (lf 7852433477) (lf 3342697) (lf 1130533262801600592)) (node (lf 1450151) (lf 15101321375) (lf 139651063988300) (lf 8707800028486463782924)) (node (lf 11879694508) (lf 16577781959) (lf 85767007764508) (lf 7305793455477668479024)))) (node (node (node (node (lf 1138823) (lf 1153030369411907652) (lf 1138823) (lf 1138823)) (lf 2056347) (lf 1957999) (lf 95662612332590)) (node (lf 774704907278172292) (lf 114912455614601) (lf 3547567) (lf 1130500273559961622)) (node (lf 1269899) (lf 135804116066455) (lf 3539327) (lf 1153002877594271752)) (node (lf 59926672416805) (lf 1892581) (lf 94563100622872) (lf 7231916391796985692180))) (node (node (node (lf 4630814725) (lf 8707908152260916215888) (lf 4630814725) (lf 4630814725)) (lf 12819226783) (lf 7986913395) (lf 1008916274136809536)) (node (lf 401423) (lf 100344827939109294114897932) (lf 3309863) (lf 140754334040102)) (node (lf 253981) (lf 778315) (lf 107212853313564) (lf 9076680864566774104072)) (node (lf 8707655931444491223180) (lf 7047258181) (lf 117653515976728) (lf 9076843000750429503508))) (node (node (lf 2617368583) (lf 1026937276696404162) (lf 16577781975) (lf 1130494775062216712)) (node (lf 29139004497941) (lf 663629) (lf 3391821) (lf 1130534361507938372)) (node (lf 1466531) (lf 761941) (lf 109962102112320) (lf 1153051256106614792)) (node (lf 8781442908838841073806) (lf 7047274567) (lf 1144037459110920216) (lf 8707800041680603316260))) (node (node (lf 4899151881) (lf 5436416071) (lf 1720444884563509310) (lf 1130494775330652172)) (node (lf 118208171532423) (lf 134704470319301) (lf 3482023) (lf 1130533264412213352)) (node (lf 1450149) (lf 2089183) (lf 900805692213133336) (lf 7674521152677973508110)) (node (lf 11363716799950764785684) (lf 1621353597059760200) (lf 1144000075715313692) (lf 9002902917461288992816)))) (node (node (node (node (lf 1597579) (lf 9076734940747651481668) (lf 1597579) (lf 1597579)) (lf 532541) (lf 1144045712696983726) (lf 963865983540789294)) (node (lf 3154370575) (lf 128107132035209) (lf 3326217) (lf 1130500274499485732)) (node (lf 846763051944411276) (lf 1108003719927611542) (lf 10939170840) (lf 7674584199774221926408)) (node (lf 90673421238059478307602444) (lf 1876131) (lf 95661806960664) (lf 9002803822876323872788))) (node (node (node (lf 13221568645) (lf 1153051260938453072) (lf 13221568645) (lf 13221568645)) (lf 1441187619047702576) (lf 7852433461) (lf 123151745384512)) (node (lf 401421) (lf 16040730823) (lf 3424565) (lf 1130531061630828592)) (node (lf 794655) (lf 2056413) (lf 107212987531294) (lf 8707754990291166740488)) (node (lf 1433647) (lf 6778560549) (lf 117653516058648) (lf 7674638250666331865110))) (node (node (lf 4765048839) (lf 1026937276495052932) (lf 17249001705) (lf 891797947497889800)) (node (lf 83418980840614172431630340) (lf 15034097864) (lf 3277145) (lf 1044943975603830854)) (node (lf 11611185285) (lf 15101304989) (lf 116559171977280) (lf 7305577262904345001996)) (node (lf 3288719405) (lf 7986798663) (lf 6420241642551826022428) (lf 1153035864822644772))) (node (node (lf 109960357789828) (lf 57729259986953) (lf 140204310388927) (lf 1130531059214909452)) (node (lf 117658348609670) (lf 134704470204565) (lf 3187075) (lf 1130534364192292972)) (node (lf 15637717129) (lf 794705) (lf 1144000075715018776) (lf 8560081961807954444302)) (node (lf 499755) (lf 7449976939) (lf 963857187447767070) (lf 9002947953457562779696)))) (node (node (node (node (lf 872488965) (lf 1153049061109858372) (lf 872488965) (lf 872488965)) (lf 12684992669) (lf 7449944113) (lf 116553870213172)) (node (lf 10671480967) (lf 1044949476249747592) (lf 3178789) (lf 1130531060825522212)) (node (lf 8117414155484147122316) (lf 6510272537) (lf 10939367448) (lf 7305703361494888349704)) (node (lf 130304007577765) (lf 1990891) (lf 963865983540641816) (lf 8560172037099036901396))) (node (node (node (lf 11074183301) (lf 9076861061328427384936) (lf 11074183301) (lf 11074183301)) (lf 1614019) (lf 134706416615636) (lf 1008923970718318656)) (node (lf 663601) (lf 16040681615) (lf 3408193) (lf 1130537658700693552)) (node (lf 532505) (lf 2056415) (lf 1144021519279570988) (lf 8707800026287440527368)) (node (lf 91277957943850287122169870) (lf 15906676933) (lf 963880277192015896) (lf 1153035863883120662))) (node (node (lf 13355786375) (lf 12027736550504384708614) (lf 2007273) (lf 1044920334828765192)) (node (lf 954848892909928580) (lf 16309182611) (lf 3195235) (lf 1130537660177088582)) (node (lf 10847144912192639614982) (lf 8523603999) (lf 139648916504640) (lf 8560081960708442816524)) (node (lf 4362477613) (lf 15638257831) (lf 9371720694350722990108) (lf 7674737338654227218470))) (node (node (lf 11476787339) (lf 4899512329) (lf 9408965512754617893054) (lf 1130512367651176462)) (node (lf 1677910025) (lf 1761367) (lf 3416479) (lf 140754334679156)) (node (lf 1044931881714614408) (lf 123709958095056) (lf 900806791724777496) (lf 9076689875064563744782)) (node (lf 1548459) (lf 893005) (lf 954857684640104492) (lf 9076861030542101807152))))))
set_option maxRecDepth 524288 in
private def p13212 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d425c812886730ce428c81350a250ce6098813f0a6904a611f87810ad20cc419b8339030a0e5c0f3822f025604a40e08099109e0842210c38f0722105a1cec3bf081900560bc8014870b12f4273420787de047624284e0821f0f3c1e887de802b0a3414a8293047e01d41348015040e042c1c280e5023a0d6443b825707520f1c087438581ca02e405f810b023a15d41ac834b8b561d8a103c23f070a042408e835910ee095c1d483c7021e02e405f876108421d7a087c1250eba1fd43f987eb0f8e0f3c1f78145032200a40874125816e1d942118766802b0324146829300ea005409240b1816202fc3bb84210ef1005600a8331066a024c03d82c4802b17240728209040e046c049801500fa038c178837106910d0603d80a484170da41a44125819201cc03a80e50b92042c092833103f604aa092c12503f701ec049412582160494095836d10fe046a0e2c1fb097613ea06cc0d90389044e198820a81930a4c0648113051a0b7e1b1820b06fd032603a807305260a5414680c90662044c105c33505850326072821f0aea04242f685c9047e047408d808b00360b7c06c80c50192095c1c785f902520c4c11984510906118a089c293047e01cc03a811307460e4410580e50212087c12b8359023a046c045886a841708fc0c2837f0f020d0410f884b0116046c4358256830b08fc1aa825682270a34149807300ea044c27a8383081e08fc07285c90bda042410f857508e608140c2889f0306082c1ce83310696229c095812910ee222c062819908ee161c09f85c5059e0ffc41b45878b72188430c863b1152161a23bc143028216cc45585970b4a08640ee885088e7087c08483e1047e11cc1988337114e21dc12b83c7036606b404581e50036105c23b8869025111ce10f857502120f8411f811d023611cc04584770036031406482df06e20c4c22844f5822613d22f6c5d50286050428c45d58ab604fc291420b840a07fc105889f01ca172408d80c50a1b0dc409444f585260e0c14a807501ca087c2ba846288e7042410f811d0116046c00d88a1018a084419f8128870b17b42394383870a0cc41c144b986ae223a0f9c1f30a1a13d425c458783ba034c3cb42df847e0e4c16f825706b2036417e4575847e0f0c12b835905ee046a239c4730aea04bc2c34473826204e42ea439d878e08fc12b87a3038b0d6408d41138eea0a4c11f807300ea044c3c08109043e046c08e808b08e61e8c0d681e5073a228400d80d904ae0e3c0e2841708ca08421cec39d038a105c232885e8f4708fc1e3887b01b2095a239c781043e042408d823f040a227c0c180d9018a095c1c7847306fe04a42e4447388e6105a2fcc3710b9317242fc8143026e15f22fcc5c90b0e04d42dc45c98262050409f85f882271dd411f8075114e095c1c78179022615a407285a98902105c1bbc22f10cd044e03a823f114e095c1e383c307520cc4199828d052a0a4c1348357043e06d4089816b08b20c441bb85c911521f843d183010faa16a43d547a38f961e8c2d4c1ed05d616a23f0c5b70286172a2e4c7e1106220e4412805704bf0c0412f4377817e16ac3f7879706ee201418081030b95097e11d83cd07de138427b84c504bd16ae45488ab028616ac21b85c8915716cc16685b89153050409f863b086e1882445c339066206cc102889f111604a40628116914f0d641aa80e4914b1e04451c10902391e062b485d301cb03943bec143028204f42b645d386ce0dfa2b4c5d3027e04d409d85688ba7174c2b6812f0af9174e09881390ba51dd61df84068edf1dd43c0877d0ede16be18080fd03e216ba450c08b0236031c00d489f829a061400d489d8922121624284c504b511d61ec825b8476096a0e2c1c508ea105a44dc23b00ae0972278c4a309d213c244cc14b07ca0e9a44bc4b509c1142e26284f7092110c61d3846708620d2225dc50b097522561118236849708e4125489384760962448c4f70989054e0a281528ecb02dc05f8764911f0d8c1bf488d875e09f41f7488b830601fc052447d86e608cc23e432d8436101423642af821604a2155c2ab065a0aba444c35110a30ffc42845ed828204f409b856881cb03942ba813b0b71039609c813f0bd90386070800901c9221e0208250910b01f40494883846211fa222c3bb049d0bce1d8815285df0bbc1798348870f11141c383ee89af13dc270448b8916135c19348818316079a439c10910e521fe06280f488ff119423f487d847e095a43dc23f0292010c00d487987360e3c12b4877877e095a253c2b1056a0c241a444a1878e010c129448d89f21282087c4e702a612342534083821e020a43ac4e909ad21ce1a48203023d074615c82b703a121c60a5816290df0314078484b86ae212a436c0db10d7036400d486981960842433c3710216028c095486588ca0dbc20a847c90c7052c1f48162893313a424c44c389f2130a284c4c309f2138a280c509085112de25b84f50a011426284850b09d5218642684fa90bf05340a78210909f032c00d41b1830606c2215c84f0855217627e84be8adf04fc09d856e90b7038c08c485987860952260c49f096b13dc254448f891e13020dfc1bf09d6142c25a4857818a006a42ac10b0255214e16c82fc90a310a4236884f89da13f627f84fc909b142c284484b843e047208dc1090235) (ReplayFast.packedGroup 6 0x1ce090857500020f5c019807307520eb41d787d30f920bdc43e407380e61ecc062800100b60f5c3e5827302bf0f3c12a84d700e901ce1eb87cb04e6068c090815f040e01ca17ac3bf0755057e0a383cf047601d427084f7095213142d5815e833712f4258412183460f5c3e58273079e08ec09087b30606097426584db095e0f5c1a5819a84af0ccc18841218f960f5c1398001024200cc1e7805b018a095427b84e1111a1d8c25c87c90fa61f3c11f82f710ed095611d84c504ba0bfc07a41a3800205ac3e241218f961e2c090819b8eee1f52090c3d704e60c0403184c509ee135419382eb0ef104761e7831881d305ac00040c1879e047204bc02d111a1424090408f912e0fba00fc41f0fa1003e05b875a80070da418a40018e2e0f5c144871703361f1402583d703361f141e880c104821c5c12b878b00021ecc00187c9001e139426d8495020e023a001c3d7020e068a000c71703361f141eb83d10ede1f1c07f81a30f9200041f784b9075a1f3c3e982f5003e0954038400187ae1c5c001819b0f8a0f4407f814705fe138427284f709b6126c254849502ba01c40db8001003e025c07442578e2e000c17f8781092e12f426c85af0ef1095624a84db095e0d2c22a87d4824308e41d784848183000c17f871707ae0fb43e5829f04760f3c026825d0996131426d84f709ca12443b187810fa61e2c03a888d07521f2411f804104a9003e02083d707de0ea41d687d305ee095a001c0030182003c034887e801f03041eb800f0faa0f34001871707da1f2c14f804d00c60c04265856309b6139443f888d07de1d8c00387c9075209543e940c18ede1f1c38b81670f8a012c3b787c707ae1c5c3c58105001e1f541e681a30f921e0424b84bd09ce0fbc25c87cf05ea1d6c1c58003060e1f2c1c4849309f2121c034802101ea032400c80c10196001403c877302460482183c04d00c6142c3c0400f8006003c3c584b310fd003e3b787c70e2e0f5c22a81670fa61f141d683d100960fbc1c2878080071c5c1eb87b30092066c3e280030faa0c140f8838680071ecc38b80ff0092066c3e2840b00e2007c00783d70f6611cc0cd87c507a21c5c02480ff081601c400e801f095a138427b84a908aa1f4c1d6814702ba06dc27184f909be000c1f3876f0f8e1c5c1eb869b01561dcc1608307068201ec3e88233097611443e7842d07ee0e32239c71707ae0fb43e5829f08e5102e1eb83d1092e125425e84db09ce12bc1f7834b00e70eb403987d4873b08ec3b241a3804a102c446412187ae1a7434d84b90f9e048410881a301710bd60d2839c830b0bd40c244ad87ae0fbc1d6807380e61f4a047c071095a023a0dec147037a05721fdc2390499066e3b781670f8d04861fd819a812f003c09080970a2501761e7889c801f1dbc3e383d7001e0172279c3cf04b50e1e1e8814702be12c425e84e709e60e1a3c0c0210ec11de63e9845d0fad1dde22c87d68edf02ec38b4765860609720ddc1470375043e1e8810e80fb01f41a44763875a01d23b0c10100e11d7e1fc8406870b0e1424b45ff882a220a1ebc3d70f9903ae06180f901d50c3e1208069061e099a12ac2f704a917e602082528bdb02a403b80310eb516be08282eb064d043e0a3810e8b57039c12e4587806601da2bac1030f150d0e1a1833d0621144e1a087728a1b0d0c18843d3847e00f412b43ab847e00f412943078a1a0d02103c23b03e20c1c10383ab099507061e9825a833707040cd807f0311111e22383a689eb013403144e98472009412643d788c21f5a103c14707b2057a087c1b902b9018e11d83d70602097202ec05d00c61c5c02f82730f95018e05582770ee601943e5405d808a018c38b805f00ba043a031c04501561dcc0318065021f043c10387ca834308cc1b982ae833306840cc8210898f130c2634319863212c21d5c4db095d003e003800f07561f3c25dc1a5012512e61d583ee8967016c38b84ad80c202ac3b9449d87de070e44884e0811f00843c580c5004a1f2411f801f003a1a7434d80bb01561f1c3b9807b0036053c0a6808f0422048c0e18340811f0684088808e837706ec0ae438d828e0f441c642e784720ecc173824c863312f4266825a862f0c5c19d8318890b0ba41264477847e21621a5c1f10695007e011801f0eb511ce07f83030b7d0c1e1eb830704b9103603a804d08171394038839189b612521a5c14704010bc607a800900ed08061e8805302bd04ae25684e9093904561b48261062103de1aa80f386c20dfa06ec23110c9032607b801101e502fe06280dc817310341c8840a81630d44044832d080a0654281808189de12ca00ac179002901d61e783ee80e7114c3eb4015802a032414a829300e601d405885c906e203942f685c9040207f4157812b010207ec072823f02320d6443b825707860f1c05f811501720d2a08ac75d0f261fdc3fa87c705d607b40c885fe810308fc06281150102006a08ac20304020454071818585e20d22094c3f9082d023e03d808e81630a341498075030a12e42b4401581920a3414a829300e601d400a812902d60e0c0c2856906ae046c22c837f114a21bc1ce836103f602c43b780af0fd61edc3ee85af0ff106161c185d306ce0cd40c2838f072216a416141258136006a05fc0bf0249058e117816282530a4c00a80c900e6)) (q (ReplayFast.packedGroup 6 0x12f61ee83a6845312f430882290c3907ce114844303e601e221ec43d074d065610a819481bf001c06f44d185560b8419644cf83c6078430444cb8546082a264c2dd0691131620886f683270224202819288e311b41958470897b089c115862a896f060c0f281ac83830b3c0ee822b08220702041c08b010512c6029845908fd0ab616782ac81f303e438744a1855e018442a433186620cd4163449d80b603c2002c2eb0009122613483ee86bb0d741fe4439811a06aa0dcc4f10871061e0c381b8824b027c09241b9854606e2049c11b114600e40494189848612c203fc07f031111fe1b9823308fd11ae1ac848888570ffc167842b08170ffc24e43fd845612821e0c3ad073d0e761da84b686bf0a241ce422d86be08b203cc22900f10c3e1a7846a805b00b4205403b878200ea14ac29507f901ae035830e85eb003c17a81aa8913046c451807b10d908b6116846e80f30d742444027891608cc225400580f2009c00241ff86e608cc0ff444b90aa122a223c5e5010e18b20acc44b088d00ee01d81a902b10bce01183b105e50e1e02583868257130c09544bb805e0edc1fd44b783da05520a9c02f076e054a125c3af0495096e145800e81af0ed40f6825a800b001406b44b38212042c2b44293877e00dc14981628963090416144ad8782101a254c27f04ea1b1205fc041017d1116026815c873f0f341f742058602111403141cb829a052c0e5419781da03bc00d4193832e07dc0c9413d827a14aa0ebc39f087d074e226836b03fd073e0e98205039d02c60c081d701611296116835f08e112761a8846c89230d942408380865b0d44196448b891612742f9446b843210dc23541c1892210a419781c109d9128e208888889431044238449d891604c42d842a985c20aa20f7c21903de11aa24dc3570235126616c8312892f104424842bd87260af224ac3630701124e16788888923140423841c183820ab2245c135027e15fa0f7c4b703dd1226221846e890f0d841c0438986aa0e02170c2e10a090af61cf840685230a441c4417187760c1a063c06110ad02f6063814e804305c43a682bd00420aec05e448586da0aba205c2ed081511ee1e883ee82570edc0954479807a07aa014c3b100510eae1e3804310f90af615e878484e300940384021804211e43b5402188f620fc0b8874d0512008212dc27102a9008615e8785004220b423d883f108a0ae412d42bd82e202ac3a6426785160eaa12dc41d10690086010801d007600e43ed87b102e21d34026825b07221d8212dc47b107e211420f87ff095e129411d818b03ce059c0db83870fc9008642281710e9a013423d883f0796096c0b8874d009a133413382bd09ca008423ec10700e1008623d883f02e21d34011802500421f6c41087b1078e21f417b825d109111ee0b8874d02f602ec3ff438b80820e2a0ddc3d5037509c613880d6817b02f441a447982e202cc3a64029805206340a9420b85b2082a001c2d900050cee19d837e82e305c43c28179015e1ffa0b8c1790ffe05f441f841f108a05c415d883488ef016423ac03100ed11ce01a808e888b122c26442718932128a0b8c4250ffe107442281690fca0b04416827104a2099c27283d102e21f6c1d883ee825700bc095439d80961e0202ac05507390ee61dc875e885b0e64203432980c60c04194440d91220942205c3b307f50ff601b83f78776058a1ebc0370753017c03b4329899221d4194433d867a0dfa1c6c367024d0e2e17b84768713017c186437186e2049a087c04f021d0e1e1e88146870b0efc0b1434186ce2152193c481070504661ab811886330dc41198854800b1264002430f87d206d2186c3dd03690c1e11f85f885e709dc20642f18212216a058c21b016109761398762847705141794155828a05520aec23b04b9051e0a3815c85c3137426942bd897a125a133c4db0995096627784d0838313fc267400589120012028c051038109561ab85d284a709d427a425180ae11d2127c23f110d093611f8444840f04244254189829a0622100c46508f107fe232847a822f042408b41198212046208fc109023d05660a4815883d708fc12841b988d20ff20dac24104cd053e0a781ea8347091417041278216049a096c10b0259058e11f8252824308fc12740e986de17fa04bc3e7061d014e232847c802b01ac431400f847e1282000c00f00a600041eb83ed002a0a62039c3cf0476127412c401f85b20c42007c001003e014c3e5807300ae1f140b487c700b601dc018800e80a703a41eb87c507a2007c34d80010d3a068c184830d036a1dcc15e834900a61f2413e80970f1600cc062816280a700040908052836b000400f812100b605e42f687c680a705e402941af84fa025a0d1c1210002007c02d82f082c702fc1ac80e2825708e4095412182421f1400f800100b6218c1f4814b04c203240b188668243000414687c904d209841eb83d10002007c02d80f5018a025c3c5408f835e07fc0da40538f8e000401b824107ae108c3e783bf04a5007e000816b0f661f1400f877307ae014c039800103460a343e483af04d20f440a381210f8e06e4047815c8257093417180e2803f014c03983d70242007c3e340eb80a6051c075812b0401068e029807307ae04843e381a30ee6007e160801e83470004029807300be17b2090c1790001) (ReplayFast.packedGroup 6 0x2460ee822b092d023e0c8818d0fe9005e37c818f0d850036006855d027e1492009c40b07fe140c12c82aa801b02d4006801306ae14b409c851c802702d4006856109160ffc1d08395080e0ddc2a3810b07360d8c121824509220d242b28417098900361b1824b07da0e841ca824100260034121823f002e0b54209829b058a04741ab840f080e024413680a5038e105404781ff04b5023e0bb808e83ff083c0ff82cf084d07fe27584ed109a13f413384a503fd09b61d082d5070604741cd85a884d30aec1c142678ace0cb429f425b8a5e04bc29b424b816a092c2a8813f0a39092e120823f05aa0a62107c3ff080214f205ac013001a09a403b80b4840b0d9c1ab838082df09d4144827f101103ee13582730e5502d607d826905ae02d207dc23f01f609d413582410a0202d4329816e831309f439a40fb816a08fc120850101f6195c0b740fb816a08fc1208501095209fc07d880e82df03ec26d411d86c6062207dc243048a0de41bd8348816b02d4120823f01f61c9c137872881f709e41358732816b09fc05a40c187ea0a6205ac241047e0a1413a88068167086c200834d08d9017601783fa80870dfc241403b85ce1424446402d88d2119c1208438804b0594012816f0d4e05cc05d864e804b146c0b9802500761964139802502e6146c01684e10076196402b8504807700940b9816f0ca2146c01684e1096a043c32482c1004a05cc332816f0ca2107c28d402d804a05cc0168655078e146c1e88469007612e42038662807700940b9802d0caa09a4007402d82e605bc01286510a360f441d7826d07de196413d841f0a161972012c51b005a009413b804b0239009601684b509c212bc1c884ab0986146c0b7803b004a01742734025804a00ee01d804309be0a2423d404388ce0f1421f82e308ba1b4c1d7828109d100ee1648247016a00ec059845d008502d61e88489001d02b621186da80bb017421284ee80bb1ad436a83e309f10096012828705021b22012c0250d6210943644025804a092c16786b50daa107c056805d0dd100b628d8289005901761608680808713d427f86e280770eb4375825b0dbd00b60b7851b007602ec1e8804b0d6200941d780430d7e0fbc1d784e309ca130c1c884e9005a09c41718689007e038c06280fb0d1d010e1d78467078a10fc17183fb0a1211ea01dc51b02de11a41a3820f067e0cdc0a4823f078e00ec021805d07ce1b041e086bf08ba1b0a02ec04300961acc3b186bf00ba02ce1e38467087e0bdc1af86888087139c02584e11122010c35e83e309e61aca021c41d09c2010c059867080870f1c133840d0d6500ee021851b016a108c060803b084a19d2060c4250dcd010e02581bb0a36043c273804309c202d410283e301820aec33f40c18a36012c0608042840b0f1c33c8267081a1b72021c04b0376139c1e3823f0a3605d42348347041e0cfc19b814900860f841f386dd04ba115437d40438846043c27383c708d208141f18043080e0082102c4e704b60faa021c3c109ce010c02583eb10f20aec171868505ee19f433f81050409146e0b9816f02ea198405d86b6897b11a423382410979144e0db84168a1b0ae434144ff87c6139c27f450b856e1992138c28104e1141644884f28a03140432a82750d8d1406135827f0cb113fe15b86c889f3107c374444f889e0c4227bc27304fa1b1a27ac41f0df913c612886e0883b107435a44ef883a1acc1f186bc89cf11a42338149047e0f1c1d344df875e0eb4368426d875e09b403a44dd855e122a26dc4db0e7609fc40744db84d609d439844d380b201da23ec04b08f9133e1ec889a81bf1c74135871e8023004406f411f86ae047a21ec35510a5039e0f480e688270b54447439d80560e720c3c413030d057e02b815e846b08d4108431386d20c4a21dc069036910e61f483a688670e3c0da43fd8a1a0b1a191c149064507260a181c880e70c0403942c3867e0d1c1614323829a06b218fc18f031a1d9a18dc31b0b6a0c7c31c431b86460c6c2db43d382c6002c1d343bd877e04821b9c3bf07a50a9e153860a857f0b6410582b1062507fe29b832d0a6507ce1ba85c883af16340e9c597016216ca0e4c1410a35066621d843c81bb0ff4430840a819b0ef40eb840680cf019c43840cb8b9208a41198373055e0c64072805303fe042423280cb03e6133c0e4821f08660842065c0cb045208cc0e9846501ca0dcc02982af09420c6407a80cd01ba06620abc1570871066608482bb057e1fec1a482cf06b2136a065c22904660dcc072846509a6128415780cb0466074c07a40cb843e042406580c50332045a26dc61b0c6e1894187864689a7134c11444d98a6204ec2ad44d785820aec14c44d389a6079a219c0cb0866053a114c2290c8604fc2e744bf8142073a114c5c906ee08a4112821703c608dc25f84fd0816135a114c61903ba08a2256c3bd087d08a626b85c906ee0ffc1a882cf09b208a420884ac89b3186409f85a089af18dc09f85c4861f085c187885d112912b60e084930852029c0fb81be8893085c24941fb842e11b201ec03d03f50b6e22482db062110c639082730e3d0fe61ac820a87cf0f9c21841ab83560fe4256428f851e01da0e5c22f0146072a1a7c437069e034c0f744d58432102a0f9c1e303ba1862073c0e703e5134e02981c70631))) (q (q (ReplayFast.packedGroup 6 0x1442063c00b027e031a073c1e9069d031e0a18522817f042c232823310bd02ee0f181e10a7501d6081810701fa1c0a00cc5030a0e0204247819503f208da005c00b0672120403a85170a32149c10981e30032124c1bb84110a2901d60058339027e02ec2a4835704aa12042af845908ba153407381e90ab20d3c2ab801f00ea029200cc553027e147a005c0a906c60d5c2438109001600641d2838901c60bc40d1811b0406087c4428348815302ec0548518817704fc09c852a815304ec288407380e602a429a40b587460e5c10f8407064502b625383fc815304ec294407b8442088c2a04075872e002c145816280e704d4097852a80e30d8c16a837c80db03ec3934059845e0d02028c48106ca1134028849107060ccc02c4069845e0032030c8550942011202ec2610625016615b831080ab0bf405f82f880a30dac100400d86ce0d0400682ae807301ec01c800c809b21540fe88a2803f0d8400f400d801a031a025c00d033101260068124808b00342354043801a056201dc00d032d00c6006886c805f003444f402d801a0e9a00dc00d003500a62b785b102721792012c03703d5008e20083ff0bf9005e00b802f0086008c0148661005a05e436c80290cc21adc0188059004a1a7c23a807702d619dc01b86ab031a1b2c02b8153093e12d40dd82bb0de100c635b80af0d0500b60218023005e005c014866102f2008c0178043002e00a433082b90d0600c435b80a90ced00a6232848308b20dd4379810700521b64055850c8053013413a83288047012c01181d5004a00bc014806d02fd00a60258023008600bc014803b057200b201dc2b70076107c21186f704fa0a4c36740298046010c014804909ee0a4c13980ac8053008c025802f002e117422c805500a21384448802909e21ab2014c03b004a014427184e1091a12d402286990d5200a4087867308ee19fa022c891004a0c0403184cf008a1a5423a80290cdd012e01181d50086005c012845902d6012c02e864d0cd619641d883cd009201d427083011122224a025c20d0412012a02ec0bb004501261398658805b0cfc104844a8047010c0178017004600b4353804908b20174360820d04120a241cf84e11122094c359804b83a20052016c02502b605fc02e83d1005a0fbc2708891067e0824225825105721aca016c27304fa1acc35882b705261af420c86ba8047005c021804b00ba11740168023051205e4234827304fa196432a82b70cca10643ba866280470f4419f820907de138c270848d096a008c22584dd00c205e4333839d0c9603140af82b90cb1008e0118387047606dc440402d802e010c025802d0512059c0bc864e805b0cfc104844b02ce05e4327802d05e60ae4354404b804a119434b848308b20dd4034816700961a52034c025051205e4326404b804a1a8c19f8209089605e4326810700960ca415c869880bb117402ac02507620eb4350405188f60fbc1e686ac8087010c00b404982d61942021c33f066e1194021403180620ea201dc1d5004a05fa017c461002d00b6083864e802f00b437a80170dc600bc13a803a805f00b437a80170dc600bc22d83010e0100be01686f5002e1b8c01786fd009213340cd816d0d5e015c0dd817b0d850126267816d0d5d00be01686f5002e1b8c1ed846908ca05b435783d900ae133c266819b0a26051a016c0170dc6009435283b104e600b40398700805b00b437e80170dc609cc1e780250d4a0ec422a83ef0dfe138c270848d11220e7402a80510d1a1a4c34380c500c2057c07a86af05fe05ac222866c805b005c3718273079e119c232802d0d5e0f94017816b08aa114433686ff05fe11140e1825c805f00342338469002e1b8c01686af11320f940a5827307da0cfc1a2870106220c04231843503320f0c31186450da60b9417481ef03d218a2016c273004a1a941d88057005a097c380402d80ae00943528273079e0ec423d84e11122057200bc0490e020cfc1a280170da600b43498315060a01ac35781f10c5209f413f86f5052219b2016c0170da60124380802d0dea00bc13f803b82fa19b2017c00d00d201243808017005a1bd41ee846908ce0fcc03883a6805b009435286d3076e00bc23383cd04fa00ec0d7888d0dfe1a3427180c5098604ac02e803905c612b405a40178092005c1f483dd0dea00b403480eb0092005c1f483dd005a1abc0e381910cd903ae144818f0cd900b638086f50d5e1a4c18281f101d607fc231401780921c0401286a5067e0d1407886f5076205dc1cf84e1096a005c3498315069601ac357401780921c0407886f5004a1a941d88177073e138c24681910cda008c11d81c70d5e052c0168167077e005a0e3c0250d4a1c0437a83b1073e008c272839108f90646034818f806e01da0bbc0f10dea0a24141866d02ee1bb2078c00d08d2119c1dd83d280e300640bd86c301e2153c0e581db0a8901260c880490cda01c4141827d031e1bb2038c097038d012604b869301fe0094352802305120124038839109ca0ec423d83ef0d5e0f2c37e8167056e072436141ff87161a320e4c4250dd9071e19f820909b905761f0846708ca114417f815d04e6064622d86f4831f1b4c0bbc2b705261bf420c86f8823b00cc02d8076816b1b4c37c80250d4a0834101867b0366064415340a585b20be2006c1c90019) (ReplayFast.packedGroup 6 0x165a009c095003201e41bb818d00a6051c05a8225059e04ec2b58357040e104c0428599042e0d4409e812d002613ec1978249109a11bc2ce80390321051e03c8377031a088c10b8351027a141c063c48f046d014e2408053081e112205ac19900d2168a03cc0b50b66031c2be85bb0ad20d5c209848b028e16d42d284d509f621341168441017e035c03c85ac828f081c04282cf0492004c10c85a4818f031c2b440b5816a065a096c21702a20b8420540b5826a078c1678569040e02141ab8413091602d42c482170026128c4448249028e103c2c1812d003502d61b18207010a12041c48217002609242c14019812a065400c85b3016a0ddc2cb40b58162163200cc21703c600642c78401027615c41ab814d0b8e08941bb859b082202d4209842905a216f20a6c58f0802078c0a683770b35053605c81b7029900660cd80190b26029c1bb858a8033085c20583ff03c600620cdc0b906ee0ffc0f1814d83ce0532048c2cf0121066609d8576832b02540ca85b3032f04d42c04195832a16340f08089059e086c2b4835708560564209827d091506561ff835103c604f409a85790033022400c414d890220020a3c1350af5029e1a883ff029a029c0e04095832a17142d085c904520c6404a8147081e12c20cac3770b9106462ca84430b3d0246048832b0381063e408827f0e7901b60b7806c81ab15b42da80d50b4906360ee81e30b2d05861bb81d281530ed405441098286163201dc03b01070ddc0f9404b82c2012a005c10906b2020c0c6815701de0a94005415186a205420b6c1e302d9006e10f801a831b04241fc4181851a0f5a056c369015905ee1b482be8033085400c41778446088430740d181a2187a01dc143028200ec0eb416d83ba07842fd416788b20c5a0afc4590685002e0b0800a82af11a42654115801e0bd40d640d985b2055c08a401b81b2006a0aec2d902be057403b415f806e00cc17d415d80b6017c24c415788a60bf2075c369055e03b40244067871e10b202ec05d01d60c4a00ac01508ae0f7c033831682ab0a2413e8728829f03b40a74153806e0e12086c10d099104f61ff81fa826f093c23c8116822320cc41887a910220bb41d9842f0151026600d80ba805f03bc076802e811f060c0f2821f02ad020e16c808f0625006e045801a807f017c147403b83e6042c1b6877d043e020c117818310aa0abc04c803b011a045c05d803f066e06cc10882bd017900e610f8359017600e408d40838282050c2cb85b3026e04442dd402f807600bc04141378632113404a847f081e051a00dc08d003504b60f2815e82230b341ff813681af04b406b813d0b86044409a85848223085c09d857306ae04442c88207043e01a4045808d0236167c00681d9046617341ab84130b7e0b2c25141118162044206bc13f027901a61ab8068800b035c002413d827a16da0a8c3ff05590536208814787fe0b3c0ee8889085207dc0fa81be827b04f409c85ea827b04f40a3414988f2093c08c4147826217da09ec377025a185c09e8607016218d209ec357043e02ec08d8635010a022c046835107fe00340e082330c8104b609685cb027e18fa096c141028616da041c2a5010504461bb859e81b705441e440c786ae1242032c23306821204026c26900a501161e181208073044406d804d0072011403280c680fb0db401d812c809b0db416c83590212049c42a804d0076082403e40eb84ca01da06bc0eb0aaa03ac1a8854b0432035a075c0eb027e1482097c017069104ae0b180a480d3087c103808b02360234034412583d604840038432821f0d5c10f820701e300e408d40eb842e0d4406bc239047a0b3c1ff82a90815031e1b68498811f05841ac810904c2023a05fc16106d20d6408482d906220454047c265002e082c15182a50015018e18f808e80af015c1358063098e12ea05dc21f114502d627584ed109a13f423840b386ee122a054c1ed03720552005c00b02b900e6005803880d3002c034400d80160032030c00b00c101ee00584bc8097002c025404980160122022c00b0089010e00580428077002c01d4031801600c2016c00b0059006e005801a80e70bac01580d68017031c0548339001601cc05a853b06ee150c0c0821b017601cc1d1839700f615342a4840903d2100405986b9038902ee0a9818b0175002e00585d480f701ec095407380e6059c078813b01d6087c0058483017e0492078c07302ce0e8c1cb814d0a8603c410f84070aa605241ff8351010a07042af80bf09020492078c14d0a8601cc09e852b06a6154c1ff80870382043a039c1d5028e03c4295821d00e60ddc097840f02d904be029812f02db124c2a9414782ce0e8c1cb8109043e101c00580cb0286032c2a983ff0df2051c42f416783ce05360058377024905260a68149043e06ca0aec04b02b9058616c836904c6113a0afc161097d05761ac803110a5035e06180d682b70ae40e74159880a134207ac009000e03d2047c08f0eb903ee13a80fa814b0d54052415383ba054c0ea80b502b2075405a81cb00e505660788542829708c40a54153818e14ea0a3c12505a608bc1198146829710540e6413d89b2050c09e41478abe150c09bc35b012104be2a184110abd04ae2a682270a8504960928535028614e2092c137026a156a087c4810abd03c609d80eb827e)) (q (ReplayFast.packedGroup 6 0x296052802281cb0e2401140dd911e008a06cc3610045032e1b1802281930b5401140c58902008a060c383004502d61c08022815f0dec011409186f2008a047c357004501f6158834280e301c407c871480e3041407f878680d302d40ad405d8046087c0348357011e01f402e849d00b6031403b811f00e20b54130809101820dcc1d584b680bb01f4047805d01be02ba03ec023011e0d5c03e803f111d01f601180690192035c0c181e50296023c10f835702e605f425b80cb0ebe01f41df805709ae134a065c023039e104c26940af8046087c24d403b853a00ea040c4130045010e186800707ed008e00680e5027e1724021821f00460202048c35901b1015e02b80af01b9022606586330112100c04883770c29032e06581310b69043e41880b1102903c603f8027103d031e06386e500fe196a063c09b009e197a036c2bb0572004a021c043018d015e03680568047008c45183190342008c078410b827204fc2f34109894e10ea07bc0f7011a009c40740f78e76021439840ef86f604ba076c0ed011601fc39b40ed8e86023441340eb81d61cb4058874281d7009c03f8818816f02dc39b80850e5902de013808d101502ce05b80b10165037606e830506021db206ec77f06061dc206dc74901621cc206ac08b010a2072069c739010a1cba026c03702c600941c7804c81a30d841aa838108ba10f2067c10701fa1c4a065c5f5027e160a05ec051103502de3f480850fd902ce04587e6804f09fc01340b184fa009a054c2d1004d026e142802681270c84013408d84ea009a045c273004d021e1378026810b09ac013407f8512009a027c283004d006600c80d48037013c00d407986ae046401982f080eb009c05e824d00f1014613c802680170144005406f864a009a036c30306021ee202bc7b5060a1fc2029c06f004d00e601c82a1004d013602f82b1020206d2017c29f005e009a024c42f005500ee0368027812a033c01d863109020254067803b0c620d94013804d091500ee04a803b088e0124316403b812a033c04a862d012a00ec04a848b06ce029c05886310c0202a4013404987fe024401dc0b30c2500a603a800c8047008c005c00b0b91008e06b80d1063a036c1ac80e4802b0054095401b87aa06f2009c00b00260cc41b682c702be121a009c00b0026048c189833302ce1252009c01301d6004c1b6801b058d0066046808b0bc5004e003837700160db415783410032004c01d8029021e081405c845d004500a60058019005100ee005836d055e0d04009803b0016006408e800708ea0464029403b80160064009800d0076136c126804100fd00ee006846100da01040844023801a00a4087816d03ce00ec2c38023020e1c8a011c023010a10dc08387248077046423b803b0046012406980848093041c38240138026080c005810b02020d0415980f6802b0294020843c8027002c1a0800b00260b5424280ef01da0374106836d0216026c02482b30126040400a80cb00ae00a4070800d08b601fe0378103016e1c1a02bc11d08ea00a4029c037001a014c0068325027e021a00ac10b0016083415981010136024c076804901460b54077836d06f60d24185805710e200541c7839900ce048403f802900da05a4073405785aa044c16a800d023a11d401b8035005205e402b8052822700a400680e1021301bc08481030e0d042623080b7820609cc3854057816e040c192878f0f321e343c880570f11014e081805282030d5410540138026002a07dc1dd03c61852073c47508e5037606e82c300160b5400b409386ae043c04940dd821608441b682af05b6053a065c2570701002e0058095827e0032043c633010e17a2029c75504d609e43ab82b90eb1002e06e80e50196034404084650016039c06d40438316014c10d8043012900be0178285050609bc39a402f805e0a2413a882281e70ccc19d40e3866a0cf206fc2d905ba038a05ec0df04fe09d43f34079886209d414487ec80cb176410b80650bbe03cc2e883770bae01e420884930bb5019607985d100ca02f2079c1350bb103a61ff84010be100ee3ca81010e45003601d800c81bb00ec31340db807618ea068c03b0b71033e01d862e819700ec31040c78076182205ec03b0bb9012e0258852816b060c0d581b08153043c0d0402d88ce11a4016409f80be06d2025c1570095025601d86090c6e02c430c4081807608a2021c03b0c12078411486370172022420582cf0856056428183ed048e020407481870326114c06d8042810b10041ff860c810710040424061817a08d2029c0cb0077050c041803b00a60864030403b807605042dd406186b605042d980dd0b2d015616c8055000500ee3be814300760dbc0f982330636018410f814102c20422046c0d501a2022e06780d30bd100ae01580a880c7018c000408587fe180a03cc1db00f101b6036816f01f6062203ec393071e114203cc1df0bad014e0a181410b4900e601c8155031d00e613c8283050a1caa017c73d04e61cca00dc2a500f9006616a82610027044c079400d812a006403c80130b6604ec2b885b303c6081c034859b0036027c006401b803600e42e0400d8b66087c0f1806902ee166c1ab811b040e022c046800d0466171c10b838d005e035c1ae80c70a1d00e618785a68027025400c8079002601942dd8377014e) (q (ReplayFast.packedGroup 6 0x4047800d0ad204e400185ee800b0254000800706ee0034047810b0272023c00240078002023c2b44005814e1782000c0810001000e18c84b1057603fa000c003000200140178007010d00160008003000a05e40b5800d012601bc06b811f001602cc00480fa80170014006809301ae047c01240098126035c08f806f001202cc00581e30112181402e80110032046a005c1e30c7900260058034800b00140018001001a024c06b800b004200ec004801b003e010422c8026801300ec090842100260022002c00500060004065800d0126035c007801f08b20392007c03b00b2002607c8568800b000c0008035001e00ec00280090306087c08a4009813a028415d82b30076008401e80090406040405c803e801f00d404e80a10566000c000802100760794002803d0012080c08080f88013045c0188136800b028c2b44001806a03640028015001205e40b9805f01e611d42c3800f0182003423a8077000202a4073806302720192004c015000a03640018039018e002402080df025e023c45380e08013001400680a90206002200ac00501c500260298708800b00140048097004500260048003000a118c00a83c300650026001800508c60adc0bc811f019a0122002c2b70572099422c845d015e000400b802b000a002425980ad003900160148004805702fc02a402981b20ac4086800d056e0ae413284b3015a00a41b880e10132020a001c03508c203041f983f1005a05d40be846108be116c006802300a6000c25987510e3601bc217802b0e1e05c405280f701c2023c0844027823207aa011c02301fa0032011c0370f7e032401187c3006e1efc34886930162022c03f87bb0f7a013438a4023806e1efc0138297052a1eec04280230f79009e01b87bf01921c543488693004e02343dd87bd049a010c453817a806f0b240604023804606043dd80b102fa1f0a011c715004e01fc3dd87c302e201c400640218046022c01040238cbe023436b402180fe195a00dc8a7009500460088586801f023c439400781d20092002c00501da001405b800708ae0eec06580e50241001e002824d003e00d2002c005000e091c0754007800e032c23080b4800f00140138007015e1d3a003c00701521cfa003c027000b008400286ef0d9a0eec03d4005800e008425980450562013c011800f04c60404002824d00a204240578462801f12cc011800f05720adc0358125008600dc00d40058966008c00782b90562040423c824f049a1da43d687d90f0620f43e080c3020a051402381ed0009013e02282b9000e02ac3bd4045808a001c04d8812808b001c01084b3008a015c080824d009d01160038021008a015e021804e80371f643c1883b0fc620f43d6801b09820e72022c335000e00842598045009f026c4174045849a05c40254007804212cc39687430cc60eec0908163114e001c186820b05620372010c4b300fe1cb4331804f0e7e00843a58023808a032c15882ee8043013c39f86630966008c01082b5012e1c44007871905620144092818501ae1c34049807280a30ac404b8101049e00a2011c42f009e1cfc33184b3001e1c6401182e300561c3401bc0cb05620612011c00f0e32093c38682eb0055000e04980030046014402b882b006e035202bc08b0162203401bc03700ee016c087405180a21ce4045874680a3023403f882a8047041c08e80230006017c0c0858702061ebc05887a08047000c0118051106601fc3a04051809e026c3a3400382fa014c001872f012601443a080d700ae008e06780d90cd20c2403e80230ea5000e02b83f7077609340b8800700f6229c186800300c2041404d868b094e1eaa030c8a70cd2012a02bc09302fa015c04680d3049a007c06b40578e72041401387a702e22032024c0610092015a030c0491081015e423841f1001012602484190846200a024c84308361ff201fc24d004a03bc03a403382420c1c0b1802901a203d200ac0f101b5002601f8475001201e2000c0490066059c06280b900ce0af400a8001006601240068061015e035c2288569017611dc0d2805680c30dc4036811c809300cc00a8067018a016c03b800901ea12741bb8129002500ce00080af0122005403380b9002e0ae402f809f0562043404c8049003b024409385688003116400a801d00be01dc054815308c21174000401d802a054c00e4015857a019c05c80c5002e11840198091015e005401d82b9017a01240938111033e069c0d4819d09660594034806082231184019809100ce005401d82b9002e02bc05c8049024e04440358569017606940bf4111856202bc048801704ca043404c8568817b00a4024c4b30211005622e83bd077e005401ac0d701260032019c03901d20ef200ec0870772044a000c0bd003a00d40198001001a01bc08880b1102e01243ce411f81b2229c0ae40e9914e0372041c0e90266020a08ec09301ad046606580e4821f0c5c06b4087810e013c08740878232021c028880882330464408411b8236021405887a482371e7c045879a82330214411410f811602c440340bd821e013c05e40ef81da108c20d8829011a1d12011c0ef004503460688022809b0134011407980f2008a089c2df0045005600a80228203040401140ff864e008a079c0f30045038e071802281f30524011401f803e008a02cc0590045) (ReplayFast.packedGroup 0 0x95000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13212 : (runProg 6 (evenMask 217) (s13212,get4 s13212 0) p13212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h62 h64 h72 h80 h84 h92 h102 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s13212 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7681 u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u93 Z1487 93),(R u62 (R u56 Z2749 56) 62),(R Z5454 u96 96)⟩,⟨(R u65 Z233 65),Z1834,(R u124 Z3296 124),Z6140⟩,⟨(R u16 Z576 16),(R u44 Z2197 44),Z3876,(R Z6712 u64 64)⟩,⟨(R u29 Z1044 29),(R (R Z2484 u80 80) u108 108),(R (R Z4928 u76 76) u102 102),Z7150⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7761,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 Z1554 29),(R u56 Z2852 56),(R (R Z5603 u90 90) u96 96)⟩,⟨(R u103 Z345 103),(R Z1870 u108 108),Z3489,Z6392⟩,⟨Z724,(R u44 Z2251 44),(R (R Z4087 u76 76) u102 102),Z6823⟩,⟨Z1135,(R u113 Z2516 113),(R Z4974 u76 76),Z7255⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7836 u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u113 (R u65 Z1701 65) 113),Z2999,(R Z5742 u96 96)⟩,⟨Z406,(R u103 Z2022 103),Z3619,Z6488⟩,⟨(R u16 (R u8 Z795 8) 16),(R u109 Z2321 109),(R Z4374 u91 91),Z6861⟩,⟨Z1177,(R u113 Z2555 113),(R (R Z5022 u76 76) u102 102),Z7383⟩⟩,⟨⟨(R u65 Z125 65),(R u103 Z1796 103),(R u124 (R u92 Z3096 92) 124),Z6008⟩,⟨(R (R Z508 u76 76) u90 90),Z2133,Z3793,Z6596⟩,⟨(R u84 Z968 84),(R u109 Z2409 109),(R Z4556 u102 102),Z6977⟩,⟨(R u56 (R u8 Z1217 8) 56),(R u113 Z2612 113),(R Z5104 u96 96),Z7609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7735,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1492 93),(R (R Z2782 u120 120) u126 126),(R Z5459 u96 96)⟩,⟨(R u8 Z263 8),(R u44 Z1838 44),Z3323,Z6188⟩,⟨(R u109 (R u93 Z654 93) 109),Z2230,Z3880,Z6756⟩,⟨Z1091,(R u49 Z2493 49),(R Z4936 u76 76),Z7203⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7783,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1566 29),(R (R u56 Z2864 56) u64 64),(R Z5666 u91 91)⟩,⟨(R u8 Z356 8),Z1945,Z3498,Z6416⟩,⟨(R Z773 u80 80),(R (R u44 Z2267 44) u60 60),Z4122,Z6840⟩,⟨Z1140,Z2522,(R (R Z4984 u76 76) u90 90),Z7266⟩⟩,⟨⟨⟨(R u1 Z90 1),Z7846,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1723,(R u124 Z3028 124),Z5960⟩,⟨(R u65 Z441 65),Z2030,Z3647,Z6540⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2328 109),(R (R Z4426 u90 90) u96 96),(R Z6873 u64 64)⟩,⟨Z1190,Z2574,(R Z5037 u76 76),Z7523⟩⟩,⟨⟨(R u65 Z129 65),Z1818,(R u109 (R u93 Z3151 93) 109),Z6022⟩,⟨Z534,(R u44 Z2151 44),Z3823,Z6616⟩,⟨(R u84 Z1021 84),(R u109 (R u103 Z2419 103) 109),(R Z4904 u76 76),Z7022⟩,⟨(R u29 Z1255 29),(R u113 Z2617 113),(R Z5141 u96 96),Z7646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7742,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1499 93),(R u56 Z2796 56),(R Z5527 u91 91)⟩,⟨(R (R Z295 u72 72) u102 102),Z1854,Z3351,(R Z6290 u64 64)⟩,⟨Z714,(R Z2236 u108 108),(R Z4050 u76 76),Z6774⟩,⟨Z1114,(R u113 Z2507 113),(R Z4960 u76 76),Z7229⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7805,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1594 93),(R u113 Z2933 113),(R Z5716 u96 96)⟩,⟨(R u16 (R u8 Z362 8) 16),(R u103 Z2004 103),Z3506,Z6456⟩,⟨(R u16 (R u8 Z782 8) 16),(R u109 Z2313 109),Z4170,(R Z6847 u64 64)⟩,⟨Z1145,(R u49 Z2526 49),(R (R Z5002 u76 76) u96 96),Z7285⟩⟩,⟨⟨(R u1 Z101 1),(R Z1760 u102 102),(R Z3051 u91 91),Z5984⟩,⟨Z472,(R u56 (R u8 Z2049 8) 56),Z3675,Z6560⟩,⟨Z883,(R u62 (R u45 Z2337 45) 62),(R Z4516 u96 96),(R Z6882 u64 64)⟩,⟨Z1198,(R u49 Z2579 49),Z5058,Z7542⟩⟩,⟨⟨(R Z165 u20 20),Z1824,(R (R Z3235 u61 61) u64 64),Z6056⟩,⟨(R (R Z559 u76 76) u91 91),Z2171,Z3847,Z6660⟩,⟨(R u84 Z1027 84),(R u109 (R u103 Z2423 103) 109),(R (R Z4912 u76 76) u102 102),Z7066⟩,⟨Z1380,(R u124 (R u84 Z2663 84) 124),(R Z5213 u102 102),Z7658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7754,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u62 (R u29 Z1507 29) 62),(R u56 Z2841 56),(R Z5537 u96 96)⟩,⟨Z340,(R Z1865 u108 108),Z3417,Z6368⟩,⟨(R Z719 u80 80),(R Z2240 u108 108),(R (R Z4078 u76 76) u96 96),Z6801⟩,⟨Z1124,(R u113 Z2511 113),(R Z4969 u76 76),Z7236⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7815,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u49 (R u1 Z1669 1) 49),(R Z2970 u60 60),(R Z5732 u96 96)⟩,⟨(R u16 (R u8 Z368 8) 16),(R u103 Z2010 103),Z3575,Z6473⟩,⟨(R u16 (R u8 Z788 8) 16),(R u109 Z2317 109),Z4234,Z6854⟩,⟨Z1154,(R u113 Z2549 113),(R (R Z5007 u76 76) u96 96),Z7341⟩⟩,⟨⟨(R u65 Z115 65),(R Z1786 u39 39),(R u124 (R u92 Z3085 92) 124),Z5996⟩,⟨Z492,(R u109 Z2110 109),Z3732,Z6580⟩,⟨(R Z934 u90 90),(R u109 Z2362 109),(R Z4530 u96 96),Z6909⟩,⟨(R u8 Z1209 8),(R u49 Z2591 49),(R Z5091 u96 96),Z7552⟩⟩,⟨⟨(R u1 Z195 1),(R u44 Z1829 44),Z3258,Z6088⟩,⟨(R u44 Z569 44),(R Z2183 u108 108),Z3868,(R Z6688 u64 64)⟩,⟨(R u92 (R u84 Z1032 84) 92),Z2469,(R Z4922 u76 76),Z7113⟩,⟨(R u29 Z1474 29),(R u113 Z2708 113),(R Z5263 u96 96),Z7665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7684 u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u93 Z1488 93),(R u56 Z2750 56),(R (R Z5455 u96 96) u102 102)⟩,⟨Z244,(R u44 Z1835 44),(R (R (R Z3314 u96 96) u120 120) u126 126),Z6148⟩,⟨(R u44 (R u16 Z578 16) 44),(R u44 Z2198 44),Z3877,Z6748⟩,⟨(R u93 Z1070 93),(R (R Z2486 u80 80) u108 108),(R Z4930 u76 76),Z7158⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7770,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1555 29),(R u56 Z2853 56),(R Z5611 u90 90)⟩,⟨(R u103 Z346 103),(R u109 (R u103 Z1911 103) 109),Z3493,Z6396⟩,⟨Z767,(R u44 Z2255 44),(R Z4102 u76 76),Z6824⟩,⟨Z1136,(R u113 Z2517 113),(R Z4978 u76 76),Z7257⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7839 u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u113 (R u65 Z1704 65) 113),Z3018,(R Z5746 u96 96)⟩,⟨(R u1 Z408 1),(R u103 Z2024 103),Z3633,(R Z6492 u64 64)⟩,⟨(R u16 (R u8 Z797 8) 16),(R u109 Z2322 109),(R Z4378 u96 96),Z6869⟩,⟨Z1182,(R u113 Z2556 113),(R (R Z5023 u76 76) u102 102),(R Z7387 u64 64)⟩⟩,⟨⟨(R u65 Z126 65),(R u103 Z1808 103),(R u124 (R Z3099 u108 108) 124),Z6012⟩,⟨(R (R Z509 u76 76) u90 90),Z2136,Z3794,(R Z6600 u64 64)⟩,⟨(R Z988 u91 91),(R u109 (R u103 Z2410 103) 109),Z4568,Z6979⟩,⟨(R u56 (R u8 Z1221 8) 56),(R u113 Z2613 113),(R (R Z5116 u90 90) u96 96),Z7618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7736,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1496 93),(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z5464 u102 102)⟩,⟨Z281,Z1845,Z3324,Z6226⟩,⟨(R u109 (R u93 Z660 93) 109),Z2231,Z3881,Z6758⟩,⟨Z1095,(R u49 Z2494 49),(R Z4952 u76 76),Z7207⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7785,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u29 Z1568 29),(R (R u56 Z2866 56) u64 64),(R Z5701 u91 91)⟩,⟨(R u16 (R u8 Z358 8) 16),Z1947,Z3500,Z6428⟩,⟨(R Z774 u80 80),(R u45 Z2297 45),(R Z4146 u96 96),Z6842⟩,⟨Z1142,(R u49 Z2523 49),(R (R Z4986 u76 76) u90 90),Z7270⟩⟩,⟨⟨(R u1 Z91 1),Z1735,(R u124 Z3030 124),Z5964⟩,⟨(R u65 Z446 65),(R u8 Z2043 8),Z3649,Z6548⟩,⟨(R u113 (R u65 Z872 65) 113),Z2329,(R (R Z4427 u90 90) u96 96),Z6875⟩,⟨Z1195,(R u49 Z2576 49),(R Z5042 u76 76),Z7531⟩⟩,⟨⟨(R u65 Z130 65),(R u44 Z1820 44),(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6024⟩,⟨Z536,(R u44 Z2152 44),Z3826,Z6620⟩,⟨(R u92 (R u84 Z1023 84) 92),(R u109 Z2420 109),(R Z4907 u76 76),Z7029⟩,⟨(R (R Z1304 u90 90) u91 91),Z2626,(R Z5142 u96 96),Z7652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7743,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1501 29),(R u103 Z2829 103),(R Z5532 u96 96)⟩,⟨(R (R Z296 u72 72) u102 102),Z1857,Z3352,(R Z6292 u64 64)⟩,⟨Z715,(R Z2237 u108 108),(R Z4054 u76 76),Z6777⟩,⟨Z1118,(R u113 Z2508 113),(R Z4965 u76 76),Z7230⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7806,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1595 93),(R u113 Z2934 113),(R (R Z5718 u96 96) u102 102)⟩,⟨(R u16 (R u8 Z364 8) 16),(R u103 Z2007 103),Z3531,Z6460⟩,⟨(R u16 Z783 16),(R u109 Z2314 109),Z4196,Z6848⟩,⟨Z1146,(R u49 Z2530 49),(R (R (R Z5003 u76 76) u96 96) u102 102),Z7312⟩⟩,⟨⟨(R u1 Z102 1),(R Z1761 u102 102),(R u124 Z3079 124),Z5990⟩,⟨Z475,(R u56 (R u8 Z2050 8) 56),Z3677,(R Z6568 u64 64)⟩,⟨(R Z906 u20 20),(R u62 (R u45 Z2339 45) 62),(R (R Z4518 u96 96) u102 102),(R Z6883 u64 64)⟩,⟨Z1199,(R u49 Z2587 49),(R Z5062 u96 96),Z7543⟩⟩,⟨⟨(R u84 Z177 84),(R u44 Z1826 44),Z3245,Z6068⟩,⟨(R (R Z561 u76 76) u91 91),Z2179,Z3857,Z6668⟩,⟨(R u92 (R u84 Z1029 84) 92),(R u109 Z2424 109),(R Z4915 u76 76),Z7087⟩,⟨(R Z1383 u28 28),(R u124 (R u84 Z2669 84) 124),(R Z5258 u96 96),Z7661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7756,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u62 (R u29 Z1509 29) 62),(R u56 Z2844 56),(R Z5554 u102 102)⟩,⟨(R u103 Z341 103),(R Z1866 u108 108),Z3422,Z6370⟩,⟨(R Z720 u80 80),(R u44 Z2243 44),(R (R Z4080 u76 76) u96 96),(R Z6805 u64 64)⟩,⟨Z1125,(R u113 Z2513 113),(R (R Z4970 u76 76) u102 102),Z7248⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7833,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u124 Z2975 124),(R Z5733 u96 96)⟩,⟨(R u16 (R u8 Z370 8) 16),(R u103 Z2013 103),Z3589,Z6476⟩,⟨(R u16 (R u8 Z791 8) 16),(R u109 Z2318 109),(R Z4326 u96 96),(R Z6855 u64 64)⟩,⟨Z1155,(R u113 Z2551 113),(R (R Z5011 u76 76) u96 96),(R Z7361 u64 64)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1788 u39 39),(R u124 (R u92 Z3087 92) 124),Z5998⟩,⟨Z503,(R u109 Z2121 109),Z3756,Z6584⟩,⟨Z936,(R u45 Z2385 45),(R Z4534 u96 96),Z6951⟩,⟨(R u56 Z1210 56),(R u113 Z2602 113),(R Z5093 u102 102),Z7559⟩⟩,⟨⟨(R u65 Z221 65),Z1830,Z3260,(R Z6100 u64 64)⟩,⟨(R u16 Z570 16),(R Z2184 u108 108),Z3873,Z6692⟩,⟨(R u92 (R u84 Z1033 84) 92),Z2475,(R Z4923 u76 76),Z7132⟩,⟨(R (R u29 Z1483 29) u61 61),(R u113 Z2714 113),(R Z5420 u96 96),(R Z7666 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7685,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u93 Z1490 93),(R u62 Z2754 62),(R Z5457 u96 96)⟩,⟨Z247,(R u44 Z1836 44),Z3318,Z6160⟩,⟨(R u44 Z580 44),(R u44 Z2199 44),Z3878,Z6752⟩,⟨(R u93 Z1076 93),(R (R Z2487 u80 80) u108 108),(R Z4931 u76 76),Z7165⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7773,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1557 29),(R u56 Z2859 56),(R (R Z5620 u90 90) u102 102)⟩,⟨(R Z347 u72 72),(R u109 (R u103 Z1912 103) 109),Z3495,(R Z6400 u64 64)⟩,⟨(R Z771 u80 80),(R u44 Z2257 44),(R Z4104 u76 76),Z6826⟩,⟨Z1137,(R u113 Z2519 113),(R (R (R Z4980 u76 76) u90 90) u96 96),Z7259⟩⟩,⟨⟨⟨Z88,Z7844,Z88,Z88⟩,(R u113 (R u65 Z1705 65) 113),(R Z3023 u60 60),Z5768⟩,⟨(R u65 Z434 65),(R u103 Z2025 103),Z3642,Z6534⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2323 109),Z4382,Z6870⟩,⟨Z1183,(R u113 Z2557 113),(R (R Z5024 u76 76) u102 102),Z7493⟩⟩,⟨⟨(R u65 Z127 65),(R u103 Z1809 103),(R u109 (R u93 Z3147 93) 109),Z6016⟩,⟨(R (R Z511 u76 76) u90 90),(R u44 Z2147 44),Z3799,Z6606⟩,⟨(R u92 (R u84 Z1017 84) 92),(R u109 Z2411 109),Z4588,Z7010⟩,⟨(R u84 Z1228 84),(R u113 Z2614 113),(R Z5138 u96 96),Z7625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7739,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1497 93),(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z5474 u102 102)⟩,⟨Z290,Z1848,Z3328,(R Z6232 u64 64)⟩,⟨(R u109 (R u93 Z663 93) 109),Z2233,Z3883,Z6759⟩,⟨Z1107,(R u49 Z2505 49),(R (R Z4955 u76 76) u96 96),Z7215⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7789,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u29 Z1569 29),Z2893,(R (R Z5708 u96 96) u102 102)⟩,⟨(R u8 Z359 8),Z1948,Z3503,Z6444⟩,⟨Z776,(R u45 Z2299 45),Z4152,Z6843⟩,⟨Z1143,(R u49 Z2524 49),(R (R (R Z4991 u76 76) u91 91) u96 96),Z7278⟩⟩,⟨⟨(R u1 Z92 1),Z1736,(R u124 Z3031 124),Z5976⟩,⟨(R u65 Z447 65),(R u8 Z2045 8),Z3651,Z6552⟩,⟨(R u113 (R u65 Z875 65) 113),(R u62 (R u45 Z2332 45) 62),(R (R Z4470 u91 91) u96 96),Z6876⟩,⟨Z1196,(R u49 Z2577 49),(R Z5046 u76 76),Z7540⟩⟩,⟨⟨Z141,Z1821,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6028 u64 64)⟩,⟨Z551,Z2156,Z3827,(R Z6628 u64 64)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R u109 Z2421 109),(R (R Z4910 u76 76) u96 96),Z7059⟩,⟨Z1327,Z2628,(R Z5143 u96 96),Z7654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7745,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1502 29),(R u103 Z2833 103),(R Z5535 u96 96)⟩,⟨Z300,Z1860,Z3357,Z6352⟩,⟨Z716,(R Z2238 u108 108),(R Z4066 u76 76),(R Z6778 u64 64)⟩,⟨Z1119,(R u113 Z2509 113),(R (R Z4967 u76 76) u91 91),Z7233⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7810,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1604 u91 91) u96 96),Z2946,(R (R Z5719 u96 96) u102 102)⟩,⟨(R u8 Z365 8),(R u103 Z2008 103),Z3536,Z6464⟩,⟨(R u16 (R u8 Z785 8) 16),(R u109 Z2315 109),(R Z4210 u96 96),Z6850⟩,⟨Z1147,(R u49 Z2531 49),(R (R Z5005 u76 76) u96 96),Z7334⟩⟩,⟨⟨(R u1 Z103 1),Z1762,(R u124 (R u92 Z3082 92) 124),Z5992⟩,⟨Z478,(R u103 Z2061 103),Z3725,Z6572⟩,⟨(R Z907 u20 20),(R u109 Z2356 109),(R (R Z4519 u96 96) u102 102),Z6907⟩,⟨Z1201,(R u49 Z2588 49),Z5068,Z7544⟩⟩,⟨⟨(R u84 Z183 84),(R u44 Z1827 44),Z3246,Z6072⟩,⟨(R (R Z562 u76 76) u91 91),Z2180,Z3861,(R Z6672 u64 64)⟩,⟨(R u92 (R u84 Z1030 84) 92),Z2435,(R Z4916 u76 76),Z7099⟩,⟨(R u29 Z1468 29),(R u124 (R u84 Z2674 84) 124),(R Z5261 u96 96),Z7662⟩⟩⟩,⟨⟨⟨⟨Z35,Z7757,Z35,Z35⟩,(R u62 (R u29 Z1510 29) 62),(R u56 Z2846 56),Z5580⟩,⟨(R u103 Z342 103),(R Z1868 u108 108),Z3427,Z6372⟩,⟨(R Z721 u80 80),(R u44 Z2246 44),(R Z4084 u76 76),Z6819⟩,⟨Z1128,(R u113 Z2514 113),(R Z4972 u76 76),Z7249⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7834,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u124 Z2986 124),(R Z5737 u96 96)⟩,⟨(R u16 (R u8 Z371 8) 16),(R u103 Z2016 103),Z3613,Z6480⟩,⟨(R u16 (R u8 Z792 8) 16),(R u109 Z2319 109),(R Z4336 u102 102),Z6857⟩,⟨Z1167,(R u113 Z2553 113),(R (R Z5012 u76 76) u102 102),(R Z7369 u64 64)⟩⟩,⟨⟨(R u65 Z117 65),Z1789,(R u124 (R u92 Z3091 92) 124),Z6000⟩,⟨(R (R Z506 u76 76) u90 90),(R u109 Z2122 109),Z3763,Z6588⟩,⟨(R Z959 u20 20),(R u45 Z2394 45),(R Z4536 u96 96),Z6974⟩,⟨(R u56 (R u8 Z1211 8) 56),(R u113 Z2604 113),Z5097,Z7570⟩⟩,⟨⟨(R u65 Z227 65),(R u44 Z1832 44),Z3261,Z6104⟩,⟨(R u44 (R u16 Z572 16) 44),(R Z2185 u108 108),Z3874,(R Z6700 u64 64)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R Z2482 u108 108),(R (R Z4926 u76 76) u96 96),Z7137⟩,⟨(R u93 Z1484 93),Z2731,(R (R Z5434 u90 90) u102 102),(R Z7677 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7733,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1491 93),(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z5458 u96 96)⟩,⟨(R u8 Z262 8),Z1837,Z3319,(R Z6168 u64 64)⟩,⟨(R u44 (R u16 Z583 16) 44),Z2209,Z3879,Z6755⟩,⟨(R u93 Z1083 93),(R u49 Z2492 49),(R Z4932 u76 76),(R Z7187 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7782,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u29 Z1564 29),(R (R u56 Z2861 56) u64 64),(R (R Z5658 u91 91) u96 96)⟩,⟨(R u16 (R u8 Z355 8) 16),Z1943,Z3496,Z6404⟩,⟨(R Z772 u80 80),(R (R u44 Z2266 44) u60 60),(R Z4118 u76 76),Z6839⟩,⟨Z1139,(R u113 Z2521 113),(R (R (R Z4982 u76 76) u90 90) u102 102),Z7263⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7845 u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1712,(R u124 Z3026 124),(R Z5797 u102 102)⟩,⟨(R u65 Z440 65),(R u103 Z2029 103),Z3644,Z6536⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2325 109),Z4384,Z6872⟩,⟨Z1184,(R u113 Z2558 113),(R (R Z5028 u76 76) u102 102),Z7504⟩⟩,⟨⟨(R u65 Z128 65),Z1815,(R u109 (R u93 Z3150 93) 109),Z6020⟩,⟨Z522,(R u44 Z2150 44),Z3800,Z6612⟩,⟨(R u92 (R u84 Z1020 84) 92),(R u109 Z2412 109),(R Z4620 u102 102),Z7011⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R u113 Z2615 113),(R (R Z5139 u96 96) u102 102),Z7643⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7740 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1498 93),Z2787,(R (R Z5523 u91 91) u102 102)⟩,⟨(R Z294 u72 72),Z1851,Z3339,Z6248⟩,⟨(R u109 (R u93 Z664 93) 109),Z2235,Z3886,(R Z6763 u64 64)⟩,⟨Z1108,(R u113 Z2506 113),(R (R Z4957 u76 76) u102 102),Z7228⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7803,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1593 93),(R u49 Z2895 49),(R Z5712 u96 96)⟩,⟨(R u16 (R u8 Z361 8) 16),Z1950,Z3505,(R Z6448 u64 64)⟩,⟨(R u16 (R u8 Z779 8) 16),(R u45 Z2303 45),(R Z4156 u102 102),Z6846⟩,⟨Z1144,(R u49 Z2525 49),(R (R Z4996 u76 76) u91 91),Z7281⟩⟩,⟨⟨(R u1 Z100 1),(R Z1759 u102 102),(R u124 Z3033 124),Z5980⟩,⟨Z471,(R u56 (R u8 Z2046 8) 56),Z3672,Z6556⟩,⟨(R u113 (R u65 Z876 65) 113),(R u62 (R u45 Z2335 45) 62),(R Z4514 u96 96),(R Z6877 u64 64)⟩,⟨Z1197,(R u49 Z2578 49),(R Z5050 u76 76),Z7541⟩⟩,⟨⟨(R u8 Z159 8),(R u44 Z1823 44),(R (R Z3234 u61 61) u64 64),Z6052⟩,⟨Z556,Z2170,Z3830,Z6656⟩,⟨(R u92 (R u84 Z1026 84) 92),(R u109 (R u103 Z2422 103) 109),(R Z4911 u76 76),Z7060⟩,⟨(R Z1330 u28 28),(R (R Z2652 u20 20) u60 60),(R Z5147 u96 96),Z7657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7746,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u62 (R u29 Z1504 29) 62),(R Z2835 u120 120),(R Z5536 u96 96)⟩,⟨(R u8 Z308 8),Z1863,Z3359,Z6356⟩,⟨(R Z718 u80 80),(R Z2239 u108 108),(R (R Z4070 u76 76) u90 90),Z6798⟩,⟨Z1121,(R u113 Z2510 113),(R (R Z4968 u76 76) u96 96),Z7235⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7811 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1628 u28 28) u64 64),(R u62 Z2965 62),(R (R Z5720 u96 96) u102 102)⟩,⟨(R u16 (R u8 Z367 8) 16),(R u103 Z2009 103),Z3566,Z6472⟩,⟨(R u16 (R u8 Z786 8) 16),(R u109 Z2316 109),(R Z4220 u102 102),Z6851⟩,⟨Z1148,(R u49 Z2532 49),(R (R Z5006 u76 76) u96 96),Z7335⟩⟩,⟨⟨(R u1 Z104 1),(R Z1763 u102 102),(R u124 Z3083 124),Z5994⟩,⟨Z483,(R (R (R Z2082 u72 72) u102 102) u120 120),Z3729,Z6578⟩,⟨(R u84 Z921 84),(R u109 Z2359 109),(R Z4526 u96 96),Z6908⟩,⟨(R u8 Z1204 8),(R u49 Z2589 49),Z5088,(R Z7545 u64 64)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z1828,Z3255,Z6080⟩,⟨(R (R Z563 u76 76) u91 91),Z2182,Z3866,Z6676⟩,⟨(R u84 Z1031 84),(R u44 (R u16 Z2453 16) 44),(R Z4920 u76 76),Z7112⟩,⟨(R u29 Z1470 29),(R u49 Z2682 49),(R Z5262 u96 96),Z7664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7758 u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u93 Z1534 93),(R u56 Z2847 56),(R (R Z5601 u90 90) u96 96)⟩,⟨(R u103 Z344 103),(R Z1869 u108 108),Z3488,Z6380⟩,⟨Z722,(R u44 Z2249 44),(R (R Z4086 u76 76) u102 102),Z6820⟩,⟨Z1134,(R u113 Z2515 113),(R Z4973 u76 76),Z7251⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7835,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2997 u90 90) u126 126),(R Z5738 u96 96)⟩,⟨(R u16 (R u8 Z373 8) 16),(R u103 Z2019 103),Z3615,Z6484⟩,⟨(R u16 (R u8 Z794 8) 16),(R u109 Z2320 109),Z4368,Z6858⟩,⟨Z1172,(R u113 Z2554 113),(R Z5015 u76 76),(R Z7376 u64 64)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1791 u39 39),(R u124 (R u92 Z3093 92) 124),Z6006⟩,⟨(R Z507 u76 76),(R u109 Z2128 109),Z3767,Z6592⟩,⟨(R Z960 u20 20),(R u45 Z2398 45),(R Z4550 u96 96),Z6976⟩,⟨(R u56 Z1216 56),(R u113 Z2605 113),Z5101,Z7597⟩⟩,⟨⟨(R u65 Z232 65),(R u44 Z1833 44),Z3263,Z6136⟩,⟨(R u44 Z574 44),Z2189,Z3875,(R Z6708 u64 64)⟩,⟨(R u84 Z1038 84),(R (R Z2483 u80 80) u108 108),(R Z4927 u76 76),Z7143⟩,⟨(R u93 Z1486 93),(R u62 (R u56 Z2748 56) 62),(R Z5436 u90 90),Z7680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13212 ok13212)
