import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s39445 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056427) (lf 118756785979406) (lf 57349)) (node (lf 48932092846089) (lf 1134996726765027356) (lf 48932092846089) (lf 48932092846089)) (node (lf 100617327796375) (lf 7526983236581629083676) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1130538755527983112) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 13355901063) (lf 3162391) (lf 127554355527716) (lf 13355901063)) (node (lf 88255274414894044227608610) (lf 963869287243235380) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575917) (lf 94568603549726) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 12348489755) (lf 1826975) (lf 1826975))) (node (node (lf 112711552966797) (lf 3227973) (lf 17181884534) (lf 112711552966797)) (node (lf 1400875) (lf 6346382602065745772560) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 95669054717996) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 140754334187576) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004497941) (lf 3359103) (lf 1153052360986968152) (lf 29139004497941)) (node (lf 11544101008) (lf 7526983234382605828120) (lf 11544101008) (lf 11544101008)) (node (lf 14027415751) (lf 1135006070465888308) (lf 14027415751) (lf 14027415751)) (node (lf 131407344877742) (lf 1153003977105915912) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1204363) (lf 210014640652382) (lf 114359142055956) (lf 1204363)) (node (lf 7969822186296669536392) (lf 10603749406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772715033) (lf 7527046286976412385308) (lf 31339772715033) (lf 31339772715033)) (node (lf 761939) (lf 1130533258238197772) (lf 761939) (lf 761939))) (node (node (lf 84122371432581) (lf 3522847) (lf 107764488110136) (lf 84122371432581)) (node (lf 88858040197222780681601030) (lf 1335360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592311) (lf 100066161770526) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976714764496) (lf 15973179502) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9961448981879765196810) (lf 3178833) (lf 9076626836764408348708) (lf 9961448981879765196810)) (node (lf 11068316684945203691532) (lf 92368640737296) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14564237449) (lf 9297978762848117375020) (lf 14564237449) (lf 14564237449)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841))) (node (node (lf 810733704834072708) (lf 13087408144) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 64324987412501) (lf 6715389545532692463640) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071978771065127054) (lf 7896125297933001785398) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9224480056519836713138) (lf 8560027915313891016712) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630814725) (lf 3260675) (lf 90170020102166) (lf 4630814725)) (node (lf 846763051944411276) (lf 1008898681950502947) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101716973658265) (lf 7896017197248293535772) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 747682760227078164) (lf 1728715) (lf 1728715))) (node (node (lf 7453250302387237781643) (lf 3244331) (lf 135253084520516) (lf 7453250302387237781643)) (node (lf 31338833174565) (lf 1008918473160097859) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702584) (lf 9298122870339612098590) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1044925283906158628) (lf 1990891) (lf 1990891))) (node (node (lf 11745222791) (lf 3440993) (lf 1153040262869221412) (lf 11745222791)) (node (lf 1433647) (lf 100065222246416) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 6715425586424339398702) (lf 1663115) (lf 1663115)) (node (lf 8389501035) (lf 1130538760359821392) (lf 8389501035) (lf 8389501035))) (node (node (lf 84023517546408279848181766) (lf 89620398735384) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025301) (lf 810731500105793560) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556881) (lf 1008923970718318656) (lf 123709085556881) (lf 123709085556881)) (node (lf 974951) (lf 90169349013516) (lf 974951) (lf 974951)))) (node (node (node (lf 2617319431) (lf 3195149) (lf 9076536757075279380502) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 1008913530458210348) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564861) (lf 8265060165114212745244) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 10403102742) (lf 16980353229) (lf 16980353229))) (node (node (lf 81000834017453136398098436) (lf 3424567) (lf 135254426697816) (lf 81000834017453136398098436)) (node (lf 128104447402149) (lf 1135030262339436640) (lf 128104447402149) (lf 128104447402149)) (node (lf 1459221259480481796) (lf 8264961092519480180776) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6778560549) (lf 1130538757541249062) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940489) (lf 3482023) (lf 1153029269094957112) (lf 9731940489)) (node (lf 12819226767) (lf 6346382606463792283672) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871749) (lf 7896125293534955274286) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 140753326931995) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6715326495144419672198) (lf 878288799225069596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633258007) (lf 1134990677303099416) (lf 65424633258007) (lf 65424633258007)) (node (lf 103366625961301253300994070) (lf 10402988040) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913369) (lf 7305649320498383061004) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 155655) (lf 1711436585662906428) (lf 134149948997646) (lf 155655)) (node (lf 84122774184073) (lf 774706001822973982) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 9297870667660967264284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 10403020812) (lf 1777753) (lf 1777753))) (node (node (lf 13745036271621) (lf 3375385) (lf 135250937036836) (lf 13745036271621)) (node (lf 99517413531813) (lf 12215148598) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074909) (lf 7527055295275178770462) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348696) (lf 16845930564) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7527046286980976582794) (lf 3162439) (lf 7969741127546529169444) (lf 7527046286980976582794)) (node (lf 11745468587) (lf 7526974222785304559632) (lf 11745468587) (lf 11745468587)) (node (lf 15637995717) (lf 6715425585324827770924) (lf 15637995717) (lf 15637995717)) (node (lf 108203214782563847118569510) (lf 936856485035114564) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 92487031301390908245950482) (lf 9297870665461944008728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040845521) (lf 9298077846437966217268) (lf 16040845521) (lf 16040845521)) (node (lf 7315726417) (lf 107761266884616) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 1597587) (lf 1720439936224313406) (lf 130851816718356) (lf 1597587)) (node (lf 237595) (lf 963877533244899358) (lf 237595) (lf 237595)) (node (lf 35737953542169) (lf 9297933718055750565916) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 698139315632504846) (lf 778315) (lf 778315))) (node (node (lf 11342520453) (lf 3260709) (lf 127555697705016) (lf 11342520453)) (node (lf 88859811120685952352403462) (lf 123156241842240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 10603724830) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214430691536) (lf 16509747227) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 96216999387275) (lf 3408215) (lf 7969885242734605287460) (lf 96216999387275)) (node (lf 11068532865973856010252) (lf 94567664025616) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638077577) (lf 1008900880973955116) (lf 15638077577) (lf 15638077577)) (node (lf 15638257833) (lf 1044943975603830854) (lf 15638257833) (lf 15638257833))) (node (node (lf 17044108140551) (lf 734172511369134104) (lf 17044108140551) (lf 17044108140551)) (node (lf 64324987297813) (lf 7895981166252251250712) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 123157516910646) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566517) (lf 8560036922513145774088) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074084997) (lf 3375365) (lf 108861718052886) (lf 11074084997)) (node (lf 8117414155484147122316) (lf 1135014319756378152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 833265998702641304) (lf 7527091322972686172188) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1663131) (lf 1130512368053829652) (lf 1663131) (lf 1663131))) (node (node (lf 42333143932939) (lf 3391789) (lf 129755660517446) (lf 42333143932939)) (node (lf 57728185999399) (lf 1135019269370642508) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 774711499179786280) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 828753601303609382) (lf 1990819) (lf 1990819))) (node (node (lf 9346855575561) (lf 3539297) (lf 1153049058962374692) (lf 9346855575561)) (node (lf 61026049777679) (lf 963849490866372624) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132727140421) (lf 8264952088618760306734) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693645) (lf 1130534362850115672) (lf 7315693645) (lf 7315693645))) (node (node (lf 87421443301511) (lf 10939990040) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759956) (lf 8264952076524132401176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 138552156323916) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 108861046964236) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4764852231) (lf 3211535) (lf 7969822184643240591382) (lf 4764852231)) (node (lf 417827) (lf 95668450885678) (lf 417827) (lf 417827)) (node (lf 2056381) (lf 138548935098396) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 828744798566572054) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049483) (lf 3506491) (lf 134155988795496) (lf 95118293049483)) (node (lf 101716168335497) (lf 6198790635077291409424) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026932878448541828) (lf 1008898681950699560) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241445) (lf 1130512370469748792) (lf 15638241445) (lf 15638241445))) (node (node (lf 1204243) (lf 3252619) (lf 1153030368606601272) (lf 1204243)) (node (lf 131404458746023) (lf 702645109048705048) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323589) (lf 123156980039726) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 1108016360619688046) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7896026205551489900678) (lf 810737553593761820) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 9298077831044803428376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 828747552714588168) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986683961) (lf 9076536751577721241612) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1138821) (lf 141304224653501) (lf 6789140487533087719438) (lf 1138821)) (node (lf 119307280507017) (lf 819744752982736926) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515577) (lf 92369446043676) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 828747552983023628) (lf 6510288921) (lf 6510288921))) (node (node (lf 9740061028098481635332) (lf 3440925) (lf 108862791794726) (lf 9740061028098481635332)) (node (lf 6641602578041397330052) (lf 1008906378532012067) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8389107741) (lf 9297942726354516951070) (lf 8389107741) (lf 8389107741)) (node (lf 123710025179345) (lf 16846028880) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 17043571204107) (lf 3293511) (lf 9076545771971115532324) (lf 17043571204107)) (node (lf 15772016811) (lf 6715326490739862650896) (lf 15772016811) (lf 15772016811)) (node (lf 14027382921) (lf 7896017206044386557996) (lf 14027382921) (lf 14027382921)) (node (lf 15638257831) (lf 1130522266879852612) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657349) (lf 734172510832263184) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388627) (lf 6715371531134182948888) (lf 12282388627) (lf 12282388627)) (node (lf 16040681615) (lf 8265105214304626065460) (lf 16040681615) (lf 16040681615)) (node (lf 202317388120144) (lf 127552476479496) (lf 202317388120144) (lf 202317388120144)))) (node (node (node (lf 1409359877) (lf 17249042656) (lf 6789140490831622602772) (lf 1409359877)) (node (lf 1302683) (lf 1135014319085289502) (lf 1302683) (lf 1302683)) (node (lf 3825639449) (lf 7527055294175667142684) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 882790748645785614) (lf 1810643) (lf 1810643))) (node (node (lf 11342651529) (lf 3211559) (lf 135252279214136) (lf 11342651529)) (node (lf 100617059360903) (lf 13690830883) (lf 100617059360903) (lf 100617059360903)) (node (lf 516143) (lf 112160789856286) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 2097307) (lf 1925349) (lf 1925349))) (node (node (lf 96217938927759) (lf 3359067) (lf 9002902910864219226148) (lf 96217938927759)) (node (lf 12684992677) (lf 7527055287578597376016) (lf 12684992677) (lf 12684992677)) (node (lf 1044949476048404616) (lf 8265060173910305767468) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040960235) (lf 1130537660177088582) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238650327059) (lf 774702701744513048) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593222676) (lf 6715398552731947221016) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712333) (lf 9298167919530025418806) (lf 1712333) (lf 1712333)) (node (lf 138554908754148) (lf 1153030365385375752) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 135249997512726) (lf 13221601413)) (node (lf 10551960965571011592206) (lf 94568939257900) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499763) (lf 9297978754052024352796) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 1044920335634071572) (lf 8389402717) (lf 8389402717))) (node (node (lf 42333143965709) (lf 3359023) (lf 118761215164496) (lf 42333143965709)) (node (lf 57727112224777) (lf 14362894422) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 8264925063722461151272) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1130512369261789222) (lf 7852597349) (lf 7852597349))) (node (node (lf 1224988445433233416) (lf 3309923) (lf 1153056755543883812) (lf 1224988445433233416)) (node (lf 11142328850567594852366) (lf 9298077826646756917264) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 7896026214343152943150) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 1130533264412213352) (lf 7315497005) (lf 7315497005))) (node (node (lf 118207768879239) (lf 963853888912908312) (lf 118207768879239) (lf 118207768879239)) (node (lf 1499191) (lf 100065759117336) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 123159664394326) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805189939383) (lf 129751768203276) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 9597689991) (lf 3408145) (lf 1153040261929697302) (lf 9597689991)) (node (lf 1466531) (lf 1008901980485435427) (lf 1466531) (lf 1466531)) (node (lf 2056383) (lf 6715371534432717832222) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 1044920335768289302) (lf 778327) (lf 778327))) (node (node (lf 95117487743109) (lf 3408193) (lf 134156257230956) (lf 95117487743109)) (node (lf 15637749925) (lf 6715299469142098378768) (lf 15637749925) (lf 15637749925)) (node (lf 1468229558381068294) (lf 123156577386536) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16443547845) (lf 1044936279022436408) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3219847) (lf 9076770962947600744504) (lf 10134659219)) (node (lf 11745468561) (lf 8264843990133075312664) (lf 11745468561) (lf 11745468561)) (node (lf 121509793800333) (lf 9298167915131978907694) (lf 121509793800333) (lf 121509793800333)) (node (lf 909419) (lf 140754334695542) (lf 909419) (lf 909419))) (node (node (lf 31337759301653) (lf 918841536836894748) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957911) (lf 8265105198911463276568) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881943) (lf 972862740790706184) (lf 122610110881943) (lf 122610110881943)) (node (lf 7047159865) (lf 1153051256375050252) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1138823) (lf 9445872513900345000124) (lf 1153022669206519822) (lf 1138823)) (node (lf 119309428007049) (lf 918823944785068062) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655861) (lf 6420241642551826022428) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 936833944040112140) (lf 14564384921) (lf 14564384921))) (node (node (lf 9731907719) (lf 3359007) (lf 130853024677926) (lf 9731907719)) (node (lf 8412526040113556504708) (lf 1135007172595253302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 7896017198347805163550) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474265) (lf 16846225512) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 25840603750411) (lf 3391821) (lf 7969822192339821985828) (lf 25840603750411)) (node (lf 59926403964965) (lf 8264852992934283558928) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564335813) (lf 7527091331768779194412) (lf 14564335813) (lf 14564335813)) (node (lf 16577781959) (lf 1130534361507938372) (lf 16577781959) (lf 16577781959))) (node (node (lf 6641530511650192507012) (lf 89619861864464) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 8264898033328603856920) (lf 1482805) (lf 1482805)) (node (lf 1071978771065159878) (lf 963870381587300406) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577896691) (lf 135249057988616) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 7969822183543728963604) (lf 2483134469)) (node (lf 10478020865789331144716) (lf 819747502097350696) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825541145) (lf 9297942725255005323292) (lf 3825541145) (lf 3825541145)) (node (lf 1827027) (lf 1130533258372415502) (lf 1827027) (lf 1827027))) (node (node (lf 2885787659) (lf 3326247) (lf 127556503011396) (lf 2885787659)) (node (lf 8486285992611741450374) (lf 963882476215304227) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 117658348077086) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 882795697320525860) (lf 1925351) (lf 1925351))) (node (node (lf 10671480971) (lf 3539291) (lf 8707836070477622345764) (lf 10671480971)) (node (lf 15906349229) (lf 98965710602256) (lf 15906349229) (lf 15906349229)) (node (lf 12175328511995280900106) (lf 138550008840236) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943787) (lf 1044949473161969744) (lf 16040943787) (lf 16040943787))) (node (node (lf 84022336846697872777953286) (lf 810731499300347928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 7895990173451506008088) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712273) (lf 1135019264605519936) (lf 1712273) (lf 1712273)) (node (lf 1135041812513980596) (lf 78074720927756) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 7231862348606289805445) (lf 3260681) (lf 7305649325995941199894) (lf 7231862348606289805445)) (node (lf 855771350710796430) (lf 963864884028997667) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516139) (lf 1008892084880932892) (lf 516139) (lf 516139)) (node (lf 8389369885) (lf 1130537656821645332) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217805837) (lf 3391797) (lf 134154378182736) (lf 42334217805837)) (node (lf 10920940896786378440712) (lf 16912769148) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1613893) (lf 8264952085320225423400) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1130531060959739942) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956877) (lf 3285391) (lf 1153049059096592422) (lf 9731956877)) (node (lf 16040452267) (lf 8265105194513416765456) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114947084) (lf 963865983540789294) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 1130538761970434152) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985488007) (lf 1134996726496591896) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772698647) (lf 918817891968090136) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 698134917183275016) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 17181016076) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10134610055) (lf 3490067) (lf 107763145932836) (lf 10134610055)) (node (lf 55528894308389) (lf 918833290969448500) (lf 55528894308389) (lf 55528894308389)) (node (lf 2056347) (lf 9297915704756752678942) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 1130538756467507222) (lf 1843423) (lf 1843423))) (node (node (lf 112711552868493) (lf 3522881) (lf 135255903092846) (lf 112711552868493)) (node (lf 12416524425) (lf 7895891089861657165840) (lf 12416524425) (lf 12416524425)) (node (lf 1892551) (lf 9298167911833444024360) (lf 1892551) (lf 1892551)) (node (lf 7449944167) (lf 1130534360702631992) (lf 7449944167) (lf 7449944167))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 1153052358839484472) (lf 7748434236364146507923)) (node (lf 11678351528) (lf 6420178589958019465240) (lf 11678351528) (lf 11678351528)) (node (lf 8707800064226900869260) (lf 8264961099116549947444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909359) (lf 1153002877594271752) (lf 909359) (lf 909359))) (node (node (lf 48932092846103) (lf 963856087935901724) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802505339063) (lf 6346391615862070296604) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 1130533257969762312) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338057388088) (lf 101164599672846) (lf 1693418338057388088) (lf 1693418338057388088)))))) (node (node (node (node (node (lf 90117) (lf 2072701) (lf 127552879132686) (lf 90117)) (node (lf 10330428896601853558792) (lf 1134992876326379548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968320663) (lf 86871887822876) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 140747891343368) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 13356032135) (lf 3211543) (lf 129753378816036) (lf 13356032135)) (node (lf 88255274378863047984037892) (lf 1135006073083625524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575901) (lf 7895981169550786134046) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 12349300792) (lf 1843297) (lf 1843297))) (node (node (lf 6346382602072256233604) (lf 3260741) (lf 6789149506826970382372) (lf 6346382602072256233604)) (node (lf 3154485291) (lf 6420169578360718196752) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 7895990184446622285868) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 891820483057057819) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465157) (lf 3383707) (lf 1153056759033544792) (lf 29139004465157)) (node (lf 1466419) (lf 86871619387416) (lf 1466419) (lf 1466419)) (node (lf 14966988999) (lf 112162266251316) (lf 14966988999) (lf 14966988999)) (node (lf 7449976937) (lf 90169080578056) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1335435) (lf 210014640652350) (lf 118757188632596) (lf 1335435)) (node (lf 972878684850667656) (lf 13087522846) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825655849) (lf 94568469331996) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 1130537656284774412) (lf 761931) (lf 761931))) (node (node (lf 9731907717) (lf 3178789) (lf 108863999754296) (lf 9731907717)) (node (lf 88859811120685952419553314) (lf 548928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592303) (lf 8264961087021922041886) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 16846274670) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9961448981879765196806) (lf 3211601) (lf 1153022670682914852) (lf 9961448981879765196806)) (node (lf 11068532865973856059428) (lf 7895963147455695224848) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15637979273) (lf 918828887084367916) (lf 15637979273) (lf 15637979273)) (node (lf 860263) (lf 140754334285892) (lf 860263) (lf 860263))) (node (node (lf 810733705035423876) (lf 1008895936393117712) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339638464533) (lf 774702703086764056) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978770662473870) (lf 8265060179407863906358) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007157) (lf 1153011673687425032) (lf 2007157) (lf 2007157)))) (node (node (node (lf 78582687194285503361908741) (lf 3293443) (lf 91269531746326) (lf 78582687194285503361908741)) (node (lf 990878240020267148) (lf 1008898686447255592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 833265998702641304) (lf 8264952078723155656732) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 3309867) (lf 17181474884) (lf 1155085)) (node (lf 22542605918217) (lf 1008918479804039244) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223028284) (lf 9298167906335885885470) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925315) (lf 1130531060825522212) (lf 1925315) (lf 1925315))) (node (node (lf 11745353871) (lf 3473761) (lf 8781695104366632828964) (lf 11745353871)) (node (lf 25841409253391) (lf 9297978747454954586128) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 7527082325669036064814) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 1044953871208480856) (lf 7315742797) (lf 7315742797))) (node (node (lf 87421443301523) (lf 918823944382414872) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702322458773) (lf 7527082313574408159256) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206673) (lf 1135030259721961536) (lf 15101206673) (lf 15101206673)) (node (lf 974935) (lf 91268860657676) (lf 974935) (lf 974935)))) (node (node (node (lf 4764803079) (lf 3244301) (lf 7305658333195195957270) (lf 4764803079)) (node (lf 303139) (lf 1135001675037114412) (lf 303139) (lf 303139)) (node (lf 1548467) (lf 9298077833243826683932) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 738672804676984854) (lf 14832738461) (lf 14832738461))) (node (node (lf 86321394720907) (lf 3359035) (lf 17181638744) (lf 86321394720907)) (node (lf 12416524455) (lf 1135030264486920288) (lf 12416524455) (lf 12416524455)) (node (lf 15369609413) (lf 918826688061112360) (lf 15369609413) (lf 15369609413)) (node (lf 15906709733) (lf 140748629696550) (lf 15906709733) (lf 15906709733))) (node (node (lf 14026940557) (lf 3539313) (lf 7674737348549831868472) (lf 14026940557)) (node (lf 16040583343) (lf 6420169582758764707864) (lf 16040583343) (lf 16040583343)) (node (lf 112713566560397) (lf 8265060175009817395246) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 140754334613612) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7895918115861830975622) (lf 756694358065217564) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 112160387203096) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 738675560167014408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 7969732107153134878732) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 155659) (lf 1711436585126035516) (lf 135249460641806) (lf 155659)) (node (lf 101715094462613) (lf 878296495940796446) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 6346436651858344083484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288983) (lf 16845471756) (lf 6510288983) (lf 6510288983))) (node (node (lf 22541666230281) (lf 3424537) (lf 17181212708) (lf 22541666230281)) (node (lf 99517145063557) (lf 12214362166) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107765) (lf 95668115193886) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 13288824902) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7527046286980775231620) (lf 3211591) (lf 8560036937906308562980) (lf 7527046286980775231620)) (node (lf 11611234443) (lf 85771570872336) (lf 11611234443) (lf 11611234443)) (node (lf 13356277897) (lf 810742495222071340) (lf 13356277897) (lf 13356277897)) (node (lf 16040927463) (lf 1130517868833275972) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321931657363) (lf 3506559) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282405043) (lf 6346436649659320827928) (lf 12282405043) (lf 12282405043)) (node (lf 14966988943) (lf 117659824472116) (lf 14966988943) (lf 14966988943)) (node (lf 202317522370664) (lf 108860778528776) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 7158066364012550996100) (lf 17249042656) (lf 134150351650836) (lf 7158066364012550996100)) (node (lf 253979) (lf 1008895937332641822) (lf 253979) (lf 253979)) (node (lf 4362543157) (lf 6641611578635998052380) (lf 4362543157) (lf 4362543157)) (node (lf 778267) (lf 10403037198) (lf 778267) (lf 778267))) (node (node (lf 92919001391241) (lf 3309861) (lf 129754720993336) (lf 92919001391241)) (node (lf 100617059377319) (lf 123151745310784) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309023) (lf 963857187447767070) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 16510050422) (lf 876647) (lf 876647))) (node (node (lf 9731956875) (lf 3424599) (lf 8560181053094384680996) (lf 9731956875)) (node (lf 11611234469) (lf 8264916043329066860560) (lf 11611234469) (lf 11611234469)) (node (lf 15638143113) (lf 1135001672419377196) (lf 15638143113) (lf 15638143113)) (node (lf 128108541542568) (lf 1130531063107223622) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 30238650343447) (lf 878287699444989976) (lf 30238650343447) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 8264916047727113371672) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448785) (lf 138550679928886) (lf 5436448785) (lf 5436448785)) (node (lf 13724936101522781798452) (lf 1153012773199069192) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 114359276273686) (lf 13221568645)) (node (lf 1302559) (lf 783720904101576748) (lf 1302559) (lf 1302559)) (node (lf 101717040758936) (lf 100066027552796) (lf 101717040758936) (lf 101717040758936)) (node (lf 9224371956932425629850) (lf 1130517865612050452) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 15944059559941) (lf 3440941) (lf 130855172161606) (lf 15944059559941)) (node (lf 57727112241161) (lf 14362001443) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 8264916056523206393896) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1130504672680280102) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898509) (lf 3162467) (lf 9076861023945032040484) (lf 44531361898509)) (node (lf 11142112669538808283150) (lf 1008885487811166224) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 9297969756748374245422) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693613) (lf 1098997066737025112) (lf 7315693613) (lf 7315693613))) (node (node (lf 100615985504407) (lf 10201096216) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002839869819446395028) (lf 9297969744653746339864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 8265105227498765598796) (lf 16309182611) (lf 16309182611)) (node (lf 7986896951) (lf 114358605185036) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2617434119) (lf 3244303) (lf 9076626829067826954262) (lf 2617434119)) (node (lf 1351843) (lf 918829992434565166) (lf 1351843) (lf 1351843)) (node (lf 1564851) (lf 8265105201110486532124) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 1130504671606538262) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093899) (lf 3522875) (lf 135255500439656) (lf 112710479093899)) (node (lf 128105521160359) (lf 6346364587667236257808) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 112161460944936) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1130517868027969592) (lf 16443613413) (lf 16443613413))) (node (node (lf 1543675923) (lf 3424633) (lf 8781587028970692018232) (lf 1543675923)) (node (lf 131403384938639) (lf 7526974227183351070744) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 138550143057966) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 1130538762373087342) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7896026205551422750854) (lf 819744752848519196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 117657945423896) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 1130504670667014152) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852597337) (lf 9076626823570268815372) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1204357) (lf 141304224522429) (lf 7305649321597894688782) (lf 1204357)) (node (lf 119309428007063) (lf 89620801388574) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558581) (lf 7895963154052764991516) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054346977304) (lf 1130504670935449612) (lf 1549291054346977304) (lf 1549291054346977304))) (node (node (lf 9740061028098951421958) (lf 3473693) (lf 114360350015526) (lf 9740061028098951421958)) (node (lf 8412526040113757855906) (lf 1008906383028650038) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685058221) (lf 810734798640676894) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 14496784472) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 17043571204103) (lf 3342663) (lf 1153012775078117412) (lf 17043571204103)) (node (lf 8633859947400709554314) (lf 711647910256951312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638143175) (lf 8264952087519248678956) (lf 15638143175) (lf 15638143175)) (node (lf 16577847527) (lf 1044942876092203076) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339658901) (lf 878287698908119056) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308953267) (lf 756688304577249304) (lf 16308953267) (lf 16308953267)) (node (lf 14966907023) (lf 9298167918430513791028) (lf 14966907023) (lf 14966907023)) (node (lf 7986913395) (lf 129751499767816) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2483101701) (lf 2105568) (lf 7231862348601457147924) (lf 2483101701)) (node (lf 1269907) (lf 774711505823563816) (lf 1269907) (lf 1269907)) (node (lf 35737953443865) (lf 95667980976156) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810635) (lf 1130512367651176462) (lf 1810635) (lf 1810635))) (node (node (lf 6198790635083801870468) (lf 3227943) (lf 17181376568) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 13691543628) (lf 127005875364007) (lf 127005875364007)) (node (lf 516127) (lf 7896125284738862252062) (lf 516127) (lf 516127)) (node (lf 1990885) (lf 2097403) (lf 1990885) (lf 1990885))) (node (node (lf 10671497359) (lf 3391835) (lf 9076689887159191650340) (lf 10671497359)) (node (lf 11611185293) (lf 95667175669776) (lf 11611185293) (lf 11611185293)) (node (lf 1044953874094915720) (lf 9298077842039919706156) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906726091) (lf 1130538759688732742) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836371475) (lf 774708756306296856) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973740197) (lf 783709902341521432) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206733) (lf 13690830912) (lf 15101206733) (lf 15101206733)) (node (lf 1135041812513980596) (lf 1153049057083326472) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 17181098006) (lf 11074183301)) (node (lf 10551960982613777399830) (lf 918828892922937388) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499755) (lf 918820090991345692) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 1130531059751780372) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217707533) (lf 3408175) (lf 127557308317776) (lf 42334217707533)) (node (lf 57728185999369) (lf 15033720928) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630403) (lf 6715425583125804515368) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 972868789379727398) (lf 7047258181) (lf 7047258181))) (node (node (lf 1225023080250851340) (lf 3342691) (lf 7674674288259443916838) (lf 1225023080250851340)) (node (lf 11142328850567594819598) (lf 117657408552976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947140) (lf 8264961095818015064110) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 1071984265065775208) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782161559) (lf 963877532842246168) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772796967) (lf 7896026202248525037592) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 138552827412566) (lf 48934106587159) (lf 48934106587159)) (node (lf 135805928259798) (lf 130851279847436) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 1153051257046138902) (lf 10134560903)) (node (lf 1351717) (lf 1008901984982138926) (lf 1351717) (lf 1351717)) (node (lf 1466539) (lf 756691603112132638) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1130531059885998102) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787525) (lf 3440961) (lf 135255768875116) (lf 112709673787525)) (node (lf 101716168319113) (lf 684626312492679184) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736550504384708614) (lf 138549740404776) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 1130531062167699512) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 3375485) (lf 1153040264211398712) (lf 12013707411)) (node (lf 11745435793) (lf 9297861658262689251352) (lf 11745435793) (lf 11745435793)) (node (lf 130305886822541) (lf 819754092523339828) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 76974940848136) (lf 7449960495) (lf 7449960495))) (node (node (lf 48929945346069) (lf 10940022812) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669491) (lf 9298122867041077215256) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 1130522262853320712) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862825560) (lf 82472901722126) (lf 1693418338862825560) (lf 1693418338862825560))))) (node (node (node (node (lf 1204359) (lf 9445872513899808129212) (lf 1153040261392826382) (lf 1204359)) (node (lf 828746454143238280) (lf 918821190502998046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558569) (lf 6641602571436743295004) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272217) (lf 972862741059141644) (lf 15101272217) (lf 15101272217))) (node (node (lf 92919001325703) (lf 3408159) (lf 134151559610406) (lf 92919001325703)) (node (lf 1368103) (lf 1135007169977540662) (lf 1368103) (lf 1368103)) (node (lf 16980091053) (lf 8264952079822667284510) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474257) (lf 15838961772) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 25840603750407) (lf 3457357) (lf 8560118002699601379364) (lf 25840603750407)) (node (lf 33538124849165) (lf 9297870661063897497616) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638077637) (lf 100067101294636) (lf 15638077637) (lf 15638077637)) (node (lf 16577781927) (lf 1098986071620747332) (lf 16577781927) (lf 16577781927))) (node (node (lf 702645114753925252) (lf 918841536031588368) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339638579237) (lf 9297915701458217795608) (lf 31339638579237) (lf 31339638579237)) (node (lf 999913480043151502) (lf 1008906378532094006) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443662547) (lf 17180983304) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630618117) (lf 3195139) (lf 1153022669609173012) (lf 4630618117)) (node (lf 10478164998020038606868) (lf 92369916002344) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101717107974313) (lf 810733699129049116) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 1098963530759962638) (lf 1827019) (lf 1827019))) (node (node (lf 9597722763) (lf 3375401) (lf 129755526299716) (lf 9597722763)) (node (lf 8486322021408760414342) (lf 963882481382768716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015575691422) (lf 123155906297886) (lf 105015575691422) (lf 105015575691422)) (node (lf 1990887) (lf 891802896575283236) (lf 1990887) (lf 1990887))) (node (node (lf 11745222795) (lf 3318163) (lf 8781623046772594769956) (lf 11745222795)) (node (lf 15906218125) (lf 8264952072126085890064) (lf 15906218125) (lf 15906218125)) (node (lf 1679563) (lf 8265105209906579554348) (lf 1679563) (lf 1679563)) (node (lf 15772246187) (lf 1130531063778312272) (lf 15772246187) (lf 15772246187))) (node (node (lf 84023517438318590189256710) (lf 810737553325326360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702859493557) (lf 8264925054926368129048) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101206673) (lf 14362001472) (lf 15101206673) (lf 15101206673)) (node (lf 138554908639412) (lf 81373255860236) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1105927) (lf 3293449) (lf 7969732112650693017622) (lf 1105927)) (node (lf 999886538786652302) (lf 963864889196724268) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516123) (lf 1134992876326354972) (lf 516123) (lf 516123)) (node (lf 15101305037) (lf 1107970730417373204) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000833945388945089052676) (lf 3424565) (lf 135253889826896) (lf 81000833945388945089052676)) (node (lf 10920940896786378424328) (lf 16912449603) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1459221259950268482) (lf 819747495453573160) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7315693605) (lf 1130533259983028262) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059469) (lf 3375473) (lf 1153051258119880742) (lf 114908697059469)) (node (lf 12819226791) (lf 9298167898639304491024) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939107644646129676) (lf 1008901980485582894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 140754334580840) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532423) (lf 1134990677303123992) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508519) (lf 10201071640) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 698136016694919176) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805122822326) (lf 6125057699778824273932) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 11208351879) (lf 3178773) (lf 108862657576996) (lf 11208351879)) (node (lf 29140078338053) (lf 12080930868) (lf 29140078338053) (lf 29140078338053)) (node (lf 9224227824150015983770) (lf 6641602572536254922782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 11007123492) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049477) (lf 3547567) (lf 17181818990) (lf 95118293049477)) (node (lf 15637881001) (lf 8264825971336519286800) (lf 15637881001) (lf 15637881001)) (node (lf 1630343) (lf 6641611587432091074604) (lf 1630343) (lf 1630343)) (node (lf 7047274567) (lf 1130537659237564472) (lf 7047274567) (lf 7047274567))) (node (node (lf 1220629) (lf 3473789) (lf 1153055657374416952) (lf 1220629)) (node (lf 95669055717520) (lf 6641539518842936737816) (lf 95669055717520) (lf 95669055717520)) (node (lf 8707854109071898132620) (lf 12080119860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 82472499068936) (lf 7449927727) (lf 7449927727))) (node (node (lf 31337759285257) (lf 963859940924637212) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 6420178592157042720796) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1098963530357309448) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693417238545760312) (lf 107761669537806) (lf 1693417238545760312) (lf 1693417238545760312)))))) (node (node (node (node (node (lf 155653) (lf 1711436585663037532) (lf 129751902421006) (lf 155653)) (node (lf 10330573028832560988180) (lf 756694358199435294) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7010591510958326464662) (lf 7895918118056491204636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 140754333794312) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 7305658333200028598407) (lf 3277079) (lf 130852890460196) (lf 7305658333200028598407)) (node (lf 88255274414891845003001860) (lf 100066497396790) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389140541) (lf 8264916051025648255006) (lf 8389140541) (lf 8389140541)) (node (lf 53332555800657) (lf 16845832248) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7526974222789667537028) (lf 3293509) (lf 7231871364596804927524) (lf 7526974222789667537028)) (node (lf 3020251147) (lf 6641530507245635469328) (lf 3020251147) (lf 3020251147)) (node (lf 14027382981) (lf 8264925065921484406828) (lf 14027382981) (lf 14027382981)) (node (lf 7986798631) (lf 1130512371275055172) (lf 7986798631) (lf 7986798631))) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 1153051262549065832) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 7895918115857467949080) (lf 3691421747) (lf 3691421747)) (node (lf 16040730823) (lf 7896125296833490157620) (lf 16040730823) (lf 16040730823)) (node (lf 7449976913) (lf 91268592222216) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1597579) (lf 210014640521278) (lf 127553281785876) (lf 1597579)) (node (lf 972878684850651272) (lf 963857187447529502) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825655833) (lf 7895981168451274506268) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 1107970729880502284) (lf 761883) (lf 761883))) (node (node (lf 92919001325701) (lf 3195173) (lf 114361557975096) (lf 92919001325701)) (node (lf 88859811084653856798556166) (lf 1597504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592287) (lf 9297978755151535980574) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 16375832692) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9961448981879698046982) (lf 3244369) (lf 7305793448880598712356) (lf 9961448981879698046982)) (node (lf 11068532857727317475340) (lf 6641602564839673528336) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15638143185) (lf 11543248940) (lf 15638143185) (lf 15638143185)) (node (lf 860261) (lf 1130517868967493702) (lf 860261) (lf 860261))) (node (node (lf 1237015) (lf 1134986279256612880) (lf 1237015) (lf 1237015)) (node (lf 64325255864357) (lf 7527046284777389129752) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 9298077847537477845046) (lf 1712209) (lf 1712209)) (node (lf 68727329415221) (lf 6789149491433807593480) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 101165136543766) (lf 9463472261)) (node (lf 990895282651873428) (lf 1008913530189774888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717040857256) (lf 9297969746852769595420) (lf 101717040857256) (lf 101717040857256)) (node (lf 1728667) (lf 828747553519894548) (lf 1728667) (lf 1728667))) (node (node (lf 15944059559947) (lf 3326251) (lf 114362497499206) (lf 15944059559947)) (node (lf 57727112241189) (lf 1135019267223158860) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028280) (lf 6420241649148895789096) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 1071946881670430756) (lf 1925283) (lf 1925283))) (node (node (lf 6420178585566483398790) (lf 3490145) (lf 9003056033251550101540) (lf 6420178585566483398790)) (node (lf 61026049810471) (lf 918813493921579024) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921925) (lf 98967723868206) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742765) (lf 1130533263338471512) (lf 7315742765) (lf 7315742765))) (node (node (lf 100615582834835) (lf 918841536568459288) (lf 100615582834835) (lf 100615582834835)) (node (lf 6936804533563976614036) (lf 98966247473176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718232147) (lf 117661435084876) (lf 7718232147) (lf 7718232147)) (node (lf 974903) (lf 101164465455116) (lf 974903) (lf 974903)))) (node (node (node (lf 1543626759) (lf 3326221) (lf 1153012774138593302) (lf 1543626759)) (node (lf 319523) (lf 810743601377476654) (lf 319523) (lf 319523)) (node (lf 1548459) (lf 117658213859356) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 738675561106538518) (lf 16980353181) (lf 16980353181))) (node (node (lf 95117487743115) (lf 3391803) (lf 129757942218856) (lf 95117487743115)) (node (lf 11342766217) (lf 5756068777307456864272) (lf 11342766217) (lf 11342766217)) (node (lf 13758931077) (lf 11274813480) (lf 13758931077) (lf 13758931077)) (node (lf 16443580645) (lf 140754334040102) (lf 16443580645) (lf 16443580645))) (node (node (lf 14026940553) (lf 3195253) (lf 7969885253729721565240) (lf 14026940553)) (node (lf 16040452239) (lf 6641530511643681980440) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871693) (lf 9298077843139431333934) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598572) (lf 1099009161364930670) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7896026205551489900690) (lf 774708756574732316) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93694038668630720082395158) (lf 7896125281440327368728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511405016791359471638) (lf 747682759421771784) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986815065) (lf 8560027917512914272268) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224719085) (lf 17181032462) (lf 77978150488493595035746308)) (node (lf 119307280507029) (lf 783715955963707422) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651826838) (lf 6420223628153316507676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 738675560435449868) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 9739988966106397196292) (lf 3375389) (lf 101166210285606) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 963870386754863158) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094009373) (lf 7895990176750040891422) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315920) (lf 16845946950) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7527046286980976582788) (lf 3227975) (lf 8781397866791225835556) (lf 7527046286980976582788)) (node (lf 15772000427) (lf 6346391609265000529936) (lf 15772000427) (lf 15772000427)) (node (lf 14564335815) (lf 7527082324569524437036) (lf 14564335815) (lf 14564335815)) (node (lf 16577798375) (lf 972885277557686299) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190675) (lf 3539327) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 6420223625954293252120) (lf 12148170899) (lf 12148170899)) (node (lf 16040730767) (lf 123157382692916) (lf 16040730767) (lf 16040730767)) (node (lf 202317522370640) (lf 114358336749576) (lf 202317522370640) (lf 202317522370640)))) (node (node (node (lf 1089541) (lf 2105596) (lf 135249863294996) (lf 1089541)) (node (lf 221203) (lf 1134996726899245086) (lf 221203) (lf 221203)) (node (lf 31339638497305) (lf 6715398554930970476572) (lf 31339638497305) (lf 31339638497305)) (node (lf 12765570287955020955674) (lf 738675560569667598) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 10268844169) (lf 3326245) (lf 130854232637496) (lf 10268844169)) (node (lf 100616656707719) (lf 123158389325888) (lf 100616656707719) (lf 100616656707719)) (node (lf 516151) (lf 1008893184392560670) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 16846340214) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87420906365063) (lf 3490135) (lf 8707755005684329529380) (lf 87420906365063)) (node (lf 11611234445) (lf 6715398548333900709904) (lf 11611234445) (lf 11611234445)) (node (lf 1044953874766020804) (lf 112161729380396) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836387863) (lf 734173610880778264) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 9297933715856727310360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223377) (lf 8265105215404137693238) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576181) (lf 8560117987306438590472) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 127553416003606) (lf 10000375941)) (node (lf 34636696838159) (lf 810742501865848876) (lf 34636696838159) (lf 34636696838159)) (node (lf 101716906541208) (lf 7896026204447548293148) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810525) (lf 972862741596012564) (lf 1810525) (lf 1810525))) (node (node (lf 42332338626565) (lf 3457325) (lf 135253218738246) (lf 42332338626565)) (node (lf 31338833158153) (lf 14362632278) (lf 31338833158153) (lf 31338833158153)) (node (lf 614467) (lf 783718698434543656) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898505) (lf 3195235) (lf 1153051257985663012) (lf 44531361898505)) (node (lf 11142328850567594852390) (lf 112159850332176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 819750793988456494) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 1130537661385048152) (lf 8389501005) (lf 8389501005))) (node (node (lf 118208171548823) (lf 13087473688) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 819738699360550936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1089988771729391762) (lf 9298122895628379537484) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 118756651761676) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4764917767) (lf 3293455) (lf 1153022669743390742) (lf 4764917767)) (node (lf 1368227) (lf 11678277678) (lf 1368227) (lf 1368227)) (node (lf 1564843) (lf 9298122869240100470812) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 1130512368188047382) (lf 794719) (lf 794719))) (node (node (lf 112711552835723) (lf 3350935) (lf 17181769832) (lf 112711552835723)) (node (lf 12416524453) (lf 6420151563962208682000) (lf 12416524453) (lf 12416524453)) (node (lf 1468229559387742274) (lf 7896125290236420390952) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15906676933) (lf 972878684984377400) (lf 15906676933) (lf 15906676933))) (node (node (lf 3422740499) (lf 3449251) (lf 9076734934150581715000) (lf 3422740499)) (node (lf 8781505959233624260750) (lf 85772107743256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 8265105211006091182126) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 1130538762775740532) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1253401) (lf 89620667170844) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 123155503644696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 882790748243132424) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852597305) (lf 1153022669072302092) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1335429) (lf 139104664527037) (lf 7969732108252646506510) (lf 1335429)) (node (lf 101715094446217) (lf 86865915412510) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813353) (lf 8264898035527627112476) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272279) (lf 882790748511567884) (lf 15101272279) (lf 15101272279))) (node (node (lf 9740061028098951421956) (lf 3490077) (lf 127554489745446) (lf 9740061028098951421956)) (node (lf 8412490009117514285188) (lf 1008906378532118582) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058205) (lf 7527082316872943042590) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490641) (lf 16846094424) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 25839664226311) (lf 3244363) (lf 7231952429390097743908) (lf 25839664226311)) (node (lf 1417261) (lf 7526983229984559317008) (lf 1417261) (lf 1417261)) (node (lf 14564253833) (lf 9297969755648862617644) (lf 14564253833) (lf 14564253833)) (node (lf 16040911047) (lf 1130531062973005892) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190661) (lf 711647910458277904) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308920467) (lf 7527028270378879615000) (lf 16308920467) (lf 16308920467)) (node (lf 16040648847) (lf 918834384642506806) (lf 16040648847) (lf 16040648847)) (node (lf 7852679219) (lf 130851011411976) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630585349) (lf 17249042656) (lf 7969732111551181389844) (lf 4630585349)) (node (lf 1269899) (lf 783718697226534947) (lf 1269899) (lf 1269899)) (node (lf 4362543145) (lf 7895990175650529263644) (lf 4362543145) (lf 4362543145)) (node (lf 2056413) (lf 972862741193359374) (lf 2056413) (lf 2056413))) (node (node (lf 1138699) (lf 3260711) (lf 108864805060676) (lf 1138699)) (node (lf 6715398561535624495238) (lf 13690830915) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 8265060166213724373022) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 747687708499165220) (lf 1876163) (lf 1876163))) (node (node (lf 11745239183) (lf 3440987) (lf 1153030367264423972) (lf 11745239183)) (node (lf 15906218149) (lf 9297942718657935556624) (lf 15906218149) (lf 15906218149)) (node (lf 1044953874766020744) (lf 117659287601196) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15906726059) (lf 140754334302278) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836371463) (lf 783709901133471768) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702591025331) (lf 7527055291976643887128) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432081) (lf 963882476215304256) (lf 14027432081) (lf 14027432081)) (node (lf 138554908754100) (lf 1153051256106614792) (lf 138554908754100) (lf 138554908754100)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 6125057705276382412822) (lf 13221666949)) (node (lf 10551960982613777399822) (lf 11544059948) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499739) (lf 10469507100) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 1130533258775068692) (lf 8389369933) (lf 8389369933))) (node (node (lf 24740957888517) (lf 3457327) (lf 129756331606096) (lf 24740957888517)) (node (lf 10920724715757726105608) (lf 15033172035) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1663171) (lf 810740296198815784) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1130522264866586662) (lf 7047258149) (lf 7047258149))) (node (node (lf 1225023080250834952) (lf 3424615) (lf 8560118003799113007142) (lf 1225023080250834952)) (node (lf 11745452199) (lf 123154966773776) (lf 11745452199) (lf 11745452199)) (node (lf 100344237589254090412032012) (lf 918829986595995694) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824868412175078228012) (lf 1130537662458789992) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 100615985488019) (lf 1008889885857439768) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772796951) (lf 8264961083723387158552) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232775721031) (lf 138553498501216) (lf 52232775721031) (lf 52232775721031)) (node (lf 135805928259766) (lf 134149814779916) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 11208302727) (lf 3490065) (lf 91270471270436) (lf 11208302727)) (node (lf 29140078370853) (lf 819754099167117364) (lf 29140078370853) (lf 29140078370853)) (node (lf 1466523) (lf 92369580261406) (lf 1466523) (lf 1466523)) (node (lf 778271) (lf 1130537656955863062) (lf 778271) (lf 778271))) (node (node (lf 95118293082253) (lf 3473729) (lf 17181802604) (lf 95118293082253)) (node (lf 128105521160357) (lf 7526956208386795044880) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736550504384708614) (lf 8265105207707556298792) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 1130533261190987832) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161191059) (lf 3391869) (lf 1153049060304551992) (lf 14161191059)) (node (lf 11611218065) (lf 6198817661073102192664) (lf 11611218065) (lf 11611218065)) (node (lf 8707854109071898132676) (lf 7527091336166825705524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909415) (lf 78074452492296) (lf 909415) (lf 909415))) (node (node (lf 31337759301641) (lf 10469531676) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091751) (lf 9298167903037351002136) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 1044920334828765192) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862825528) (lf 90169483231246) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1335431) (lf 9335178535360133824700) (lf 90169885884436) (lf 1335431)) (node (lf 972861642219094152) (lf 918841536971112478) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558553) (lf 6715389547731715719196) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159866687640) (lf 1044920335097200652) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 10268778631) (lf 3473695) (lf 135251071254566) (lf 10268778631)) (node (lf 30239724216359) (lf 112161125400640) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091037) (lf 819741997895434270) (lf 16980091037) (lf 16980091037)) (node (lf 141302345441489) (lf 16846258284) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9961376916589078724614) (lf 3490125) (lf 8707691955289546227748) (lf 9961376916589078724614)) (node (lf 59927477723173) (lf 6715371526736136437776) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027366537) (lf 7896026213243641315372) (lf 14027366537) (lf 14027366537)) (node (lf 15503777959) (lf 1130537660042870852) (lf 15503777959) (lf 15503777959))) (node (node (lf 810733705035423890) (lf 10939924496) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 29140480991253) (lf 6420241640352802766872) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071971074081079438) (lf 1135007169977516086) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443662515) (lf 6125057697579801018376) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 1153030366190682132) (lf 2483200005)) (node (lf 10478164998020038606860) (lf 918826693899681832) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717107974297) (lf 7527082315773431414812) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 10403086356) (lf 2056415) (lf 2056415))) (node (node (lf 13624254603) (lf 3424553) (lf 130855037943876) (lf 13624254603)) (node (lf 8486322024707295297670) (lf 963882483530252364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702584) (lf 138549069316126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 1130512369127571492) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911367) (lf 3375457) (lf 9002983975657512042532) (lf 96217938911367)) (node (lf 130303739076749) (lf 9297969740255699828752) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 9298122878036193493036) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1130533262801600592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517546408279848181778) (lf 819744752580083736) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 101716973625493) (lf 9297942723055982067736) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 15033172032) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 8560027923010472411158) (lf 1006706695)) (node (lf 999903581552459926) (lf 1008900880973791267) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 417835) (lf 112160655638556) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 1130538756333289492) (lf 16980386013) (lf 16980386013))) (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 17181573200) (lf 81000834017446539126980612)) (node (lf 11342766245) (lf 16913031292) (lf 11342766245) (lf 11342766245)) (node (lf 1459208065340948484) (lf 7527091329569755938856) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7852564549) (lf 1071947981182058534) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956873) (lf 3408241) (lf 1153056755678101542) (lf 9731956873)) (node (lf 11745419407) (lf 5829873772398985314328) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114897932) (lf 1135002771931004974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 1130534364192292972) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782210711) (lf 1135014318682636312) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508503) (lf 963853888912883736) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 698139315229851656) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 6789140486433576091660) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355835527) (lf 3195157) (lf 114360215797796) (lf 13355835527)) (node (lf 55528894341157) (lf 12080144436) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548349) (lf 774706001621647390) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 16845668388) (lf 1827031) (lf 1827031))) (node (node (lf 112710479093893) (lf 3178821) (lf 135256305746036) (lf 112710479093893)) (node (lf 15637749897) (lf 9297843639466133225488) (lf 15637749897) (lf 15637749897)) (node (lf 15503909063) (lf 6715398563727063498796) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 1130538758749208632) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944596496403) (lf 3506557) (lf 1153056756886061112) (lf 15944596496403)) (node (lf 11678351504) (lf 6715326495137909162008) (lf 11678351504) (lf 11678351504)) (node (lf 8707854107422429315212) (lf 963869282075672628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 6124994647185017716744) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945329673) (lf 1008895937198424092) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669479) (lf 6715326497336932417564) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1130537656016338952) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 108861181181966) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 90119) (lf 1711436585663037500) (lf 130851414065166) (lf 90119)) (node (lf 10330573028832560971784) (lf 774708756708950046) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925158) (lf 8264852999531353325596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1130484879725854732) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1122313) (lf 3293463) (lf 134151425392676) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 100060054945846) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074925) (lf 783713200876404766) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 13154607172) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046280383705464964) (lf 3342661) (lf 7305658340891777351716) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 702640711002193936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564253893) (lf 9297942734051098345516) (lf 14564253893) (lf 14564253893)) (node (lf 6912794663) (lf 936856480001851419) (lf 6912794663) (lf 6912794663))) (node (node (lf 10182728842672787832836) (lf 3441023) (lf 1153055660864077932) (lf 10182728842672787832836)) (node (lf 3557187603) (lf 8264852997332330070040) (lf 3557187603) (lf 3557187603)) (node (lf 14027382927) (lf 8265060178308352278580) (lf 14027382927) (lf 14027382927)) (node (lf 7449944145) (lf 101164197019656) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 1335443) (lf 210014103650366) (lf 129752305074196) (lf 1335443)) (node (lf 1269787) (lf 963859941058854942) (lf 1269787) (lf 1269787)) (node (lf 35737953542185) (lf 8264916049926136627228) (lf 35737953542185) (lf 35737953542185)) (node (lf 778323) (lf 1130538755796418572) (lf 778323) (lf 778323))) (node (node (lf 10268778629) (lf 3227941) (lf 118759604551736) (lf 10268778629)) (node (lf 88859811120682653817520134) (lf 123151745286179) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 532543) (lf 918821190502973470) (lf 532543) (lf 532543)) (node (lf 1153045214564909264) (lf 16846323828) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 87420906365067) (lf 3359063) (lf 7969876235535350530084) (lf 87420906365067)) (node (lf 11068532865973856059404) (lf 774698305040252944) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14564335753) (lf 963864884029161516) (lf 14564335753) (lf 14564335753)) (node (lf 860201) (lf 1130522267014070342) (lf 860201) (lf 860201))) (node (node (lf 17044108140563) (lf 1135014318145765392) (lf 17044108140563) (lf 17044108140563)) (node (lf 64325255864341) (lf 94568200896536) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 117659958689846) (lf 6510223437) (lf 6510223437)) (node (lf 8389566565) (lf 7305658325498614562824) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 107762206408726) (lf 10000343173)) (node (lf 990895282651873420) (lf 1134999476013858856) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 101717040857240) (lf 819740898383806492) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056395) (lf 1130504671472320532) (lf 2056395) (lf 2056395))) (node (node (lf 24740957888523) (lf 3375405) (lf 127556637229126) (lf 24740957888523)) (node (lf 31338833174537) (lf 1135019264605519939) (lf 31338833174537) (lf 31338833174537)) (node (lf 175926223011896) (lf 6641602578033813061672) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990851) (lf 140748495478820) (lf 1990851) (lf 1990851))) (node (node (lf 1187857) (lf 3514795) (lf 9076843009546522525732) (lf 1187857)) (node (lf 61027123585063) (lf 9664200720) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928820162635) (lf 7896017207143898185774) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389501029) (lf 1071975468972752984) (lf 8389501029) (lf 8389501029))) (node (node (lf 118207768879251) (lf 10200834072) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 7896017195049270280216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 123158993305676) (lf 16309215443) (lf 16309215443)) (node (lf 7986798679) (lf 107761535320076) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2617368583) (lf 3162383) (lf 7305739397988488773654) (lf 2617368583)) (node (lf 352291) (lf 819750800632234030) (lf 352291) (lf 352291)) (node (lf 1548443) (lf 123155772080156) (lf 1548443) (lf 1548443)) (node (lf 1135030266232406172) (lf 1130494776001740822) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 112709673787531) (lf 3473723) (lf 130857453863016) (lf 112709673787531)) (node (lf 15637749927) (lf 5829855753602429288464) (lf 15637749927) (lf 15637749927)) (node (lf 15369543813) (lf 963862685005905960) (lf 15369543813) (lf 15369543813)) (node (lf 15638241477) (lf 882806692436803640) (lf 15638241477) (lf 15638241477))) (node (node (lf 936828446616682632) (lf 3277173) (lf 9076689898154307928120) (lf 936828446616682632)) (node (lf 131403384971431) (lf 6715317487938654404632) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301381) (lf 117659421818926) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 1130537662861443182) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7896026202252887867526) (lf 783715955829489692) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 8265060162915189489688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 1130494775062216712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986815033) (lf 8781388846397831544844) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1106053) (lf 141304224719037) (lf 6125057700878335901710) (lf 1106053)) (node (lf 101715094462601) (lf 810737553727979550) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 756690503600504860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 1130494775330652172) (lf 5973401625) (lf 5973401625))) (node (node (lf 9740061023700435124228) (lf 3391773) (lf 107763280150566) (lf 9740061023700435124228)) (node (lf 125906229502117) (lf 963877534855512118) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107757) (lf 8264925058224903012382) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323098192) (lf 13959913552) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1171471) (lf 3260743) (lf 9002758795676143108132) (lf 1171471)) (node (lf 11745452171) (lf 6641539514444890226704) (lf 11745452171) (lf 11745452171)) (node (lf 15638077639) (lf 98967589650476) (lf 15638077639) (lf 15638077639)) (node (lf 15638257863) (lf 972885282054144068) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626131) (lf 684626312694005776) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308936883) (lf 6641584554839210524696) (lf 16308936883) (lf 16308936883)) (node (lf 13624729743) (lf 138550545711156) (lf 13624729743) (lf 13624729743)) (node (lf 202317522337872) (lf 118756383326216) (lf 202317522337872) (lf 202317522337872)))) (node (node (node (lf 872488965) (lf 17249042656) (lf 17181081620) (lf 872488965)) (node (lf 1286299) (lf 1134993975838007326) (lf 1286299) (lf 1286299)) (node (lf 3825639465) (lf 783712101364776988) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 828747553117241358) (lf 1827037) (lf 1827037))) (node (node (lf 11342585993) (lf 3162407) (lf 134152767569976) (lf 11342585993)) (node (lf 127005875314855) (lf 138549404860480) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228243487) (lf 1134993975837982750) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 2097179) (lf 1892581) (lf 1892581))) (node (node (lf 9731956871) (lf 3277145) (lf 8781541981979301953572) (lf 9731956871)) (node (lf 15906218155) (lf 783705504295010320) (lf 15906218155) (lf 15906218155)) (node (lf 972891882010476680) (lf 7896125292435443646508) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7315742763) (lf 1130534361642156102) (lf 7315742763) (lf 7315742763))) (node (node (lf 47832447000599) (lf 711652308504789016) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 6641611576436974796824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513262256791060496) (lf 9298122883533751631926) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 139104664461493) (lf 1153022668803866632) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 129752439291926) (lf 11074117765)) (node (lf 10551816850382935736334) (lf 819749693805658147) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516157) (lf 8264961085922410414108) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 1130522263658627092) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957921293) (lf 3522861) (lf 17181491270) (lf 24740957921293)) (node (lf 57728185999397) (lf 14362001475) (lf 57728185999397) (lf 57728185999397)) (node (lf 680003) (lf 95668786282536) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 891803996086911014) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361882121) (lf 3228003) (lf 9076897052742051069988) (lf 44531361882121)) (node (lf 11142328842320922066958) (lf 8265060158517142978576) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 100067235512366) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389500973) (lf 1130538760896692312) (lf 8389500973) (lf 8389500973))) (node (node (lf 100615582834823) (lf 963853888912646168) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424645268) (lf 7527091320773662916632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 9298167931624653324364) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 127552744914956) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4765048839) (lf 3375377) (lf 1153030366324899862) (lf 4765048839)) (node (lf 1400995) (lf 11677491246) (lf 1400995) (lf 1400995)) (node (lf 1564827) (lf 9298167905236374257692) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 972862741730230294) (lf 6510338079) (lf 6510338079))) (node (node (lf 86321394720901) (lf 3375425) (lf 130857722298476) (lf 86321394720901)) (node (lf 11342749833) (lf 6641512492847125954576) (lf 11342749833) (lf 11342749833)) (node (lf 1468220762288046086) (lf 8265060171711282511912) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 15906676901) (lf 1130522266074546232) (lf 15906676901) (lf 15906676901))) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 1153035866164822072) (lf 82814444134824463330082835)) (node (lf 11745468585) (lf 7895909108658213191704) (lf 11745468585) (lf 11745468585)) (node (lf 130306960629957) (lf 9298122879135705120814) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 140754334679156) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 918823944650850332) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 138548666662936) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 1130512367248523272) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852466233) (lf 1153040261258608652) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1597573) (lf 9445872513900345131196) (lf 8560027918612425900046) (lf 1597573)) (node (lf 119309428007061) (lf 107212987432990) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813337) (lf 9297915703657241051164) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 1130512367516958732) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 84122371432583) (lf 3522845) (lf 129753513033766) (lf 84122371432583)) (node (lf 8412526037914533249156) (lf 1008913531129298998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091061) (lf 98966650126366) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 15570526312) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 25840603766799) (lf 3342667) (lf 7305739405685070168100) (lf 25840603766799)) (node (lf 24741897609229) (lf 86871082516496) (lf 24741897609229) (lf 24741897609229)) (node (lf 15637995657) (lf 819749694476828716) (lf 15637995657) (lf 15637995657)) (node (lf 16040911015) (lf 1130533261996294212) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 878288798419763216) (lf 99516339626117) (lf 99516339626117)) (node (lf 8929043885775664726162) (lf 7895963151853741735960) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040845455) (lf 12214337590) (lf 16040845455) (lf 16040845455)) (node (lf 7986896947) (lf 134149546344456) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 8560027921910960783380) (lf 1409392645)) (node (lf 1286173) (lf 783718705078321192) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 8264925057125391384604) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 1044920335231418382) (lf 1810587) (lf 1810587))) (node (node (lf 1006739467) (lf 3309863) (lf 114362363281476) (lf 1006739467)) (node (lf 8486322024707362447522) (lf 13691805772) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292319) (lf 9298077834343338311710) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 828752501791981604) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911371) (lf 3490139) (lf 8560262117887677497380) (lf 96217938911371)) (node (lf 12684992653) (lf 6715425569931664982032) (lf 12684992653) (lf 12684992653)) (node (lf 1044953874766004360) (lf 123156845821996) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16040943819) (lf 1130522267685158992) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447049751) (lf 783715955561054232) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 95667712540696) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843409) (lf 1008918473160097856) (lf 1843409) (lf 1843409)) (node (lf 134706416615604) (lf 1153056753664835592) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 6789140491931134230550) (lf 13221798021)) (node (lf 105014031999119) (lf 11543273516) (lf 105014031999119) (lf 105014031999119)) (node (lf 516147) (lf 963856087936139292) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 1130534358286712852) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143932933) (lf 3195187) (lf 130855843250256) (lf 42333143932933)) (node (lf 10920940896786378440740) (lf 15033983072) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1728707) (lf 98967321215016) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1044926383417786406) (lf 7852630117) (lf 7852630117))) (node (node (lf 79724190736521) (lf 3244397) (lf 1153022670817132582) (lf 79724190736521)) (node (lf 11745452175) (lf 138548129792016) (lf 11745452175) (lf 11745452175)) (node (lf 100344827885064449117683724) (lf 11677466670) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 1108013062084804712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532435) (lf 1008913529116033048) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930791) (lf 9297978751853001097240) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426915254343) (lf 9298167937122211463254) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928128694) (lf 135249326424076) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 13355786375) (lf 3522833) (lf 101166076067876) (lf 13355786375)) (node (lf 55528357437477) (lf 98966985769012) (lf 55528357437477) (lf 55528357437477)) (node (lf 2056371) (lf 8264898036627138740254) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 1107970730551590934) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479126669) (lf 3506497) (lf 134156391448686) (lf 112710479126669)) (node (lf 128104447385737) (lf 83572547584016) (lf 128104447385737) (lf 128104447385737)) (node (lf 1761479) (lf 9298122875837170237480) (lf 1761479) (lf 1761479)) (node (lf 1892455) (lf 1071957876786708536) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3416479) (lf 1153051259327840312) (lf 14161207443)) (node (lf 95669055717520) (lf 6346391613663047041048) (lf 95669055717520) (lf 95669055717520)) (node (lf 8117504253868195217548) (lf 7896026217641687826484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 81372987424776) (lf 7449927727) (lf 7449927727))) (node (node (lf 48929945346057) (lf 13087506460) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 6198817663272125448220) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 1130531058946473992) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 91268994875406) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1597575) (lf 7986864223) (lf 101165002326036) (lf 1597575)) (node (lf 972878684850667668) (lf 10940039198) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543159) (lf 774704902110019612) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 1130531059214909452) (lf 778333) (lf 778333))) (node (node (lf 11342520455) (lf 3490079) (lf 17181229094) (lf 11342520455)) (node (lf 56628003282983) (lf 524323) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564735) (lf 7527091324072197799966) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191888) (lf 15972810779) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9961448974183116652550) (lf 3539277) (lf 9002839860469435924516) (lf 9961448974183116652550)) (node (lf 59926403915789) (lf 756683906530738192) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638143173) (lf 8264961094718503436332) (lf 15638143173) (lf 15638143173)) (node (lf 9076870068535266164902) (lf 1107993270875504708) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 810731505810817156) (lf 9664225296) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412517) (lf 6641602569237720039448) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065159822) (lf 112162400469046) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880275) (lf 6789140484234552836104) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 1153051256911921172) (lf 4630683653)) (node (lf 103914386137229) (lf 918841537642201128) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107875993) (lf 98966515908636) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826971) (lf 738675560972320788) (lf 1826971) (lf 1826971))) (node (node (lf 11476787339) (lf 3457321) (lf 134153572876356) (lf 11476787339)) (node (lf 1384489) (lf 1008918477656555596) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 8265105202209998159902) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 972867689868099620) (lf 1892515) (lf 1892515))) (node (node (lf 10671480967) (lf 3408225) (lf 9076770951952484466724) (lf 10671480967)) (node (lf 8707709974640019669132) (lf 819734301314039824) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 9298167914032467279916) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 1130537660848177232) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 83567178965016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 6715425574329711493144) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432081) (lf 16912449600) (lf 14027432081) (lf 14027432081)) (node (lf 974963) (lf 82472767504396) (lf 974963) (lf 974963)))) (node (node (node (lf 1543577607) (lf 3178765) (lf 8781388851895389683734) (lf 1543577607)) (node (lf 999903581552459918) (lf 1008900885470511148) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11584834534455200006170) (lf 7896125283639350624284) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101304989) (lf 140754333892628) (lf 15101304989) (lf 15101304989))) (node (node (lf 81000834017453136398098442) (lf 3408183) (lf 129756868477016) (lf 81000834017453136398098442)) (node (lf 101716168335525) (lf 1135024764781297750) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940561512599404548) (lf 7896026211044618059816) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 1130537658029604902) (lf 7852564517) (lf 7852564517))) (node (node (lf 14026940559) (lf 3457393) (lf 9076680890955053170744) (lf 14026940559)) (node (lf 16040452263) (lf 6198808653873847435288) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 112161863598126) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 1130537662727225452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782145159) (lf 734173611149213724) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424633258023) (lf 1008889885857677336) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 698140414741495816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913385) (lf 7231862344203410636812) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 118758262374436) (lf 11208417415)) (node (lf 88253503491431971867082756) (lf 13087703092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575925) (lf 7527046288075924013086) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 11141341222) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835717) (lf 3195205) (lf 17181868148) (lf 112711552835717)) (node (lf 8560118005452542083208) (lf 5829873768000938803216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430036103) (lf 783720897457799212) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 140749836845083) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004465171) (lf 3539325) (lf 1153056758496673872) (lf 29139004465171)) (node (lf 11678318736) (lf 711652308303462424) (lf 11678318736) (lf 11678318736)) (node (lf 8707854109071898083468) (lf 1008905279020466228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 7305586267904576503816) (lf 16040911023) (lf 16040911023))) (node (node (lf 48932092846101) (lf 1008913529384468508) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669463) (lf 711654507326717980) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 1107970729612066824) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 114358739402766) (lf 2056435) (lf 2056435)))))))
set_option maxRecDepth 524288 in
private def p39445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b5a96fd2df25c2420416690a8a5c30b441699076a5bf3e447c382cf1f054b7687f908b075240ba96dc4a50cde493a96cc42d082a109c5e652d7887210d45e047bb8a76166a3dac7bb0d661ed23b6c02101d646fa3b4c76d0d621da296ac6a30a4e1a92969c65501a649243a9832725a325ec466c96111994b3e3d48dbe919f23ec46752cd86060d42965c7310f014b2605d8102a58f1e643d9425f88ce118433d825ea58b04e401552c387f20fcc23d42bd896e12e415e52c1896a101295fc6c900554af60b881e2a5771abc95cc6b10f014ade31e859aa35746ac1a8428384c600e418f8282a56b05c40cf52b381760512958c0bb020d1f6e3fe882e8faf1f5c35d87daa3b308c48ec864aa55f18bc31985988d53134432d84e884bb1a0412e46a78d5218bc35348eb931a117c47d88eaa55b0fa44c388e192da2382955c4d10de213a290cc4b924314aa63ea87d3080617fa953c3ff0bfd091e1178246a54b19ec35052a3846a08bc0824965921625c44b252a184de0c2c015529f9bf61f846f8527b80c649ea94ec3db054d242642a883990722424278529b803a1b2a94cc70709e3132c278529786c61e0294ac21508994a4e265806f09e54a4633c883292cf25644b3528f871611ea946c3cd08994a2e13687170d954a261539287915e2152942c1770bda1732941c2e90e2e01d415c528196721ea45ab527f811e2296452927d92e2215a490d269124149ee26584f124f3023c93bc90912de215293ac6cb0ffe1e7c3255273901a20b2938c70b0e5549be3ce87b0a4db128c25f4979890613024b5c9790fee212e425896aa4d7121440348058ca2201226fc4c909bd13b626584eca4d325bc48452678c6e19242bb526584c60a0a931c48b100d4986041859aa4a71ffc929525f9d563a4c3f28e96a4bb132436984de90c7218c453525b8a7615da92cc80d0dd61ec292bc32f08f5495633c86a0a4a71e6c325525182e2066a086c1cd0cfe0982084c109002204328dcc4b72371493e9228688a49b08ac25581ab04a548ee251923aa4971f0c4105249891e1d4c40552478d1649162618623928a251c47b455d846209722abc5570c4615728d1c6550e9a468a40dc6611035068e3fe881910361e6437586ca833b067400981a285e709ac02486f3077e0bcc14b483d90ae20ee006883d1075157e05e855f020d490e3459237904e40068cc893c911725b44454ffd84da0fec17582ba9fe7017c030806300ba016c7f98ffd209242441ae826d2482431c800871b219a1f9c85182e307f60ad2800d241218e09b492182bd2146100c3f390cc9ff31b541414ff3829e017c02e8ff92096161c7f94ff9829e018402e805b1ff23ffc849835d0e3a490490b924321a6100c85287e721b53fe6030805d00b648dc38e850d248640042c392411ff2400a800c71d248614341ae92451ff340043f88ff8a48709b4921524586ba143c801524385c60fec15d524184da1c4417382b8a47f0e4c23d523d8716101a91dc485098548e602a819ea43f08bc90f52378b0e3fda919c4d1246548d6268826b00ae00aa919c5b109d121f64b8887c8b0716042c185f90c95241649d8904a46325c4452522f88262e3a916c17308f522b62f987d8908f211c456522b8056030611a80c0a4530d6c1aa847a925f2564497521f8c9611a412452138cb614ec909485191421a2c42889489133487c44c52278e360aea912c26d0579488e0b881e0a44316f435051918cbe464290fc983127948762c685952189486e901868aa4331a04118814304bd485e136871d0579485632d92138b7a15da431c96910c5484636986d90f21483e481887f92b221fa4abc96912ad483632d8576a4171ff440d520992e223fa903c71d05754816447893e919325dc464520392ea24fa493c927130625ca496c94712594806425892aa3fb08bc8fe51ff920a24ec45551938cc6464a8fec665093a091a8fdc7a9091620228fcc7310ec947de4af878ca3eb1abc3ea51f390e225f24c0c7130fa9257e4c0898312b52136426895ea3ab12348ea51f1a33225ca8f7c97523c712248f151ed881e47ae239836ca3d303f412351e784de09c423d51e58ffa126c3b0881ca3c719643d48808a3c321344398152a3bf23c4447c977111d47768e484be90eb23dc0a9884f909e21d28edc13d04bd47660bb825c91b325dc46c51d789aa135c32551d58cb21d3c40551d387164746184849308f5473e1148659047547360bd8204a39710ac3d484bf100e47264ba88f0a38f12548e2c1930489214e42989270bc5470e249833f23830a241bf51bf848e090c24a819ea37b11741f451bb8cb220228dcc231039609728dbc2fb06fd46d645188af92de22ba8d9d195098946c647784bea35f26348d6c4bf11f3214447c494b9072252c35651ab904e262446ac96111a923464c188d0a35305c401551a78462097a8d2c28b05fd468e3c6880b12ba25d64bb8974a34308ac25284c304aa467e477919d930622628cdc98b113f251c44f5199930626028cbc4c3232b26044c188eea32708bc08091918932091a8c7c4a3112b120c11484c3019e23dc11e8871909e2252263c229019e08f40a9888f12ee21c2122c22f04891316263844f098946361148653090608ea8c5c22b0cde1294129468f81620892346c68f0c3e1a328c4c53f0b31) (ReplayFast.packedGroup 6 0x8e226dc4c909b5137626484dc84a708ac129425184560942154c26505510a8613282a0854b099415242a384ca0a8a47dc4b923b513d626584f4914323ec450489791f6225a43bc8fb10ed235e4a388d682df251c0b7491b928e2512476c947123921064768840908b23b4422486591da219242ec8ed10b9210e49d8842922324ec48848879276221a436c93b10d924664b0891a917f258445f487392c221ca384c96d0e11236e4b688da917b25b445e48c592ee231243cc97710f1245e4bb891891cb260c47248dd93062372461c969118521264b48848922b25a4492438992e20e22430c97110c120de4b788368e13255438446ad92a61ab2474c9510d59239e4a786ac8c5b24e431648e5926218b246bc9370c592316499862c8a73245c29c48c3922a14e222fc8e908bd2306473845e90f3239422f438991ae0e22183c8c3060d2126460830690832314183416f90f205ba021c84900850036420800c907f20fc0064837906e0032421c84300192116422800ca60b20343759304a68701a49a15313842e4c4a9dcc65f25494c8e0379322857b09b415e42838db60a0a942c4d725094a660379298821b08c4086481b8ffa206a8c8c22f232105e611981788f431ffc3d0431384de0c4a15cc26d05710ade13682b6848308bc1204243845e090a124c22f04910a661358298852f09ac14b429384d60a4a14ac26b05290ad613682b489d31344274473d90021cf240cc7fd1031205e3fe8816872f09c41cb45cd89ae1732148c26b0521096e118825a84c308c413042598462096240ec7fd103946ee24891ba880701fc2014ffd80fe3ff205fc26f017d4d1e03d9346a42f020c90b51e58cc247929dbc02b0d7a0ae29dac1c300554ece17c93b182c202ca9d7c12700554eb64088830a75718cc2cf53a982f6087a9d3c2f902ba02ca9d2c03f09c14a0e0cc80210205474e31783698c66166a1b3c4b523a50aee174807504da4a0c38b836706d20aea9d1c399033d4e8603a82e9266d22e647688b8a6ab0b249aa53618c624d829cfc0b702390aee15d939d87de11ea9cdc53b0af5490e38987d2a44f19b4921440384da100c91353999076242a9cbc6410c0d4e561a0811ea72714ec2cc539184da0aec15c83ef24511db6331876ca66f09b499b44e189921b4c270538f85c64dfa9c6d1df097913ce26584f2a40f494c32581770b99203e13680830e3a0b8c90382b907de48a41dd880f0f694e2e26484e0854f0994153535584ca1bf49aa40bf8e6a02fa9c4c49708f54e1e17183fb08954c7e132934306924c7a484c6fb12114e160a4808ea65f1bac99753838df613c29bfc26d26fd4e0601881fd012124d609d802a89e71764279492b8bbe18b4495896d12694dfe1fd9206a66f1c6c99b537da4fa02429bdc16b03e606fa2c9c5930c951686005811e8b3b167431d85a0a6a3092c0f1486792de219a4acc21326a1238e05a811e910b260c471845e90b322144ac8858a6f305ac0f9803f03114dde35c872aa6eb0cdc0b3537389260f329a6c26507a24d34154834106ed4dc63cc87d2a6df4d649a1536da6d202329aec5d926b94dae3718092a6d32174476891309df132c277535d89964d729b3c49707894d76163870726ba4d961ec9322a63701bc98d9322a6c709b4903531980de4c629b0c62f0bf94c6e98d88b8a6bf1b94938535d8ae213ca9adc4f126b3047c435890ca6af1c34395531d8c8218ec2fe48ff91fe25c4037931c910325bc440535587b20a9a9a9c6410bf94d462fb83ff03c94c6698c857101294d3e29d859e812b099404a534d87e60fe419b534b8b9e1f5a12ec25d25654d260b581bea68f0d7492053458d7a1afc015530f89960f8c97c93230ae34c3c48845638ae2158c3254605910a256430253438dfe13c205fc357065e02fc189534180c64c6299fc79d08f525364b8894d0d59495e3b18767102a495a99ec26d05754cee93e808ca6730f043db531d92164a6294ed31d01190256382929c81271cc43b340018126000404a533787fa0aea99ac4c9006a1382999c70724f54cc69818762a65f1e6440687b0a65b0c4423d527da4fa23fa995c03526014ca6132870507c60a9a993c711264b0b9c395532384ca1c1c1534ffd8e223ff2944c26503ea0f649448092a6431c1c13284cb13021f5c36085cf0f0213cc1a0931f92224c3c152531d90ba4c6e476891325314c6626587030bae13ca98bc35f24810cde19b832d08f54c56904890aa627003c00d93118782067a987c93b116d20e641c88fca61b1c4c4c0930b8d821e02984c33b0ae6041a2f8c5f10bdb17b43255307866e08fc96453058eca4c0e36087b0a603132436e84e08c0b132c48784ee8c07180c31c8604a5ff1e6437886caa5fb13dc30e400580be06fc0028090a5e30f8c97852fb899613cc0dd92ed121d4be638185dd09e5216e048840d9276216a205c40b08d61032978c26525e14bde459886b92d221aa97ac00f03c54bce13282c7054a4a1c04852f18dfa01ac15352ef916a4bb64ac8884879f16ec92a43cb879e118c1e552eb845619b425988252336094a974c67d09ee17f2973c6770d41481e0419206a5cb19e435252e3a14e36042478d0aa14f121423f84811a29408e02280b30032041a0f4c1e9203e07f485341e983f6080481141e583d2006c0f252e1884e)) (q (ReplayFast.packedGroup 6 0x3ef6164931b084a2ba25a4d07500d24a6448988b920fe0864808908096472c8c28a907a964725a483f483992d2025483e80731fba40549d98b4900d22c8c7de910b10723f6a7dec4d900d241f42658073202a4ecc13287072532242c4868913241221ac45c8fe51f7a1b4c08e800327152c8e59191090a424412591c06909d6132c039901504ca1c1c94c890b121a244c43588b91fca2c8c2908fdf1f7a4e7a591d3f316464d725a4cb49220e14548844b499fce3f74039826500ce3f8c28a8b4922553f8e0338265226e404c7f14fe79fce14547f44fe7a252142c8934fdd8422083c89b8fe7223125a681b8fdd0c12136429690810fd61f948448969210d40de27590810fca1fac81ad0550b393f7683c850b22561f943f58fdd2265248694c89210b5d408e841833b204540ce371872aa02f01cc80b4fe1a69a112a7ded20900ce099412581e303ca4af40b483d10552046441d8fe11fbe00fc7de4fe1a64a00dc8194b49a0263f82591c073041e254c7f180b7023a092c0f192bd02d2416c81a48bd96462d2416d88bd11e613127f2c073202a3f9405b811d0496078c95e8169206e416e01b8844a0b3223c8c6505788ca091a82ad08927ce421a818c06b26a9404e26480b7264a00ec80988fca02f4eec0595015808a4ec2809c867106e04740b49350a02341dc9aa9040812b0bf404a500f8f3e490a7f4c52122493f7689893e70b3925a638c9370812b0afc17c809512d2442c88d93dd2256145489b931f0fde1c649b8914492d3025417c82bf1fba403c80883d9263625a48094fdd812a41f47ee82f920613f7617c82bf1fba3fa488b8939263644841e887d69fd3145488c931f0fd61c649b8911e9fbb01949aa88b712224a643f88fe70a2a1f9c3c391330fda4fa4897409585f20afc04a900f202e40444b490130fce44fc98d4ec3a4d24a624b4c5152029025617c82bf20fa025482a905700ce25a482c931b20be0f448f4906092d3417417c90570a2a1fc482d409585f2027c05880af01520afc7ee91391fd202547618ec12256442c88d8069253225a49f0931b1226450c1e883db1172079c0f29147054a05dc389913a812b41f404a9031a2061e1c3f387ed221a44449f3910e812b0afc83e93e1012a445c88a92990da64c6c48583d12412079c01081710f1240c488e803f0676452a04ac067057e41f489682a7012a44fe1e8913ea297137c2a18106a27f1fb483e87890fae45448a59273229d44b645b891125321f9c3c491330fda44d4896932f22613fa689c8fdd05f2027c05882bf0a423fa47618ec12256442c88d913700d24c6494c896927c24c6c8a3891322860f4438988b903ce0794152817722770d048e986810c961cdc3c04fe985f2027c05880af01520afc83e8fe9222e440c98d83d103ce0084984878922393fa6290913b0a42027c05880af01520afc83e87f122524c6c1e881e700424c247f4513985f2027c05882bf0a2a142c89c910300ce4c3c88d86fd223244548189365274a1c6447e87eb115e447c153879907a21f6289cd07d2272420289ec65b0ae944ee3f89108a2731fc47f34fe98f1244e27f3c7e7227e1fb489e879924861e1c89d4fdd85f2027c05882bf20fa4fac9f88fdd27ea3f9c7f49107279e44127f4c26527de4fb426491249fcf3f847ed806912d24c6c7f387e707a247a47f453ed816e019c9f093ef224a00ec9f653f5857e02c49f885210fe24fca7eed11722064fbc7ee53f3a25244249f78fe2a7e344ac8858fe527df019c05b814b25324c6c48683d110d60794125811ca7d70be404f80b1015e41f428a93eaa7db4c9447e88af106e0a9c0b483d103cd4fae9f5930f203a41dc0ff907ea7d74ecc57b532580764c929f4d13127cf1e6492153e590d2047a82fd05d0f0e417a41fc83f023d4f8e31d86a4a7c31bf4383912aa02b1fc480a53df896e09629eec3d926354f6e1c68178a7b31c349b853d78cc6090a41fc86b107d4f5698a84f4a7a718ec350483980764c9437d8838a7a30b9403a92a8a79f1bec034803b10724c9248ac91512014f3633d825aa797019c132901d1f8241040b58037279302dc41d53c7a0f641fc2ec9040a78b1bb49cd53c3a1021fc483b535da23244dc1649108a63f4c7c9ae53c18a7a03028f6c4b523d94efe340825aa0c30f641ed9060a77b153426f53bb8026481a9d9cff502963f029d3d20927154e468ce8252a6cb44649aed1210fca446a2b8c57126454c962a6925ca643153426e52f3a5e64a6298fc7e90fe2451a988d07f0fe24202987c171240d4c1e31c86410b354bfe071802aa5f719ec8d352f98cbe125412352f7823e4bdc15252f3922622e415252d3a4aa19e49d552a986be4a2638b82b8a4af19e43dd524b90fe0032903c1e303ce12dc34091a686d3495433c8368a3d31c4c99051db8dd6495a8dfd1d7240d3fe638d92a893070b8c9c8497780da4bea4b8c06125e525be163928892db08bc8df44c7891a131a4b4c6ff263d2586037935c92ab123c9694953808a4eca4a8c071274d253e10b9310928f1b8c992494582b24c1a49dc4d125fd24e6037930e926f132c97c493380de4d92498c2631ff12496338924a847708a411d424f8456093a12ac22b04a9247633191e88503098c140428784c60a1a13fc26304fd0a161318284847b08a411e42398452) (q (ReplayFast.packedGroup 6 0x109c25f54498ef2209aa23c0e50055511609580c0a8870e2c1e45441a3e2201aa1fc82d0d4d50f68ee8808a8771ef40d2840aa8730ab420254378cea4f72a1ac4bf2867472440548ed91da154aa18c65f2322091402680e9285f062c015542d8e2e0adaa15c65f048950a64a6890aa84f1f1441293eb0fe9508e24c9422a84b1f0c41254238cbe4f1aa10c7270f21507e8fe86650676482aa0ec1930791506e14483c6a83321343c7541781ea47f2a0ac7a30791504e14e83e6a82316ec353540f8b764b929e9d3d30af550363e287270fe9502e3bc9402a813140c0e88602a34716ac8d1540792fa246c34354058f8a0fa2a01d1f7104d500633d91b8a7ff4b4419153cf89724f3a9fec60b0d194fee2598825233609529fcd2530f6d4fde8cc8824a7eb060411d53f3930a4fc64ba91faa7df47c440453ed8fee4fae4258986a7d31f3441253e1835e0fa29eec4ad0f8a20929e7c13125f524b6496898a91db23b44be53cb92f624642ac53c781ea091a9e1c6eb0f661b043b153bd80a60a429ddc1a527671ef420453b18dd20a4a831c65f048d3e9e439889c9eff12d49ce836c9efb418c7bf806f00da3df27bfd0631f4e01ac7bf506380be01840319062a75f0184383809124ee13d29d0c20925794e7e020913323fe4c028d4c07923514e6638382a4a7131edc3d8839787164e220b9c173072d0dae03d836aa6fb1b54019885710aa48c44578931050a2d24243830326f94e160488ff300014df637e806116920a9c1c284a911830d4446a88c0a6cb00d4100935da6fa4c029aac6e90e551386018938124fa13829a8c14724f522ee03d88baa69b1ba4938532f8d821eda990c03127154c7e0278294a277014c89d4b598dc22d6298cc00f052d1e763ce8396a0471bd402b9022a627014c37983c3052d24a649485dea5131bd402b84e8a50f23c42605273806a02428f4c6c10d621eda895c35d225546de017805d2709453e0b883bd033d452e17683bf052d16062c085ef8bde17ac3255147840200028a2c1ef0121450e17183808b17162c325513f80ae40d617090348b27163c2c9513b85ea1ba489cc3bd052d44ce1d29132a26f1b8426f511f8e0200bc0a4911ea2671b7c14251318dc24ef2897c6ff005e053c93d512d87161022895c15f06f544a60b8855ca24f1c0415251259d862152890c70100c2053488fc349011e447694382a4a233058c1c0511780fe40d288ad11113061abc14b829507660cac914847b07ea0ad2888c33107720a42887c71d05714436195847aa2130d848db510780ba4d0c93b808ca20b20dc42f80dca0ff00fc1d18284a0c30e2c25a8408a0bf03e42bc505d838e05e282dc2f7009201d481a50558dd20a52820cec3114540de370926523fe4e2a81ac7110dd2408e99e82b9052e0d9c14a501d8dea0a5a80bc6f50529404e9e8859ca0230ccc14a4fe980e6083c0594fe789964e642794fe580920a427f1c03f099205ac92593789fc319f49a74fdfa46210641424fdd8cfa17f27dec6810ab93af60c984951cc7198c1224b5980824e8c1424b498dfa0b2c1524b2390ae215491888af050a499415282a7090e0e7418184a910f2237c1f449778d0620ca2bfc06105964e022bcc5790c6615fa26ec03f09b925a6317859886d70dac38b9224917b05c49d792bc91770dac94444f380da13ca04ac0951fe9175634488c5127d0ba61c583c485771c6c15c412386221b2a090c6390c82167a003c123000e048204ac09520fa0aec45d93a121120ba4295907f0fc2421c372932685d301a49d090890e0613c4485920905d201d484085d520fe148410c9079264a40547e048bb857613ac04a9077117614ac83f87ef0fd240d245dd07721021f9c3f690891176421a41cc63f0c92166a2a4d31526850eee35c87628577025441c8fe7117a136439085491d763af4296896904320ba49d091330fbe44c42ce82bb077611324b4d1170fce1fb4899913111771c6c9b84839907222ec83d48bd917a44ac2959128917b145428b91368bab175484048bb8a2e420241cc0950e4217569e187e5274242222a4c51520fd15163859032812b3fd483a88390a5641fc83e89692532242c90488390a4602540b090791f8200ec99040958baa25a494c890b241220e429185170a56025480b8b230a8a41e482093c70a92407445d90890e1a41f439586cd0dc6136c2a5908291771f8484383c10899152638384cb00ce09940b581f30a91151680b85230a2e14ac39080870a8a41e22eac8390a5641fc05681ed12d24a6448587070996019c13288390a46145c2958721012a021c5a4820f042a41e42a2901d20824f1c0b58549807e20ec08889768a8b10442a2860b1179151683e8921164215242a282db11762d642ec85d50ba2398c4724b5986d22d625a4c8390a2e0254591cb2320ee1fbc81a4b238fd21f8488f935f0b3925a641c851720f520e604a896910722c8c5a4907520fe4204290907d2532244c45c890b0e0e01a42658fbd028e052c9d9907920823f74022901526aa006c83b894f1fc13ef6290907d2532242c9049079264a3ef40b08fc09f7b41f494c890b241201a448988b90a4241e4992870709963ef483b8fdf008e02cc9898fe19cf639f47e090870fbe3f848444fdfa0fa3f7690493cb203a00fc92e85430a96408a7edc54b24b9) (ReplayFast.packedGroup 6 0x3ada769c2d31da53ad675a8ed705863b0275ac2cb05a23ad2764cef105963b226f1cde5058a378a92fc2d3058e3b5a90ac2cf05a6378a769cdf5059a3b0275fc23504620d740a24ebb841202ca70ac33b02051d6e377833d05290ffe3ad83ff1cfe251e388894687ff0ffc74182bf0582385271fce3f059e0b2475a4e3f9d6e0b14764475b87fe0afc7418e97059e38521ffc2bf07fe08643ad8e3f266e497c745c6e32a0938fe74585171c7d3a2e71f82bf0a5254223adc2bf00e201d403b875b1c7f0afca3e8e159c7e39ea3adc63f0c9215142d143ff857e38fc3ad82330462398403981e303c20ffc1fd8e7b1c2a51f271fc0491d9d385631f86450a2e14ac2fe475b9c2a00b40258049008a011c71f8e8b062a1d6c3ac8e091cf63a1c3708ed31d1e153475d8905850e22ac48291369d7738f41cc83a927863a92745ce15008a011c024804b1da6192431b85770ed2119c23a8e091cf63a1c71e8e8f0a9a3ac440683cd2a3e3a92720c6e30ecd38fe70a82bf1d7638fc0078045008e0124025837f068238247208ebf0a2a14ac2938e8b1d2e549c747806d0df638ac0a5935a9d7f38f475f8e930a2207cc7478af70b5a2fb2720c64908ce11d490a8e409c7f3aec35782bf1c2a0114023804b06fe38fc3b192671da7149c2888ebf8c7e19140d285ff1d163afc7494e3f9c2a011c02481a5057e119c31f846f0c6e11d4226844b079a0acc406840f25aa1c6438687d10c3a38fa75dc0a31c29390675d86eb251938fe71f8e409d77119c23a8763251a005400b94d9089938560d282bf0c9218dc75d8ed312a253e480a80b3268a54d470a85772a161d9c1b8872b057e4d1415c947d1cf5542e11982352a15385631f86450a46148470a850b0bfe09b4a3e8094aa6b08cc11a86c30d8a00aaa7cc07712a23aec41c547d9cfe0b1474b4ed3857e3b3a75dc1651d753afea9a8e3c9d770afc05985270a52144403a94f91c823b3c71fc6450c7e06942ff8e3f1d7654d475f82c51e853aee79482c51d7538fe72882c51c7d3b3e19a947c9c83191431f81a50bfe3b4c7678e412a6b17640f98beaaa6749f49c0514b8de6452aa98c8fd068222bc152552fa36a4992a96c04d020554ae954859eaa531b84020927f24c9549e324863f046a08c40a283650b315496324822f0c6e08d4084810300a215d2a91c2d303ea0002a8bc35d00f64aa4a8b55218586023aa8fc3a91b0554761a4870125ed546e33a8254aa3339fc1658e96aa2f192431f910f0b31545632c84911015544e8cf84c0a21f020c8875511919a23d2a87c675286e466c926524ba4960622a86c1f70bb24ebaa85c6b50d6e00aa91ac4d30b313856119823509a2012c0154e0d846608d470692351c295426324863f2a0f15142cc55058e221caa9fdc67527f5385601780351c2954063889500aa071bfc93d550185d61caa431c86301b93836019802f1c19527e029949ea4f3018c93c9340a9ff0afc395535b816e4d6aa7ec06309e953ee1e181a0a5171cc494554f9846608bc0cd54f7846608c42fa81e2a57f08cc11a86c7257d53ce03182cd29e553d616394f3840202429a2c233046a4d12a77d4ef050553c62a884dea9df22ac20693849d73137c93e808e9bdb37b402b804b1bc537b66f680491d7153b633794bca69307bc9a454eb8e220ae2784c4a50981386670c854f0a96385270cce190aa23c22a74c6fb24f5408e38e80832045539e1df8292a9cb036411e473790021cdc32554e38ca64fd2a70d1fd009a526aa6fc1d703b600aaa6ec66d0452194c462549f8786527aa6dc4d109aa15d2a6cc7ad0f5e1b2aa6bc66d289a400434454d581160552a69c4b70cfe07742ae54d18d761abc3db54cf896e072c12c54cd8cfe073412d54cb8cfe07342ae54c9896e076412c54c78ca652daa62c653296e481434454c38ca652dc902868a90ef1a340a988771291530607e8248a97f190431d8600a97b0954194c8990d110c961948453064952ee8cc919d0966521c12a876f021e168a9cbc67d272e168aa5cc7bd034a4baaa5bc48d019e08f2a5ac2ad081552ce2f7859aa963127440c54638cca518aa4dc665293552be0c983caa95b1204a3254ab8b6a496aa4fc6f305315206332949ea80f1254a4052498c9e501c92454a98556102aa53c1d10445529647c862ca947197c8e354a1930e2092a4fc1932935527607b91fca93712741225499897e525e8ca8824a92b03dc121549385c60db2a48c71b056d523e1818954a91b17240bc548b80f60ad2a07c65d281d52263bc9487896619d44135485873622121d8c48704ea10bc1d854838a820302a40c193048151fe2d39402a8fb1bbc14a547b8cf204d49a7541582f65052997c6eb265e1d9a985c6bb261551e632a880a91d71f141c288eb104951de1fd807f244525ae4b591baa8eb1fdc9f58824918f22144638322a8e7197ca07547180fe0ad2a37c45d075951b63bc8822a8d7182411254698e261e02a33c6f30dde2072a32c303064d518e24e920aa8c3195492448db8a7615d2465c48128be23c425f845908ae0c9c1d788db1195517e46488d9064e11741d7545d8dd6024aa22c5412889516e15892c0a8b3210c4745457894e50963389424a8ab1f0ca29c4a71049178e49685e2a8a30a241c683c4a89f4664a26c66d27b9511e0789446a897)))) (q (q (ReplayFast.packedGroup 6 0x23444775379892a09129bbc67d0b3d4dbe27b8602a6af12c4a055345895a509a88ac2df2229386e01e8e1aa677019ca8e533780c253d2998c03929dd445e034936e85c30b8488b511f80ce447a4b7c06112dd1db6008876ca61312c4a244ec98a763b226fdc6df1bf54bce03184f0a5ab1254a0e529f8936507a94dc48927e94a360179384a4c3124ca0d5131807244c281bc041206d497e01f938aa4970144984416f845a05ba1c4c26907110c1e13383069083099c420484984ce2122461c4cd118514e62668538a43712347a14f138cea3c4a778c4ad1de13b9e33c8ee6a42b19e475a4e37892238da71ac65b1c6944de0209136a41f01bc9cc51ff810253da8e5c03f260144ae1059476a22301cc9d0507f89324f1a80bc2ed222125160268944926f01b449b4fe3890a472a48ec22f123923ee11888fa9daf1a0476b456f8dde15ba7b4c6f11c293d9602b90169eaf1994a584f53896646748cc86751e26094c3de81a50c013d2e32785a70d153d1ea3783209e87195ca724f398cae13048ef94e49e53194c24486110d124814a714f1f848e53840834f1b92fe23e491d4f1389662092787c4910cb2223c4ba823b282a46ea77bc2ab25813bc633893e89ddb19c425387c3292e3afa773c53b0b66167a771c48109793b7633a919d2332094c1ee88249c53195c7144ed78972050c1304ed38cda1a22764d3c50aed3b1e24c94309d8b03d4a034ec18cd6194c3444ebf886e131275bc1dd27bd3ad632d85b30d3d0f7e8cc8827104618ac1ef88849d17106c2624e77816e00dc9254e718ce606b41294e6f8266059a732c60d0d19396e3408133234d39463448e4da0022092722c4a72815178e310861f094e1f0c2f188249c77072c25b84049c6f196411e4e358a7616cc2bd4e259c4a167a718c663048d38be3b0881a9c5b214412a4e2981a208f2712d2b300fa166270ec04905de3b3a2b7c04f067a0a622b0c5610ade192a1f6c091274e215a1f5c3ed08ae0faa70dc3a903112d260308b4896b348c45ac4e1580aa13a2708c0410dc24e2a701c6eb266137fe34e882a9bf70ea41424df585da0f226f8c5b10f75377e3708dde9bb301bc6ec4ddf8082377a6f6c0410dc249926f4c2e10b41379600f929a9bc716c43b14ddf89be47fc9324ddd94b207ec6edc85b1155376638392f294b31b8483f4a259d36231e37680510ae613a23add21b10151686027875a849b3a6c12685a1118e37647638a590c7e376c3878a250ede19242cc85b71065376e37194fe9bb30afc37183351d9e1f9402790330d721d9c2d8926694b31b8c15f9356944b0afc2a288c70b421b8c72082bf1dba3b147a38f69058e0cd477b94e70fc23d92463c2bf1d1522060298ece8fcb015c76745a18b420ffc37182bf0e561aec3d8880d1c0516861ff8e410dc60afc9ab929f1bfd093674d8e4107fe0afc6f285a10dde0cd4a73824d2a3237d46f887eb1bf5093674d85a10dde0afc19a829307323794a738e411d9e015c029802d001e013c13983ff0c7e19147178881266e18046ec87e5049a38d47148e3b1c62231c99547e59ce239bc3f28e76849b01741268f0f1c3639347a5814903de4cec995424d849a176c7ab8f1f1cb61b4c99088c7a41e4de2126c227045e08c46ed826704d229644fc8a25091a09344634ddb9bba396c6ed8e249bbb37743f28e509bbb376c3f28e1c9bb7017405b8fe31e261fac78d4dd98c7e1914300802d1bda37c46ee8dd91bbe376c6ff84c926f205ac05b80650bb621ec56588368b4316849464881aa2e01ec70845a187fe378c6f485a1001e01ec7168881028e052470a8e1c91030afc7208de507fe378c7178e651bd23d0c2d080831e521764760803303ee017c9b645a1857e39046f283ff1bc638bc7328de91d8200cc7a181f700be4cdc7ab8e370b42215404645a18bb607dc02f82bf24d2219c44093411e52443c9b1834106ba0f4471685a1037d38de1ff8de31bd208bc0a38ebf1c5a05240a68e1d1e720cec2b681089c5f08cc31f8645046201fc20183fb26fe17f40f54e1182be3afa6f4c2d11cf537961ff8de51bd23b4c75b4de99bd248546fa4de587fe379472082bf1d9e0cd4029804f001e00b402b92a91d6a44ac6f083ff1bca0afc7178e3700ba38447a18ef11c3a080405b8149011a441c42a8f2910ce4e548874e1180ba0b4c7228e111dce3bb40fe93a502924cea75acde5057e003c9548eb49bcb3b246fa8de5059237a271bcef705a63d4a717ce3705a638ba720ced707fe0afc324863f1c82497c9a28ee2a4bf0afc92f4ee3857e192431f8de32a2e54ac31f864924c2378a70ac22f046a3852720c2bf1dae3b8c720833b057e4b540078ecf1dae0ffc9bb8de29c830afc96a800f1d9e3b5c1ff863f1c824f0c6f1808300f61eea9e1c2bf1dae3b8e28995089d8b3b741618ec49d8f3b1c1618ee29c830afc96a800f1d9e3b5c1ff822f046a042c9bb8de30dc639029bbc07b02cd4b5676b83ff057e4b547678335009e4d6e1bc813502cd39069bb8e40a5ab3b5c15f86490c7e4b549a2c5132a0d4b5615f83ff1bc64aa476b8eb58c7e1924a8b859e9bc73ad46f18df49daf16e476b4e2d9c6e0b447164e659ce20b44732528d87fe378276bc3ff1bc20afc76b925f866a0e02764d25f1d913b5e2928e7b05a23a5a75bcef105a2) (q (ReplayFast.packedGroup 6 0x3acc8f3413f80e201e410e410d890a04fc086872f092a064c549838b096a4b541e287a30de6129c26193bb11de23c4155919912ea101c40487bd29ff187c4124a938e5e064c24a810d090a051c25384c311de23c48cc88c912ea564490f874f101654f454954af861e11ea9ddc485052a130c02788f1049225d432688089527201c5498324a45713dc2ce521fab56347a549c2730f4652ba397c10d027e1214253872f07162a4c2614f0f9e262a568cd8252952712d447788f1233a466444795672b2e2a4633a8a459e264eec129472f821a1cbc09f48fb8c6219042be472f894e121426188ef11e2466444795811de21cbc47d86752b3e565a47dc4a7090a130c478888f11de46649ee958090db10d4262472fab3231aa092c2712a85043609f880310623ac4092819309260dbc086838b06ce0f1432186350c7a191c199921e821b129c24284c311e225d44779199233a124c0c9953f0612291408695452a36521c087876f0e5e4d8c1b6846b29fe4b52397c8f112ea1214aa284a711de467433a8253034a466478987bd290e1dbca8d810f278e46646d193971de2372a183d3c719dd043608688fb21660b5620d8a92824b200c4188eb1027e55e409f836f094e121426188f1111e23bc8cc919d100620c42498315027e0d0409290b305aa106c6278ca315222a5432c95951c6e08ec33a951b290e00dc062825302261dc4183816b10850b566708edd18ed049624284a7098623bc8cc88f112ea56c4ac68493097204941e48f0f031a27f4ad94125890a043425c824b094e130c477919911e225d4ad8958d11ea22fc447830909260c541a08271071a56cc32c95951c6e202c39780c3018a1cfc19f830704e621b416a95410286049216ac0c304960d04aa78125083655fc76b853b039248aa092d0190292049403382d4821b12e425384c311de46646708ef119ea050c08651c5894e56a247dc4930972501c8e280e901f618bc31a88fb2b1e00aaacfc1cd1dad560e75895799d660d9a9bfd1f31c6d04fe0a3837d090a051c24984a7098623c44ba813f278e358c8e095af186d47064ba888f239e46ec0bd87a3238104fe24284a7098623c44ba8493027e501c8e283330c9a55e4a57413f894e200c24284c311de4674a8488f112ea46644188147027e56c4ada959f2b06328c3bc90b326fe0f6c41155b5a4c20dfaacfc485094e130c477919911e225d4ad8958d111e09c4235838d2b66567c8e755b3894e130c4779199189e27fc7788c6b258a0432ad8c7a3101246ec30f93dd189d56be0c9953eaa7b1934a9e55ad8c9a471aad2c801061a11ea09fc4a309260e2c24284c311de23c48ce919912ea3c3c09f959d2b4904fe1c584b71c76072c20487bd0e362094334861f04c2202409f87a324c20ae2ad5d4371909564624a8ebd280e4714317864d10121e8c96a94af08d65642a84c6752a110f7e1ef834cab5325cc4bf8edd2359569e47784c2ab4b546c60353b583924ed2ad1d56b216556863a78303064554fe080953eab07200cac1559f82f64702acecc07022e30daac1c8352b0642caacdd569239d4dfe251835326fe48ea8f0d1e1113956669e28d3aab2f32149e28c06ab03560468f52c5827e4b12acac8f111de08a4787838311090d1622e834507cd564e2578254ab23469c02792b0926b050449a558f84660e348e855878cb21244ac3823aaa9f04f4aa7558d851a06541e554c1832e5302ac5c2730789562614e908cab0f47cc8dd5585919a224aac1c41f1aa6045c65154ff878a1e8c19994feab034f14627556b886a55aaabfcc4f1c52368aabecc371c52358aabdc0a905fd55e63d18808aaef1ec41e3557580fe0ae2ab9c7b1079155c60c78197005555be3d883caaadb10dc20f8bd4aad7107c6705569a3be130aab3c1cb1dad55968cf84c2aac7129421b95131ce1558637987b0aabf467c12a555d886a10dc5cc555b894612946475559883e42caaabc43717755556331941aa8ef1214a3b841d1b4547068e083caaaa72fc40db8b86aaa311cc23283c6aa9f04dc015554d831a00aaaa5cbd51b5a06b46515549871e1e82530ca5f14c21b2aaa3cd1f083a2eaa561c74f1a612a5e32a865918c1100e18481431dae0dbc201836c948b121454b8ac3148a4f1c8e48e8a8e7b14fc39e5545a78e32d2aa1c38d0055550654b841b148954fe3318248aa7b030c124553b8b420f32a9cc18f0055213e42788f6aa6f19042cc55258c6e1924a92857aaa3f0914a8f82468247479c091847aaa6b12942508ca2aa57013c82a55178946545aa8fc04d020d54768ef84c4aa33425484e87df2135545e2508d52aa170e3c23d5509822e0952a83cc671c52371aa7fc8090c9a0922a7cd395079953de23d91e7061a1b2a91ac4d5246953d66778e291829443624983b3221953be01081e6a9cf198c86e856d048d46d68da8284a9cb01d415a54b188ba0d32a3cceb106cd51de9e38be6a8df10dc85954498b6215e2a18c285236a0a9aa13c67304a9507e478941d911e38a2a0dc5b12735505608b81ab049d2556242946112aa25fc22c940b91f2130a9fac4b708f540460279010a7d306dc3398252a7bf23e475f53c78e9a51e29e2c659296d4f0e27d859ca74f475432c91f3296d4e8621984c4a7331d3c87a539588e60cfa9c5c33f06120dfa9c2c35126ff) (ReplayFast.packedGroup 6 0x3e12359c70d0fb21acc39555f5871657b60e595ed1c7557ce0bd8220abe3455c7d582cd22255706340855d2b82469aaf7c2cf20e957b6204871b057201ec12c55eb8f8a4402af4c78121f5579ea0a8cacabcb1d346db55e3884a2f7aaf0d1992b9120a63de8828a82b12bcaa851c180ea4cf28b0c10d22c24704af08411087636c426284a111de4674af1836f2829578eaf0841122c2470426288ef233210ec6d884a10f8a57244118d710ede0c2425c8143292557868b0810d17ea10dcad555518ef254248cd9486a8730764a1c51c195264704aa855df8f7a1dbc4115161a2c20dbcaef916123834704117810d089609841b355dfa2c20dbcaa8540ba81625faaa8c831021a55748595161890a129c26188ef23324584549843b1ad21de44ff8822a8ef358c14e8da2a38719c49845161890a129c26188f112ea23bc8cc814706fe45841c592610f46202430f88270ef235a28b0c147021a470424284a7098623c44ba883106fe0a245f688ef2332458420e93c71aa651dc98481010c3e470a8b0c28922460c541cc91611f5e121425384c311e225d49e38dc70b6204048b7814f1fd9458615f8485094e130c477919905fa0b948ba91570daa1bf414088a324d25094276903722d2142c8b051c39016202439f87a32aa2470aaeec4b923a1576e0d2855cab8f50b4ae355d98cea4932aebc6550a9e202aaeac07f272d574e331939aab9f4c1c2ff55c7a42e522c2ce55b19f460b147d955418942107426051c1828e04344188eb11d6647041b3837f0876571c0868eb31d620d9c2538485098623bc8ce919928de573a8e0c10d106247041b795af089642ca8e0c10d094e5564477919911e220c48e08d712b9236c28e0c147021a0dfc144908b057e25d4253831507321214ad890ff0dbe0a0445188af23820bec17c82e321da3e6c84f8b490fbe51b28e0c48521664704aa055d19dda31aaae7cbbb2a1250945c395cda9a62fc21f5c1af0f9a0faaae5c34b08ba0f92ae3d46f17e956bead78433083a3382ad7cbd508362e62ad5c835216550565fa8d71198650546d855a391e248eaac5c38d02e20f12aacc4c50986120caa0cb71083a313a9d9d5411b61376e242880884c31f6c759410d84c2064ca4d810c8bdf23bc262426184c217bc2208a91828e0e022f7c261094e17bcabf81ed0732130c47888f5119256bc439884d18c2309c3a885ab01a61e440a98155064a1b5402e803305a2376a2f7c10d04c24eccabf87fd094e051c33084c311de46748cc95590a7617bc627838b096a559c5488c068bdf46648ce8ef118d6567c33e8c070cea3b74789825329763a0c0d283e30bde0e0411182e521195566130957f094e043426188f1111e23bc8cc93b3092e1ff4ad59559071612d41e487ad0f5e20cc40d8eb10eae11ec180958b14c250941598d3b03a64b02aacc8332ab236a29d9d57f094e130cad188ef233a46641c58d692a121de465d8823039612dc9d955a3aafe129c26188ef11a2568c61b8c27189e1de418183deab47129c26188ef233235a43bc93091046187c8c787c51a3d56763de8f12aaff120c2408c26aa0f11ac1c6940da58a469a130c10d092e09842088441087a20cc71784c511de23c447a88f323322374447884d1096541cabf940d0f8a1e8c78988170e7e5674a108c15090653d2acec5ab243232d2a83c4a72b32571c3e2946d2af953fe11e861f104a27fe3e28da884c3568c1b795a3021a125c4198e2f29fe06540c6817b094e572c1c592612166098439f87592a0e120c4ff89fd186e3184a6c85ab055e391471d8675180d541e25384c311e2223ca834261906638bc905862f0c9a573424189ff13fa30dc63087790b560984ace90fb21ba16348064261839612dc9628260ab9b129c26188ef11e223d48cc888f109a08ecabe8c610ef216ac41187e70f1d572eaac9598ab4720cc758810d0ffa2a4c1b395a2ab8f55ac2418c372b8e313aa7fc10d0ffa53fcae5883328f1572e086849729fe0e2c1e28289152553fea7f836f2ad6565641990b2aaff313c241957ea81b5654241940d18295656a0694f4a9ff04345498833094e125c71795992b2a53faacccd53189e368c2418e292b32477c93654ff883e129c26288ef11e2466444794ff2b931f14a365595892e0a241e284730706030cae195950e7e1d84ae48c4f01a2368aae4c41f098a3bfc478888f2b9230dc241957cab93131447a884d11de129cae4848318c216ac3bc878cab9323748cc88850f8a0d161a28822a9ff129c61b87c5090653faae3c4a72b8d53fea7f823cab8f11442418c150f8a504aac5c0cf045223bc4788885111e23241c195ab2b160c82ae2c7130fb9570e2499395078904360868dd4ab83070c9624ddb9bb60a1239ec4c50986107c2408d1e86230c4439e5537aa6e17faa56d511295956fe27b852e9d033a0443c55bd81f64b12addc24d1c1230540688ceeab7310d460a55b7aad238a2adac28b078956ce39f880d064609cc1e355af911e5602ad5c17b0472033c69b559589265652ad4cd69053a36a2accc41f2ad255faacac33f101a0f2aac8c1950789563e25e8ee30906309aac0c4832a0d55e62418e28aa8333e414e8d70a77750dcaa2410d821a10f49dd8da90822121425384c111de4664a1b953da43232ea9ddc10d08822a4e0a3837e8e5f))) (q (ReplayFast.packedGroup 6 0xf1aa96d52d263d59ce00c800f020d598e3eb917cacb33b5c340853b0b46192c2fc91beab6b009400b8102ab2356d4081823508f50a2e14595909dbb12b476e888cabc719d42598252aadb12cc76e551b8966546a086d68124320432aa3d56d2d5d46d624a95e2821b46d4b409659096a0e2caa38dc3021a2fd46618a452ce55966aa38dc3021a2fd466184a5049a34fc2408db1083a5912acbd69500920f12aa3d1b52a8e5a0425a8147049a0e041559659090a20c47598eb1071658e4acb9657190a1254478874f265a232487a969d2cc55966b1c8cacac5f12d4b175597ad6232146569597091e5962b58d6b1148a123c44688ef278a595c62c56b19a52121425284c3148a23bab17c2ab2c71578e0c9931f280d551eaa391b5ad020d041268399028e20c41c082e305f60be417682bf213e43b47cd908b16921b5401991b4aadb55b4af15547ac5e551c6518cad170e1074ad55547ac5e20c485995472d5f55b46cd5547849a551c255848f1dba23bcb2b8dbcac8b13048cf95d8a6c74d8c1b6562f849a591475e810d1a52366c6568db7095620bc859962f28c15916126810d1a52366c6568c592c8a4f12b56cd2917563bb469d4fab85923eaaa49c3010ede524ab55c08b17cd5aa618780eb27815a9e25084bcad3f030cb4f56a58dd21b941e5456d8ada1da2b51c4f72b9f19f4ae756a1835e06ac65f569f82f60922b4ec6eb0ec95a6e8d78826ad330c3ca415697909a1e2a968d2d1100d5a561e2967105295a4e5d58c852d23543c68f568f8dde1d92996c80126595a363be877f0d955a2e3b79486ad1307640ea802a87c312b433a8f1307c2094aa85c7ff2a1556d6239830f02060134ada56878f8a313a7c8cf911f0a0b147c1568589ea242c904925ead07229c7ab4915922a44c2b40c24d2cdd59fe5ef808b19d15986b308bf4acfb50945f854ada95a59d2a60c663092a53028fac79923ea1ec2b3dc44106ed4f863e493e0acf324b42ef56778b92192aaa3d5471a51503634091d7281959d624084c2ace723bc75f56058cfa5812127d19d11a2093c1a581a505361012a9cc88b04091db624a822f0cc63af448e876d2a724de298fd671263e0f127d2c4b11f49291633a84b3233a46645225671878a1bcc1e4566f828e0df2b36c7bd0c0d59ae25b8406aa0f1a04a835669892a065c1e5804f0481599e04081e6a87312dca1c53f587164fd2b32c89b2a11592eb259656acc70f1c23d827306020c8ab30c08b19f1597e08b93fa9f4f3e9c0a8565d9316227c738565ba3323c4a1efc4b111a20f7ab2cc88f11e2595e25384c2acab01e40f043458952466446e83451109578602892c8ab77022c1015599a39246eaac0c779235712c48d555598a9644daaabc4b10ef20d42a7fd10f0b3951f638c87d4a68b1a048dc52a3990a505468251618e361f527d4c871131520f641e80909f4b55446614f9d9f4a3e741678fa8952732140678c068fb31f647c3908d059642a2126d161049a275e419929e92af10dc4eb48a78782526a3aad64111dd1aae24184c111de23c48cc888f29fd09368b08493049a0dbcb1d9647049a36f435584110876545cacc87552ab230dcaf088ee8eab120c9c695808d5736f4b2386ab16e210dcaca46abac8e120cac0888f11e2131426184a32aad0ed619d8fd8849b45843fe8147049a1aac1da873f0ec20cd419d837f2b760d9c225810d19d231646db87270b5603447e08fcb1f9e14a44a38f7305863f0a355c49329360f0414743b5849a10448b087fd1006124c18a839915260d0418483b508960f441b386371d3620741e087af077e38f419f8e7b0db600f414388a3114e22bc4ab8dbd098a23c444792a30a861d54355872d1d420d7c9388e7f28fa0a8a951c147254656040228c152c2a2dc21daca93049a4584249810d087a366c1da8833102d0ed6674872708221ff424983c1077e0ed49a291d10c6e594e419920aa68b12e49a28cacaca33bb4603964fa9a631aaad4d5a919e14d8e9b185a2ac9b07249df563d8b4a14b29a2c46b079a1e8c33a9344ac7720cc717424d849a5574aca428f8cca47f419d881c849b2a4c8b0810d19d209346cd84232b29093667487fd09260e2c25a83670c6e093439f881d0f5e1c9c74b828f2c761caaad7d5af2c7a33a2b25d19f2a115926162908cac8f04346de5645911a590e8cc9436a8b7073ca2d555daaba33a421c8bdeac834664b1fc4a92b9158f6211843917a9569638b8780a64f1c5cad28780851f0a3c993563b8e1a101ab1cc67509660e2c20396191e1f1ef40d28f0eac6f464c6db56358c7658ce07480c0ac631244714562f9dba25cab16c82f213d58ae96293beabcf579c6ad56298f864feab13c491239d589627c859cac4730dcb10d415180d587e29d9600ac3b0a7484f5161a2c236f254ac4b30cea2a54a4343dba13e0f6c859561b8f8636b2b0cc38b0809585e8ce95d8ac2b022c6f056138aba01e48d356118926065c07d8240ac1f02ccb048047048158364b9960ba3323bc2b04c0450165581e9628258851f124c14756058a76168ab01c7c527f5580627b95ff8cfa1662ad8d5b11f5554de33e9536851f0a3c37283c6abfb261477855fb8b9a192aafcc67309663bc40db8a94abef57dc16682c720e957de7c282c11f051f663ec82c9058e3e423ecd09505a6) (q (ReplayFast.packedGroup 6 0xc8e4648879073e0c8a1cdc74f091e25d41cd8625101558de8fc87312d0d0e6e181848f119221e41cd95a0a3470434b6a92191b8635fc2458d5b0ef2468cb1b56d5828e5b4e90c837c95872b0c6e787511a7d2b0e3a68ac2ad8f1a0411791e70cc6247429d91d9281938be24d8e2eaa3b10a4a8e929aad87126c23d56bd855610fc71d56b589125ad2b0dd61b239d5ade37887b6ad371bbc3b1563b804600740a256178eee1c8c3c754f5882e0fa2a0fc4912c2d06f620996a68373507c0de969b19d2486463b84b30372126c0868cd9182a122426188f1111e58eca7a569b821a507c66c8c15091233e4b5b8ce8ac9f4654a1b5645ac8a5b0c6bf5645885610646cd5623896659129d5c62f27555886253969aaafb5b1c41343958ffe0e5423d541f837a0dbc0dc41c19b464f1c6d841bd837a0704b11434588fe59220e0c1b90382126c08683451a9212246ad964911e2223cb1d957c868b12c4aa88344a3df120c2614345837a32ea0e0c1bd1ad25b24b108dd5096232eca8491ef113506f60de810d1b7a07046218d491af208b6241841f0eaa5a9a0e0d6bd1ad211fc26188ef23320d14627822d085618ac0e0434588fe08a42158da903830e141a241bd9066507a004c1c1001206f2a0fc1b9021a593c24d8e2f2da630dc6a48d5b1ac61224a0f9648ada706e4b27849b264d56de24195b6ada3470ca698dc0ac9f0434b278c371a92356c6b896cf89065adab27c10d1b7a5b3c6218c6f091648ec3d488ef11e246644ba964f10115b3e6de84b1021a120c26188ef23325b3c8e194d31b215b3e2588dbd0906130c478897511de4664a6991e32d055b1e24896c6ad9b10a49c6929aad8f26144c691ada37646b2b62d1bb11e1568e8dd95a2a64f12dc1e882310ef243ec340855d234e1654867931b213e1004993568188ba0e0cb4056b9911a38a2b43c6af0f014ab60d792acad07470c6eb43458f8a0d124abc65912ad59966b8963f1b6106e60dc8d36ac93129cb4955d191de27fe8cc942492e30434b2441b9906606e243ad19d2332546ca43810f2ba10e7643a84c483732a440dc839d18b24864603810d188625c462784132d0623bc8cc8675045925c60868c43090e0aac734473d8e0e25c21cec39d1b7a129c39e88ef11e2466444794b70c3e27fca29564b8a760d7c2d8859e874f10ac2188bde873b0e740dc82ab091a04341d38d7f2c93326c734c4a70cea4684261810f11de46748cc82531e26521c42dc1a50f7a1dbc8f643a7828e0e740dc84b50556033c1a0810d1fb2427c42d9595250659241d383a321fe39a4845564989663f642468229047240bc4469649009a466418092c9290e57463b7836ca50710ac656485b85f20bb417d843f1f36422c8769283006601845a4902f116e060442d52ef8e7e1e2a951c73f0f462072740d4cf173139a6379804f05311dee3cc87d4873b48640dcc1b9254635a40dc839d180e31640868c43090e12bcb25439d8372123408684b10ef60e74b258d7e873b12c4181839d2cc91dee258810d19365b14656470f8fce1e421a5c70f0d9506e669b96c7186e316474084a30606043462184870372313c1c284132d0623bc8cc88850c5608b6b43945283730434621842b0396305421f84b707a207b42518303021a310c243824b1dc623bc47888d104b2043c1a8834b2d721dec1168e6900d606e497782a69d035b1c62c8c37094604346218b7108523b8c4788303090e57446278385088e3a02ae8cc5929a65742b63cd692d8e5b22b65cd7f179310dc5e456c9821a3632b63c4b11b7a5b16181839d11e21234b4956c3883e35e21cec0cf07395b060878eb6ac93121cb24558583022fb27a1d4652b0a3d0ab5fc79929a21f52b5ec4b1095a354ab5dc61f26110e762468229111e232443c8239073a0c82a9cc2ab23d92246a9c8890ac9f187cb2756b98606128c1a5887905360e0c71d564f98b2129c9ee94252c9e313ab5bc4a72d6b47bc478969388561302941c04d250546ee24891baad0712847715649911a224c44288cd2c915a06203829b0699592622e839b06414ab625687cd255a3bc2b23c17f03062112b1cc4a5098558c6374829686a74674a8d434f86a611641a7495792ae478a8ddc88f12ea473c1d391baac370ea48dd5617ac6247cc9e353e989564fa2ac8c65927e650da80ec88f04752ab616891749527015c80e4415882a35e42138d9a882b105420d8d7e92af25f4438929a8d57004c00d80b2849b008c00a8104821b0434549824d08225a0a126c24d021a125c54996810d5612d41c587fd045e11ec187932d23ce564477b82ab080e20cca4d818f29c2520433284971eae527cb0b8aad12ae42cab0bc1a300561c3403982fea95f59248544a938d5609340a38a9308760e02549c833021a125cb4086ab0716051c12687fd096a52bc7ec824d2d021aacac882ab096a58e490c8a92ab23051c1268380a95f585c0819591046a52bab0bc04f009a0f12355d68124321aaaac7c7c52c351aaeb239547021a1aac8fe824d106636f4a9a958f1fb25a4c4778a93019e313cb0b8b708d57591c08686ab2a8e5a0e419968321651aae06196472a8e0934b498dbd2a6a1aac7718c072d0e54b6b2d88eea95f52bca9656b389020c8a6facdf507995ac627b85a2ad5f1204193569da92e1312b4ac3c900a6) (ReplayFast.packedGroup 6 0xe144035169839e0ac42054bc99792552a7d2c6f30f653dfe3da90ff1cd337543d48d8c9bbb00d46ee4d918a7616c42ba4d7990825952689d5e51b852f26b509552882b10546708cd9082633a2571c0fb1197064412043a7874e5b2a420c021003605122c6c5950b1a14b22b6c41922f50fcea4d818b2dc2533a1f8c29d084652c4a0943e7845208ac60343078cc60644b7142e5a35e3bc20e0d3eb0ff106e634095da81971264a9f40c5ad920f9c062929f05ca0f9c18380c501963ac40dc8dbd094e11fc26188ef11e246644ba83f1232607049dd856c87e3129c23f84c311de46648ce830909320c541f883f319f2373c66184270b56546ca4381110ee24664a43876f233a546c0878f13096a0d044208f7f0c8e5ac43e18dd690834664a438f13233a546c33a8253045629148b78383110a2104489934322d213dc2868dd70bb645ca1f9c4a708fe130c4788975278e371a1f8c47f093254fc0c5819119762b5c5698e69126a0ac424c953f2d520644a1741b99f4a122caf384a7098623c44ba9193278e2b8caa240cb828e344a062c30705ca0f9c08681471af20dfc18480c51c5e126c0dc90b3088a42cc1a08eb303da3ac41e884b508f60fc41f983ef20a6440484f806b0e0a0aa445a92ed019611fc73487c30011032e62c8cad1b6e122443a96b8818b051c172837f06820f9c18a8dbd094e11fc26188ef11e2223c4ba80cb018a31849e38c6e818b043471480c51b9d032e6338543021a3754062ceaf0cb2586c40588091c6e473c84587470e820e8406280cb110a210448384df1526430a0dcc42f03710c1e17283e7021a051c465849923264a7c1bf8341060e3e6cb07805b09f601d4867909f1bb21c1c94c8bc9122642cc45c844307a20aa2183d67f2cc2129c23f84c311e225d49e396ab060d232e086819d119640ba6bcc14705ca344e90c837e9793109c2168bde95c750546b14ae18a02180a4b8c4b12a11232e3ce958516e11e760c08c6687cf0b9454843ad8e9e0f9a172c2bf075a0b943ce836f057e0eb4172879d021a5914465842b2d0d232e0dc8499264e35a23cec10d0f3a5914208966f055625c4b5e81cb2372534c2318393081618bc46587d329a220624b8c10d2c8a2b84689848112e12b86086964508fe39a494148cb821a591415590a71cd2486494189708f3b0e9c5e442e585ca1e7494f81b88f3b0eb426288ef2332467417284a7021a051c1be879d1196326c33a951b290e3c4c129810f0ede1ef43e281a52a7235e2465c4c511e223640dc94630e7e3d5c3d1847f119611fc0dc94630e7e13144788f570f460aac7348c8523fa526c061817b28bd1e761d6814706fa129c0dc82e528c6131447791991eae127433287fd045e043457094251dae36440ee879c95c30eb40dc82e528c61cfc26288f111b23d5c3d1847f15c2232a3cec4b90dd63b5c0a181d70f3a4cb423d876706b25962570c3ad08fe131447881b905ca518c39f8f570f4647f4a4d959529a6030c0bd843f28be5ab2172c3ad03720b94253810d06de1314477919915c22b8c90f966495c73524ae48d7895c304346c684a7098a23bc8cc88f5109a23c44ba88d911a20dbc24c847f15c62b8439f91791ae21de4b41878b0f1a208c75b85ab0fbe043c6e783512a7e1174b6b5179894e3f8a571c47f22f23e92570c4a7098a23bc8cc88d106de126425b921f15c22b8c6b887792d06208c0ee8eb70f7a043c1a8834f06020a6c205840f05da0e44ade833ea43f11fc26288ef233223c44ba836f22f34f1c8c98d632d7647ea172c10d1b1a0eb40a3837d098a23bc8cc84a705ca486490f8fed0adb36c4a1b8cc285cb0eb40a3837d05ca1314477919911e2043485384a7216639a42b68cc3203332147f6c74f1fc515b621f84b5094e25d47f690190e9e498c405861f0c4a050c2b65019ac9a5ab27f6d4252db9232e8fe949b018605ec1d788cb070a347a2b6c3232926209a172c36f06be0d7417182e705ca45e480c91751f5e1e1c0a4878322de3fb42b69176adc703f412156e1a9c2553ab6fd21919855b766eb964d83ba3b5aa20c33b06f949d66a484131aa547de2818084a34712144054fa59f4a35c2787d2c52c9a00aa555c71924e92a9e3d488eb8f6a43fa403c303090e21e21f3c7a9100d0eb60dc91a31eae518c3d186eb0e7e47dc65694151ab63c3c1b781ed282a12cc33a822b15562a9c0868d7f0f4634a424394411b3659141c287c52bf223ac9fd8f131b820c140898985130e236447080b109ee0ebc1d683e907ce00f40d88dd9107a3ec2a20d4151ab6043421f94411ded3c3e65694151ab612cc33a810d1afe0e9c8fe949b2b2a030c0bd844706de0aac694848728be261444d8f0eadb7043c2ce56d782f60ebab2ec4b32cba5092b58c67d2d615b560088021033d47de0dc91a328c61cfcb6a8e2f1b6e16acb6b8d9b06de356c3bc91f72c7d5b66a4d94e1033d5b5e0dc91a32daa0434a318f570dd612743fe822f096e5b5c184944108f55b5e9938d5aa8830e4c3db51a38372468c65694151ab60dbc6568dc3021a35fc2458d290e9e5b5c6cd87a9288250dab6bcdc31a521d3c65694151ab612cc33a810d1afe122c15587a9100e25cc8ce91991e1f546c1298f13290e216e087885a9def12d415584b30cea3bdc7878406ad0f043464d94151a91))))) (q (q (q (ReplayFast.packedGroup 6 0x1404885cf006a1f74790471f8ffe5e5227ac2ef1efa0bc423b8471080a0afc37b871f1db2379c7338ed11dc239b442a9269269613d2736c1f5251a024470780310666390ca4f97908e3f0bbc7be82f1057e1c7c3898f591c02397673c903103ea22dc206928d01221fb471380311eda0ccca4f8e5c8e3f0bbc7be82f108ee11c4202871f1cda0f6473986af0ffe1ff43f687b11ce939b637b82ef057e0a9c45a88b725da103448887d70b9e13d47368def03ea0012bcdc7c31aa12a3e3e18a8e92733b2c7358ee912723bf2bccc7ed1ed95e5e7a087e71dd53dc678087e71ee13c2e2c28f0aaf2b1f54770579390021ffc13584d10dea1b2abc8c7ed1dbd5e3e3f68f5eaf1b1b4c3688f1c8eb7169c3a6875aaf171ba4178833505255e267c882d1059641d2bb2c4a70ca25d92bc3c4a30986114c1a857858ef2489abc1c4a50cde491abc0c48f0e9e1d6ab53c41f2d4d24163708904aeff00f436f8286914b229489955f1abe20b1c1608fa285ab290c16a8aa8aefb0bc4a95552180665482bbdc3331ec954ae199952aa5271c1c94942f785ee1682bbcd077211a0b0c7c3577780820a1abbac2cd1f695dce4c289752a295dc6ab4918ca92f129c33894972ddd56f6ade9452aedf19bc34590011e2539363368e4caedb1844346576b835612ac88154f989260a24a7c5769870a4ab2bb3c5b724a95d962428ed31ca224fc4a4897511f2376e6ed87e309815d8e242874f286659d2bb0c4c10c461a32bafd48720021a32baed71327f95d6e2599424ad2711fcb4957598cd6182c3445757891208eabaac07b29d55d4e3e185e6aea312c47285319856e0ad43579318851f126c14744038972100aa79c03329e55c162419704952f194454b4dfb807a37eaba7c6e52a01538e24494e2ad3304ecb4c43118efa0c42591c03d16454df6165937c9e8f121c7a354b38cfa52caa5dc67529753f9e0368fe6917b01e445e475b8ca21d6aba6c4ad1a994e36241938c872b08cc1ca574b927e3b4a666c4a70962333291bc66d246e1a22a77c61129dd5d263088b76ae8f00840cd5745891a08f2ba1c49f08f55d0644796faae7f3ea48c65705891a5c12b9ecef119395cee0ca828d07895ce61468058a76f09b49db5737a9ae345ab9ad21b1a2d4e369c6823c8bdf17bca8d4329831a0ca2b99d19923855cc63378689127a4664a4351f3a3e65182b97c4a51ce1564e08b9592ae5b18f4323859eae5719f42ff54938c72524a44cc8990d155ca638e86caae4f345cafc8d26963f2c7c21b8ae8adef202c4ba96f6ae4b19b492357238cda129cb90c483248d5c7e246823aae3b125c40e55bdab7a262a726ce4d0d155c6e3369452a6a711ac23083c68b474d4c2d157198cda129c2409246ae2f19b42539246ae2b1a34b89c62309895c460108013020d5c3e2a88fcaae1b05d40cd570b8cca2072b84c4a7244d0aee03d82baae0f18f43238598ae0b1244695570389f21c7a9fac23127e95c0607f967f0af15bfeab88244adfb135c36386bd0faa181ab7dc48304795be644796f791e25bd625384c0ade7193c6d956f18c9e357ab77c4852cad49be378926e942f129c50b43298b920ca242cc85903755bb624096568577522c15d912cadcf193c5a6561989065b9aa9fc1d32c314c0ea9f8b0c9e3f19948fe80bb1e3d1dae37593030ed55bae336868aadd319446df56e78cda129c92756e58ca6193c62e567f80ae59fab71c7c518995b863058cb8adbb193c55b56d78c9e535a79cc48d1e715b2e24b94d9103939463368e50abf7194c585438f8cc215d21c6c38d08ee0e3cafd56c985d207aab5ec495024a0f241e3826b2ae15ae63318574ad5b31f490d8bfe9983320c660875319654176079802a86530e3482e42518cde0ca412856ab8ca2194c3278c6296a319443278b50a95f52bc83b54f7892653dab50c1c504355a5e328865318d131b63058c6caa9b0134aa65687911e486a70cc4af1aa931ce70c8e9a98e331cc21a841f18e101660ca8058a2ab120c24084851851442e25191de9f733ee488591551f953e863088fa0a2ab05247c6510b829605347b948999132094a7dccfff1f72053c7ba51038cde0ca41294fad894a557a7d0c60b17d53e7e33586889f3b3e847d68f9f058a0b447ce4fad9f420b4c1648f9c9f3f3e7c16591029f433e847d682c1059a3e727d6d15505863eb27d0d11b22160b1c7d05683832a0634962567f8926014402a94f8ace3182c6dd45efa33a17bab32c38d031a05e2b30c1cd0c3217fab2cc0d1183d595608b8a68ac1f19443278cb6abcf19446ed55e5a7d22cfaaedc6510c9e36e2ae4c495045e550e8f3954308f556f648d868aab0b472426255778d761abc3d8555384d609c4aa955738c222e0aa05c4852816376a718c0f71c61554e36486b72aed38b633784a51c59552e3088bdaaa8b544c12a4c7398e6108c64e553fa8c22c6aa84c6510c9e3722a77c60b175152f633784a52979524e32085a2963b10cc20e8b1c8f330f243cc945face255caa2ec66b0bbd50de00c94eea85f04cca6654138266533a8efd21b23be59d28d7c4a7235e50929ddc6c70d6a1eda996c4b71cb53d0e06c87511e854c9e2578e70a5735a5c4c452839eae5174a315263a1da43ec90fd2710e164ae28e7d30923e24f1a8bdc657253545e68f8880aa2df) (q (ReplayFast.packedGroup 6 0x9944a547e580923ba477c8f270fca1c343f48f328fcb012477486e909ea001440087ff0ffa09ac36587e514921d342d88a3e8fcb001413587ff10021ba4365801720aa00a40128de500923c141638ed10fca4d1c80893b71c66385c1b885510292266a456c58511591c7e3fe882c8b0b1c7c2c28098927301cc75d45858dae1614751471f81321e0c27a46d780923a3227ac0490e3e0d2c36b84f51ea11b5e27a89390dad17ce7af87df0be643ca49cc4f51be51b5e7a287eb1ce63d7a04cc0491e4a0d2c79d809900923c941a58f3b09a6200432384790c7a18d413586f3155639acbcb40999e7e1f7c3f58f410be63cda024c939000a38149a68e051d121b5c2ba804912a63d4436c8e571db22c846ff8e231c3d01267028e570dae15d44a9809909d6191c31e87891db60b2c1648df91dea01242cd4e2391fe00ea709c57512a5383e38587811c0f0d942cd4e0589d61b5cb834b2189d6191c95b40498092254410c852c81330264744433d80d24e0a04cc0990dae15d400287fd19d61d3467940998dae15d440087fd01325a6c79e40998dae15d404c833d12a6390c7a8495390021ff4b4d433d800a085a04cc6d70aea001404c82178a9a33aa04cc2170dae15d4739872102f613ac00284690ffa11dc70391cb0fbe23f46798ceb24d214c43d485ab19ae0cf4590929907923814056809912a6383a703c0051ebe16847114217842e24e636b8e90807700eca7842179272381c2a5854d1c26085a721c6e9000a40447104e1380a600143749011000a3b3c71042178a9a152c0029313042e384c00293130b423bd4bc78f509c27384c71187ed1c3d085e00286d709d637f41de86ef277a38842968531042e3a5407a819c9c0f1b5c2ba800519d524e636b8575000a392c67580050a96153472a85a11c0d1b5e36b89390c1213ac2998e730dae3a6449c8049000a1becbc68e471e3a393c2798e751c86391c72989389c9f242c904925f1cb2393c729c7f11df5393e00281651d29391e3f589389c8705947f449399272390c72f8e470fda3bba723ce5f1c8624e43ed87ed1e01390e7398ea69c03018c01881fb012124e67278e6b12721f6c7b74939927238047564e058ffe1c6c1fe87d49c03393c36b87ff0fb6381472386fb1ca61f4c3ea85cf0bee0ff47008ecd1c86399c8e5806d27a9394e72787db0e363b9472786d70fb638147238e019c9e39ac3ed806f2706242c9048e009c8f3c5472991cb11fa49a4723871b25323b62723c7ff0fa61f542e783fd25263b62702c6d7000a1ffc6fe83bd042e4ef436686af0dde11243e983fd0b9e149c7028f151bee3d4476c80352526242c904833309be154470f4e059c0a3b941658e469c9f24e427580050ffe18f43218f111e9e39ac7a68ed51c9e37f435787d3254e1f5276ac4eb0ffe190c31e8ff91daa23fc8e54e9580920ef410a86ab033d397e36b8e98927324e43ed8e949caf20041af95a492731b5c7ad87bd127239ac7b84e019ede3c8c8e58e5e9bfb014c89c4df38fb63d8a49ccf5b0fbe3dba36bc5250dd2001427a872b0e1a24e436b8f5f1e8a1f8487946d78a4a1ba449c8df309ea0014938872b0e1a37f437b950509961cb47008f1d1e223b3479086d704ca4d043c994289c031ba4002872b0dee380499588fd24d24bca700c7fd105a3dba6fec0051e323d247ae8f6b006a1b649a0890b24124c0492f8f672626395a6f9c5290dd2001477e8dfd0e5614943868df30fc2380277ec6e912713be679a87db8d3a1f6a3f2c0050c8e18d427a952b0af915d600286470c6a15dc2d085748af7001432386350fca5dec2bd4ef391720aa2456ce99069709ac374834a8e331ffc38c88ac9dc3017c0fa92729dbf00d47ed4ecb90021ffc26997289cf34da4048400585ba0012739c7ff0ffa5582736c7ff0e361f4a713c053229d17ce3ff85f2800b0bb400245f38e3217cc3e9433d90021ff48798e27067a5a3a369c6d3266939ae3ff87fd077e3e9272ed1252701391e3ff87d30faa173c1e88570800b00141788e988ae315c4949434b90021ffc269834a9bff013c1998de782b24ac2002ce85000a1ffc3fe87f10fce1fb4ab08de69bd7134c5554de78ffe1ff47a68f6d1ede17dc9218f670f0e37fc79f49398ffe22d63fe87b08fbb015ca7d471f89ea3cb2300c78321e50bbe017814f011d00162388477080a0bc40028ef305de3bf43ff84f513021f7477a42ef85de00146f58ecb00c239ac1788ef3057e4bc445b840d0c021f7c77d949f1c8e00c48a2460185e2001477983350c021e2477a460185e200147798ecb057e39ac97888b124120bbc6f5833506663bd4709871f0f7a24e430087dd8f063be238fc02f0d9e53c2002c2f1000a1ff44168f5a800b1f9c00244f590021ff427a46018e2a5e4c78544f5866a5a3a002c2f108ee11c420282ef057e1ffc00284f528fa380227ac4d31002191c23c863d0c6a09ac27a8e671dc2017c0fa871915565e4c3798ecd07b23b7a27ac06109ea1c6472e8f5889eb018426988010ffe09acbc986cb0de613d4bcc87dd0be61ffc31e86430faa180227ace731e2a3d540fa83d9806a4d72002c2f108ee11c420282ef057e13d4bc98f7d0ffe00143ea8e00800b0f64002871e87b31ffc3ea8e78800b0f640fa8005126640c479540058ffe22d445b92ed081a) (ReplayFast.packedGroup 6 0x16b44c949978d861ad426a84d12b6a15dc2bc86610ec9199e00f8ad70cce266c36186bd0f0248643b789f10cda489c345844f096624fc4cb89e1283a2872748ce910a5d3a5626984d122023e6c86190cf006a49e2748c6bd0d6a134c268852d01621caa746c4d309a216e42984e89894a47ba4cdc5a7133539d624293c69ce712149274e6bae5e467c7844e678c9a27c411791d69cbf194c24197829cb31214bc149f78ca627da72bc9191285395631184c09ca75a1c49f4e4f8c3a438a518ca3113c1392e9f8893e9c930b0c83e4ac98ca2193c5644a31802e28c24f8c6530c9e27c2723d1c72775390e25b81cb2259385e71894171c2d38e6269867f039a534cb7e4e338d0237ba711d6f9047538868e48f089c3f198c07b82489c2f1d9ca314dff894e37fa709c49d0491383e33194949c0b10d48544dff88fe5744b244df9906603126fbc485287937ce33f96609bdf1ff4117866523ad378e24295409643486c902868c933716b44cd4abd896248da555ceb31d62475a53fc7a914fd27362538e50938b3e6c161909e934f06944a9c7bd0c0523feafb977891db16a43454145a0021a1a012c65b0b66495200fc8ed0cf2134c00f84d5004a16dc2cd869b11fe0d940a24905a90e265a47fc6c30b6e1a6c35e92190f0123b647686bd0d6a134c268872b0b8602bc29748ed89a613442db852c913318bc122489380822412400c4d309ae3f723edc66f095622623c9c5ad134d199e35a86bd09a6134433346f38972469a34dc67924691a5633c864a8b7b47cc90d457d887a54fa2a8c26704d221e200bc55115ae200400b80298fb63a3c7488aab21b9005e40085bd0b8643442be82370052005c2de84d309a2170c29780ad0336200400f89cd0d424a94810867703e6078c825457d846e00a400b85bd09a613442e1852f015a066c057852d0afa200434a89cd0d7a134c81090c503fe07cc852904b20663ff486a90930db201bc383860f2d091a56868869b21c516f62de8ab7283e26822a8c8010cb21544346868b0cd219bc33584d309ae288c5689661115915462a88ab709a224fc44789751c6e5454061873f289115462be8695127e223c4ba8e370aa2545234ac8010cb25baa333c5b90a5e2924296457d9002134485b86670b7215f2333c8010d2a2b5c32c8e371126223c48c893f0d1618a42aa85b10d1619a4379457d90021a5456b857d0b62266c24886590eb64f1c3a6862911d915f6061866701a215f2333c8030d861ad46f1457d8b62200434a857d046e200c33346f389a6135c346868b27fa18443378abd138a598450e457d89aa13442be8ab68d2b1e4c37984d10d2a1a6c7448e8723ad1e4e26890b68b7b16f43c948019002254c47f84d115ae3a248618e8715571a6434991d692a723fc30486591556254cba54aab91fe1964555893f1bdd2aae2d284d11555200647f85a50cb213444008b2115ae37bc49f8aab911e25d45554def8c123b4a590c5a50f262ada47fc8ff0b4a1344269852d0a5e1af435a872b015e2b5c2d2823710061b0c35a8017004a1e4c3b1810516422ada3c9c65b0f252c8640084d1164237962a790ba964313447e348ff8b4a134433688ff127e223c4ba8953155738dca8a80c30e7e15e455b4a49815e1caa51fc60b15a1254e248888f12ea575c71b48ff8cb21a2447f85ad134123fe2d284d109a614bc05688ad8c222732400c54d0a961c623f2c7a302f6561a3edc69d1d621a4634e86910d2e3acc8eb479389aa1344a6d85770e7e030c38cd37f2a291bce26890c28daf0fd49ce46478d5e1ae43b345f3830230422c2c05d029a023a2bdc05f006607d416680908aeb02dc0a4911688f3123c3a78651101500ee36c803a86970d2c82485db21990d2e2ec85d720a1012647f9558800b0d2c23c85751e6e0124bc980051526161477583bf1e7e1fac3f0857a8b0b1fa43f8857b9e821c3479d45758092015c37a923286970d2c3ed8eb289eb12448ee951488f316941a5c0490af64a2204cc6112ec9012602486d7069613d2024c6d70696134c02480990b4a15d400288010ffe09ac23c88ad1e2e3d4401a854d1c42013c2c28f5d0e2a1b2c3798f5f0be63b6c16580611bfe0ccc71c8291029a023c42b920923961fb472a83bd1de917ce45686d70b0a3d7400280832551161645680990dae17cc76d8005221e1dbc2d285848be722b404c84791e2e153471086d706963d4402480350b4a15d416591211bfe38e223cc0990b4a15d423c89531e2d11e636b834b013216942ba8793009200d404386d7069602642d2853724ba23f445788ad08f21b5c02485f31db61bf403082a707a21f1438c90f28be71b5c1358ecb0de617ca23cc6d7009202642d2857505a6254c77a8e6b0be5012623c8049069602642d285751002191c31e89531e5a1e147078f2e88f3012474680990b4a15d427a87e508f2254c6fc48ad8132169470944798a2a02642d285751ce611e43f589531ebd11e626988010c8e11e431e863504d63d147a686ef0fbe2aac7a747e589ea02642d285750f27254c7a844f589ea3a622c2c35d2e5913d63c48099809202642c284f50f263cac2888df68f270d2c2948dee89eb161404c84f5009200144568f051e56132436c86e90fca44ec7358e491e62472c47e872b0dee1c2c38687111e5e3ccc768872d0f26))) (q (ReplayFast.packedGroup 6 0x553a091c00702453c2e003928a9d8f001c7634f05800e537a780c00729b13bf60039446917b001c45e4efb800e4a820d1c00703451b2e00386ca8057001c0154ef98dfa018416680331df20a9c77d842501213bee36a8fdf10ad3be603086d5059a00cc45888b72462103414284310121379e19d8de690b3017c0f7816b10b238ca77ac06126fa2b5a779c82b01893bbe0a6927a9db7014c81a4ecb85ba408a71cd533264138ce019805f01211cf6100873c9bdf1074b114cd7a26249f41774ad780c25482568c71f1d6505d60ba91d908c209122f6c2310cbe4ee42f6855c954b12942418653147f55a411e4a29885239aa511d23b233e25c24fbc5ad248d26ae2809396920b11cc23283c4915b02dc88b480184ea0c92363c00701ce4172361c00701de4bfa35ad0451f0e07bc80f46938d262e4c2158b8e8d2710c421b8cd48be717cc66b44d5918e5adc40e44d380264bd2014d21b1961007e21e9060800f007c44f898b00521ad43498ad70cda2a9400384d50b625804a2a8ad0803f00a400f86b5000e134ca8d810f0b62167200fc01f14451ad634996dd15ad00a63498ad7154a19b435a85a50d1624f48cc971b0f7a00a4400869315ae28fc3498ecb00531a4c56b866d0d6a1694345893d233200a430c8ad1154a1a4c56b86bd8cda515235acaa5094e1a4c56b801f0052241430486191ca21ad4a5e87c314511ad600384d32db5010613186e10082516234dc47f28951a4647c859789065a9a00fc231000e134c26a86810b32165c56b8691003d165e00384d509a61a042cc85a5005246e471c869b13ee19b4552868b127a46642cb94528d3738cc01486931c7200a435e86b50d8e1f4c41787b1220243fc2cb86c3071610f496a44d18262533a014c4d115ae007c01484d115ae001c34d44d1915a13424d0c8ef1e1113465528edb09a226844d5843713a716b4b8a49a189a25d9476a84a7127a4664a1289a11bde277433e89d293bb4f7c4a449a1929223e475f89dc89a313444d04e738ca239ca775c4371dc93ba64198e2e9dcb194c76986230ccd3b6e32988ad2c322a9276cc4372e265db276ac5ad0d193b4682c893e9d9b11fc76649a7a33a46648c589a728a53b3621484c09d2b121496d46f38cfe1bca34dc5a50d35199e24196f489a33b5441984d1015e001c35e86b50e5643ec876878702ca4372268ce951daa199c0a386bd0d8e1f4caca85cf1066001c26984d121f6430c8678f9b0dfe00d403194fd122621740468439011d3a5676c8ed5028e134c2688ecd1d2a3b442994e958d7a1ad4292872b21c60afc74a4ecd89a6134476685309db33b544194ecd800e1af435a84d309a220cc39590fb2186433c7cd82bf1d993b4676a8667000e134c2688525106643b487d90c3219e3e6c85982d3006a3b4276ac0070b861a6a6eec2cd1bb93a3631a863d0d49199e74686bd0d6a199a768c6ff26a13a3617d8e8c9d9b00d4a814ecb9066438a75dc6531d213a8e33693089d3316b4748c4b12f09399e84e90f90692402a476c66d11d9391e30894d69c0f0514a264add8b4a5baa564c16323f92ade2598e70955756c416182d122b127164e2908a951f0b4c1678fa294ff3f4c842831f21dd292630594c4946319b49ab49698faa57aa34bc6110d111a4e00384d309aa007c34b86930d3a166234bc007003e134c26a8a310d2e25a2518c6791555287607c8576941747c4a3049e1894e10dc9c6499b82623ada379c1310de5265e8bc948692bb15342a58fd08f271294b3a46c394fe2b72333c72b1d19162625184c289af42dcb8790d4802f03e490940078d7a1b0c3c0858909a613544cd89e1000e1af436187810b12135c00b86090ede2b5c2d681470cda1e4cbaf84d109aa198c2bb80c32d721cfc3338a1d14162574464940308b2113c193479389aa13444cb868d127a4664a4387931461287626a84d12d721cfc3c649e1800e1af436187810b12005c3b789a109ae134c26a84d1026a474c2cd85770cfa19e407b8ad70c12278425989f7246d27864f08a29124a40047604a17821e546a003c6bd0d861e042c484d309aa001c4cdc6791c0d165e3e28a8e800f001c2c486bd0d861e0400b876f10562b5c2cb899b21b9165e26b84d309aa04d42cd86690c122b5c564859693e33bcc48945978d1224f48cc9237290e285a003c6c30d7a287433c8ad70b2e19f431787810682005c304876f09a61b1c5248147156e27c4723900d1da6433c49e806923321f4c880870309e224344359487000d391e9488a1c956f1b0c35a849d282e1d9c40e8e470c39292650e867915ae16244cd883321b9287635e86c30f02162426984d51c0d16262db8ad70b62169400b86090d7a1b0c3c092190d1a24f42c4876f143a134c26a92272976285a50ece670ffa2b224c9c48d1e85241626984d11d21199e26a84d10cc604042bb44d789a6135434081430b35005e3b786c30d7a1e0400b9219003e2b5c333866d09ae262c48d8f4b156d135e00f8ad709ae19b441094870f7a4ba44928a288ccf007c56b86c30d6a134c26a84d10cc6464c2d8852f0a5a5ae42bb87210e7e1d9407b8def293619a433e91112572241441094870f7a28a41a585ad21a1005e333801f0d7a1ad426984d10b6214bc2968a4909aa13444cb80170f271d841c7401795ae20ac86e8793002e) (q (ReplayFast.packedGroup 6 0x1ee48f349d980460054150801d028e02cc7ea81031e7642bc4ec8a83096a58ec804902b08565954509502b941e045c5324a8393b2008c00a801d1e763a9c1359087215e3a94136826f04e2101423d81a5047e40ac1d18a4d14ee2a0c50784a52cea502c7cbc8ef0c3e4e424ecc023002a007479d8ea704d6421c8578ea504da09bc13884b71c7611ec11f902b074629dc21b89ba85432a4435b86c908764b043d990df07a202cc21f89d92cde0a8436286b705f60d94874876521ee1e0c87842a1828e0054011834104da426c08382bf2012019c17c82a11f2e22c4904814d21b20bec2b590e90da642fa960c147002a008c1e880b3152210ec21f89d90206009cb6c50df828e005401183d101662a4421d843f13b2040c083822f0d8a1afc3d190df0ffa12747ab91e7096e12d4419963b0f023b9a311c6230989437e548843b1cf93fce3d48ad893b33fcc8fe89d89fc729343d48a6293b31adc36487b31faa276486f8fe301120be47b950df84d63f0400a80270752067c7dd49d993761ea44ec4ff384d63f0435b8015004e1b240cc8fbb007a3f8c1d487b71fa93f8e1368fc304d63f0415f82fb05f23f3c7b986d50dfa0184a1849b3949a26cc0c089e49f5b23c4b774e9d91de5bba741c26d04d63f047e182c11f8939f656c8a798f5229ea2c5c4a31fc502ceb37858b019e034c05992f5018612d490c8e83143e12d4136826f14f247f44f684b31cf929e653c8ac5153a3a74b774a799f5a27b41388ef7087e29e27d6c481094a12f474ec8ef096a3a72741c26d04de28142598a3b1cfb3b8c43a88ee93433eb4262458b81664bd4519858b08762934528847f1cfa3a0c90c8a0713423a76136826f10e93a0e05992f51466162c528843b149a11fc52584a3097a23bc8ce8e8329a637fc52d4e83949625c45034e7d896e12d45038a4b1387045c2f7458bacde09ac0599077007209b48468e831d0a4bd436286bf0d6e1b2413883d1068212d4091858b116248c4141926521561b7c85788150ec9162e99182a30542428c37e8ff32152145c7c340b38822051c136827101661ee420340b3816610442c586bf0d921f4c3de826d04e238ec50381d32582597c525458b816626cc21b8a508167162c98080b304de39f4138826b140211ec74e89c2940339ec18f8e9a9387033c06980c321be270caaa8a010e9e16c486a4e9d9cfa033c06980c3028e09bc13885a5029e3a74988847b138615e453c8a010e9e16b47c989fd0a42009253cc015004e4bca4e1c9ef1386125453c842915394c46117952513dd3a76061814723fa437c4f7952523cd02ce97a858b08224c04059826d04e2101406781470d8a1adc00e80271d3a169473e876521be479c1188e2b03c613dca9352f38cc625b274ec0cf0d8a1adc73e87670eca437c8f385b11d1d02ce06980cf0296052499a81470d8a1adc00a826f003a09c473e847b21be1d9474e8a4701661d3c7c94e9d84d63a7418f8f8320fa0bf42939310a1bf125c24e89e925e610a44f64e9d9f26435417e852721ca1fc486f4e7d8d8a1adc13587fd1cfa1d9418f8e9ca66b08bc74785b113dd4c060a387b88b17162c06789f28f7312d41be458b8f72030ca03822f082209b413880d3004e1b2413593011cfa2acc3319335048e3e0c2308149029e10147fa907d03a6173429d858aa66b09b4138866327ae091c104846108094c061d28a7a8f73030ca0386b70d9247f43dc86c504d6421c18f876521e139267249092a5ff12d41b652f5857e2a42979c9a9019e26ca978c38529e94b16155923ca56f19f427b8df0a5632244b1352a7aa26094a8bcc019001e45e2950c38b087a0f22945c65701a24e3293ec5b5273549e60d6860d220549563b79226a46b04cc9df51f3906243d28eec4a523b3252447c9674a3af16a432797829f4b12e47d251a9ab9e16740d2876f1529467e9ef897ea2f319ec792812d04b5453e16890eca28b183434451398cf216cc35251318c1a3b02311c6230d1144b62538437222f50948ca8666a1a319bcac950b7890a50cc261505d8cca1d84080941aa0b313dcb955049894e3b3281ac30901d204eca415023927a3fe68cc975a9c47120c7114fdf82f6223cb13484f909e05527eec4851e113f6e8ce918a9f4b19ec97d80070ab93e8e2db86a69ee310dc7b7c4851cd53db601982c300c254bc1534f6baa4e20e27b1c7fd0c6a3d8a7b3c0a7013a00aa7b1c7630eca0cec92d4f5f8672479a7aed30725d13ae601a80611d713d6e05d804d000d3d668d38f5588c2091a7a8c65d0cf61274122906329c24bec2ae80bb000d3d3e389920b0e62068a7a6c7310e2a1b2a1ead0db201605347cc416d82da0f541c48883037d39deb138e771c6d3d0633a8f409e8719649c68f4309e93d2627280fd0aed3d1671b95151e87030c39f8e349e8312cc8ce91992a36209c087876f1dcd378e8e48de29e7f1c5c1af86d7056d056e0ad92b0918f014446384e90de22072003c00723513cf600396fe9e77001cb5e4f37800e53da79ac0072d95049600381249e67001cb414f31800e550a797c0072b913cb6003954c9e57001cab84f27800e5a22787c0071e1d3c9600393b49e47001cb1543f3800e0fca790c0072d191db6003876c9e3b001cb034f19800e570278bc0072a0d24d600389349e2b001c9624f11800e) (ReplayFast.packedGroup 6 0x3f124ccc7fd04de09ac059849b067e20344cc80d11ed63f047ea8fbb075229da4ccc9fb29a626627b5c26f04e20344adb8e092e8527a632e90f0933309bc13580b3067e1cfc0a3827113d227b450980d1096638244cc84b508f527a60a384a72b6e27a44ef85ab085617bc33a87b92806043c3b78f6aa1e3186cbb349fb93da27a46ff89faa1d303443e289eaa1cf1de453450df8cf219742db86a49ed709b413792fe820b051c00a8023020604143b087fd003a009c36486790a7600942d9838f0c2a141c2e68f6b0ac5253e1a081470d8a1afc00a826b0f021de4842837f06fa0afc18a9193051e4a7c95590df217a16ac6ef46a3a936197400a80271eae42cc4a786a2a1bf1afc41986c506821e043bc85b721ad43662d69784a0531d8419f4a798b5a397a4ccca69133255445094a2b88fe475a4d1c483098623bc478919d111e08f430f8653145629ccac989a285ab1b1435f929708c209bc135837506e20b5419f816102c629e2810ca3b140a278c5218963147929e635f86b70e5629e456fd0ef21ae1e248734a798d7e1adc395826d04d626ec3bc8a36945b1de44f3435384da09ac84c9085058a439a16ac2d506ea0d4c2d285bb02ca29e45168a3b140a278c72f8a4286a70cec1a986c50d7e4a5c56f4acd959a40a256fc1672756167428a83cf10652b368128787204125e624186570475258e2d38e5e85ab12dc19d873f06a60dc41ba86c50d7e4a5c24f8a79159a2b7c2d285bb02ca43643bc8e450f1a19b44b189fd05aa23e44bc50d9945a28da56fd3bf003a009c0b3859d09ee02b40f34acd84da29a451d8a850ef20a7484c4a998cba4a921a9c37106ea127c230815d02b209bc135833f14f2043c0998353145a278a53cc6c50d6e505c8c98762945b1afc136826b14590d4e39f835314d228ec50987790e4e295695c9486945b40cc4dd435389061afc35b826d04d61cac26189bb11de0d4c5024a11886a46ba2b0c53b004e1b249098679004a15842cc85eb0b99270624886512ee20ea4a054617953229da203c4070c2e28444e049bd886e107c4de4a118d6e005401386c904d6066cab749c195b2101c4f98e7d15bd185e4f9840715b2129c208848309823f3c47887a3111e589c0bd8a79159a3d0c55985bd14a9101e2038a2d13e6436421e8a110822185c24186b70d921ec456c865909ea13049c6873f11e2030c447823b02f62b3452a85bd112a2acc4e0899c9423127ca658a10a1b3104473e848315b23f3c24f84a52996287a516ca2d15332a644f94ac58856107c53a4a9995b2129c32c8e7d281528b620389f3090609b4aa984612a7e532c5088a99158a28b254cc26d080e554c230953f299628444f9826b0cb2120c2618a9928152b1626188ef158a596a857c99111e13f7eac291d494f329e456fc9c92b0d2b36138826b26e52aee21d92c495331e8c4788fdf07952a0609985bb25a527062e089c08fcb0f1c3f283c494b708a447788f1110a223c18b9744880f27cc52d84a70d921afc3e9826d04e22a64208842b0816101c0d28461096e554c5078a81284a466caf14a99959a129c88b4a5b93e6120c138826b094e2a6433388ef11e246644478975284a2b7c27a8fcf2c4e38dc8f1873f0f4605ec0618a81079a38d42498abb01b2296a54cc41f15322a343e19496944f5094513509b8f8a26f283bc65b254940ae09992069c431944242842b1c4247ea804d2032eb13fce71887669f9f56642604fcd9352277ca8789ea9f93521c50c4a11894a12845084fa78cde18447c8c6510d11293623f848114993d16336882694f70c0c3bc83de94cb1944a0549c99392299453d4e138cca384a0a8c15114ea2a1421489bc958b1f1454c4a63958a298c3a68a529e771adc36487b69d4f209c3c2868a9cc70afc705c6bf0d6e1caa562c74f0ea22b12541c65b227129960c089f293b309b400e802704e2078cb3581e69383196c9e949bbaf123e4484a82c3210122d6136826b2116427c16282c321da14a47cd43a3a11642cc1d188b48b47160c2d14991911e25d47a24971896a21d245ac3a52b0d093600a8023020638bc12647b9932255444f3469f8cf216dc34f42a190f24a1a127c4892d9905460a88417082627020a8c9bb083a29da059c147002a007401180b315220a8445a87a30f72054479d81031f8a0bf43f68fce82a3051c1be8a91054227644b880b30f72021c526921904e2283c77b8a0f04e229948158303095e0544127886e92e327643dc8087116a1e8c15080b304d612dc25a9353141e40ac5328fa712e127663dc88b505422a440598147002a009c1358023073202c454181031c1611840cf89d89c173fcc557c22f0ffa12748f34a839f820e947e247b984d62a4413682a105fe22d415f80b307a21ee47e08fc31f8a3dcc36f83a500660a1445188ab115e10349918fc90a264cdc7e647b9828e0a8445a87a3002a007401181031e7629ec00a802302061ee41be87a9045e1afc35b86c904e209ac25a8aaf08563a1483b8123075208fc80f47b9845e1ff43dc48b5a60222d24ecc0150046040c7318106916b276405981470d6e005413786c9004622d40818e0b1c124e2245ac26d054209c420386b70d9222d411786b7002a09bc00e827100463cbc23d849d258d27660a38015004602cc7ea81031d4e3a944ec87b9893a)))) (q (q (ReplayFast.packedGroup 6 0x16d49bb47a187261e824b4c49d23ca1d8408080cb26264e2a4b3c5ad1153408c9fe4863893a539ca3147b187f60db21b0ce550d110d4e3fe96c2863b0d044de41e183c20c6435f86c912d2439a0f0c26d213e127c23086bf0d6e007401386c904e209ac2428a6d097212d43ea91010f6243fc73e9553079a10440bd84c111e2223cb1389f30326078482983e315110c6618c90fb016620b218dc65f004a0f3ca8f43198d8a1afc94b40b38d8a1afc94b80b3057e382c1a940b3936e43ec16a83191f2a05847e9816521ae0d840ae9007016e09ac84280391426287c18e8e9f0166200c24f8a4d0e96203487b8863063622145138795073e22a44b387aa90c700e4431474b84d629fc51982fd15bd0e9636286b704d61d9c53f8a5286c31b1435b8a66863343ec1359085143e26dc16a8a130166118436286b7002a008c161874b136e43ec16a80c323fa0d845288319091a27b21b0c0c323fa26dc509826b210a43ec16a83610586293418e8e9f093e0e921b0c26b210a00cc50982c321f6287c4db82d501661b1435b900702be056486b8fd306c202e4533c5430a9e1d9c8774361936e401c0ac91fd06c20c7446890fb05aa3a7c24f835114d20e961d289e5110902e618b80b910c7218c93243a584d642140198a13058643ec50f831d11a226dc16a849f08c2117422884c311ea21341d2900706a20d840ac8a4b1fa60c7c513878b114622bc5a443a584d6421416190fb143e26dc05986c50d6e005401183a50e973f4c0b190d70e961d9c08590ef0cca526c40e8f69217a152c75c474b82c600cc1618a1f0a861d2c75c90bd15be142499990ca874b43ec1359085074a287e36d86df143e43ba526c317068628cc1b98a4a874b09ac8428033058643ec1d28a2785060a14877839f143f203487b43a5915610348db4319863a23444db90fb05aa3a7c1359085093e118436286b714a20c64406876721ee1b7c1d290ad144e28ec1b982f914d23e541818033110a0e7c50f85bf21ad289e35f82bf20660d4a50fc26b210a28ec142837305f222ac5348f95081a16141a8474b8a8605842b98f95217a0b0c75c4319936e43ec16a8a51063a3a7c1359085142602cc24f90ef14fe1d2c3a8831902c605844428adf1f2a0b0c75c8a3b217a0bec28490ad21960f4c98d431d936e43ec16a849f08c223bc18e84c315410e96138826b08220e941e38a76863b09ac84289b70d8a1adc50f8a51091a0c744f68ff321dd287e4db86c50d6e09c413589e5098a120452691fd293638c420883c702c63da43b38a5321ae42f42a590ee94271b1435f826d252e42624f2c48109062792507c61b150127ee3708eb893d7195c9c649e7936e1b1435b8e16937b1b1435f87792bd126de059899c929f46cca44414b8e7e20cca3140b38166052c6fc424da89e23ba0a5c14b093a26f42d6824c8297253c90c814a934709bc1359028829727cc55089b702962a944f5414b954226dc137826b01860344067814b141e28620a5c483094a19bc72f84c30296557a4a7c9b7129e268c53489ed1426194c33790d10b5a21424d1c94f136e279c25189b7129e02cc0a389e713f6277c329826f04d656dc4d188951432030c507ca07093640a24fdc1472c76045c419900c93cf279c53c8a0c93d7277c4f4c5ad13dd253e4f489eb046226dc3fe89fb093e129c8f38a9d0936253a4fdc5ad0ca627bc86c8a6893df194cb9149eb81661b1435f8781145a20cc87d49e9828e26f4717837c937b02cc41949b781662b4a126d1fd028e1b1435b824d253e539c3b349b39cfe38ac1a48ea0935b120cbb8424da8c609324d4c64f133311fc4fb494f93da2944a63866d111e24fc7a545a3894e56da147c4891c510416138826b26cd02ce5508105155e02cc14784b9004e007425a81e10d921afc3ea89bd093e131447791990b46229c513965d2a1e2a32453c61526dd1a8e27b8f5c8b4726b484d8f12851f02cc5508105155e0a3c2d184b7137a2a8436481050d7e2abc25b87d50cf61e8c24f86a3098a253c40688ef11e6299c8cc884b0f8a208c30087f48b472a840598105155e127c4cc8437098a23bc8cc85a30f7a3c4ca368a0c8b472a840598105155e127c4cc8437098a23cc44584bb0d8a1afc3c0828f093a08bc32e87fd0d6e09b4364827104d6229c20581a513b2168c30487b7239a0f122d1c4c511de46648ce8677034a051cb1d95e3141a1de477385a31f9216ac8b54999936e55444d648a7820a0a3c4538f3b051f04140a3828e8f731854bb340b3820a2abc0a387b9016612e4147c28f06f902ce08287b913322abc25d828f016526660828aaf096a2a8408294a3158a2abc24f899908fe287c54486750f8a52624ccca75141e19d43e291b328a525c61e084468f731adc36487b892d312d44b48a848f73528c3db4151892e4fd2082c10513d21ee40a889ed135227bc75f8e350ec223bc059919913d505463dc89e921be0414137826b12e2054424d833f0ec22aca0a8c027002a0664059844702a23f1480f80cf136525c65598497002a009c138826b1c6a20340cd83cc8f7327a486f8147020a1ff44cc84970f7203442d585b71f951ee6136826f13da26a475f84a711de46644f593f513be25c43dc49eb93d63f34b1f921913cd266635f8015004e1b240cc8999088e1f540a890b121d2) (q (ReplayFast.packedGroup 6 0x42c41718a1f211237ec7eb857520a207dc27992771c6515d6136803d00aa05c489583fb056a0d047888575201537ee54490e1007a15ac484cf6922111be628290db00ae1be489890b08df3141c86542f38fd6438203ec6fd00663fa201ec6f9219a00f485882f300fa43ac81685211f320b4c03189088df3141c179457fa1b6015e3c390f8807b01f4875803d0df61be4866403d85e640b47558ead0afe427417185211f3200f4018908900ae1bd480b8e9f143e404414a90cd00f601fc7eb832b2016414479f814903de441a01ec2f30afe427417185211f3201f4875803d255243e4544c519227d00f603e90eb05a240b401e82f300f6020c80590cd1dde450a2bfc07d21d640b42bf9089058a3f9c7cc8061151201447eb914b21fa37ec45188ab081a0bbc8db90db20163b0c874514b951201447eb857f211201f487582c51fce3e6403082f3229601f4875902d007a215c9188931050645ae18a905ba1e64c148804a898afe422403e90eb058a3f9c7cc8061205a00f41798ea920b63f5c2838519219a436c8978eef15120bba8a5c2ef2285416e2bf908900fa43ac1628fe71f320184179902d20b643f46fd88a3115622bc20682a515ae0d040a3944121e61e248a1c51921b5416e03e90eb058a40b401e82f30de213a42b5850721b643347f4d1151dde402a7f3c52105e515fe02b82ed1d9e43cc179807d0afe43aa591c78921b515fe880878921b61a7441942f380fa43ac870905b21623fa403e90eb1fce433482d90b10df243841798f99205a00c475486d505a2450c84e80610afe2c8c42b8855034a48c4457821d050a0a9c1cc83d1088d450e03e90eb1fce433482d90b101060b8c95490f90a0a44fe3c390da8df31bf437c909d21f2020c898c2e32551416e03e90cb21d53f9e81682f31f3201f487580631fce42c41698909921238027f3c07d21d640b487082f31f323f9c7f4d08900ae452c8844fe78822018c37d84eb03fa00c475486d505a2024442b8855246249a414294fd09e60e641a58b23213a0b8c1fd844485e7438403e90eb205a012c17990890daa142c86686fb0fe242c417c8fe91216243c489887d24624bb445c8fe720a2083c9c3844b213a0f4416293229fcf00f4131816b00da07cc2ec937b1fce0f4405a844b088a02b41cc8287030a0c54063823702063f5a7f4c07d21d61bec02584f320a23fa40ae833d20150bce03e90eb21c2416c1799108a24b4a6484e51098fd643f203ec51f00f9441e88390f880fb01f4042c5231f3101f6870807d205a00c40fe80850a36402c04383d522723fce02e808d10aa49a494c9107213a4c5c87c4085a05a43840fe803100fa402c02e8087010a4144040807f219a427428d83d52539021681690e103fa00c403e81a5010e438472e850901093976805805d010e020c28d90cd06962b4e1ea936c928b021c870900b2efa3f5c0a485090c060d2c57c851b02cd01f68168945001e01e4038807d00f641447cc90cd213a07bc0188e5d21120bc482a96310a3e43847f9910924ee4a4a4a2c9451d5644c48448509219a2b4c84e8057205a148c7cc803103fa0bc482a9631224a44260308eab266e0234858814722122932898d131268e427289cc509219944c612b8fd58a36436a72ec5231f320b0c019807900fa4144866950d128b147c8704257a22a43ac2918f99058600cc03086e71d5a142428f90cd21c254348288e5d205a01540b88fd50b9e15c494993af07a2244c0f6922310ba095c1778fd7128a13a4b63819a9fab445487585231f320b0c0198509219a147c870950d20a23974816817100c23aac756913110aa0bbc0488fd703da3f544a292bd03ce12dc8f35131a22a43ac28491179d86433272ed11521d6148c7cc82c321c2018472e5115a22a3f5c05d815924961e248795115821e3aa488a8f99029e3bd63c38ef4a22b0574025878721f20d9429090e1222a254482d511581620dfa886c2f921621fc429090e0a1ef1fb487e50e98b0e433286fc595201543661698f988c034f4487c90b1059e422470e8600a1971fc4870480fa1c20afc7558ead0fe21fac88090b121fa0bcc84482c5213a203c39090cb20164f4487c90c1219a14b49a181651216450c9049231062a4e94552902d07324a52865c15d06ba0dfa84dc15d213342643f887eb216243f4179838121120c5481b509985f2416e3f890b0a053335c6ee8fd7200f3d6c8164ff380f201f41a54fd583fa07dc8168f5b20a13f3624e970a9eab096c12c862f1ea90fb601a83ec9f93004c00781e687bb05ac1ee81f1037d3eee24796f69f2f1294b3a8f972ec53dae30692369ebb538c90291309ea3129c336957c9e933c9c76b4f3d8906493a79dc42b06c13c5e24188ef11e24674447918b03e608ea770c76f13793b6e33897529d97198c7a44a2988fe28a274fc0051d9539f60028eda9cab08c4aee4e2785a63b8270bc4172ed12b4e002913e85c3001417049a38936268a49cc04712712b165578f509567082c7134aa58dc25dda1d4c3a92efd2a36002905a8647121c1914a8980c24df21f8c4a907e1115e22b9680950b08c4a064a778912586a53ac4a3295911d624a8f3c871b11d41c643ad890e0eb2536c35d2c95299e21293e0949b00148864a27891e568250fc00522290a2e220828a942709c478b49bd8a76) (ReplayFast.packedGroup 6 0x4d5484441f5859a296205ac07d1f3201e481681fb03de42c47fe905080fb4d1c03e900a810b14ac870407d807a43047558a8d21121b8403c902d0a2e433492f88fd24d24d0c9e890f880f31c441368eab1d5a01f42e780791f3214ac03a91c1008e145c87094eb096a0d2c0b8820912724444200802b117a469c187863b08f6030411f925080f30af486d803d21823aac0438035010a414402f8079211244ec73e9313216201ec87e81f507aa1b7404688572412137c2a5854d21e637a47eb4079810a414415e90db010e1c447558ead016a42c49a38079056e0fd41f7837926ea0dfa05ac03d21821b8401a82cd016a15ec87e8857241248c4aac916b24c9021615e90db0e2209b475581711ffa01fcaba90b11cfa0d0412e908905ba433428990e10402021401e90c1006a01740a68cd701223f5c42a804d10ce238c01542dd9d5601fc73e90891ffa42c4388957504ba05c401e90c1057a436c01a808704da13ac0318cd720523f5c1ea804d011e14bc42b820d16b10af603e8711007a43042948f990a4a143c87090cd0696018c7fe9575216209749b290fd0dca1caa05ac57b059a229203ec07d016a0af42948f98857b3ff4828816f120624bc29290e103ee184c3418833220105be01e90c12e9e4cac87e40b5807a430403e913b2112436c05a94eb221e016c86684ef12164824aac90f30dc6540205ad0db00f30d7c87c878500f101f603e8f9921623aac05a90cd0a26143c041910f21c239f412e9089268e00f4860939f21fa3e6486d900b07aa01748a3952910ae0c54904955920b502d601e90c100fa3e6401a90b10e2213ac03180b52eaa53acaba82b720164144a6481f515a61494111860317722e1408b85b915f102d69a390b100fa3e6412e816f016909767558ead059a422402990552c620d6c1db91d082df01f47cc8063216200f4860852521c213bc48589132412217499594f321fa4c4c84440b59f32018c01e90c1006a0f549b4808e80fb09b403a804729d60d0403e81711272145c01581470252433405a900b00d24d64277407d9d562a3484490510a52145c86d90cd00da01f2042d347201501f601e90c109de242c904955900f3251c879403d807a43ac03c808480e70bf47cc403d80fa433403c8f99007a05bc844825d057a243443582df201601a41708073041224e480a81471fae02dc08e824b2222488c2e783d105ba4274162857085bb01e47cc851d05ba436a170c0791f32147403e82df05c2404c84e42e180fa01e47cc852121c20d2c82882bd122622e412e816f2112433401e82c5206215c43f590b107a243f410a83c108910b7e0b7908900f23e6428e90db222a427416ed3d100ad0af612e80791f321484870807d219a1bec01e84f3067a4144805815d1271097603c910d1f3105be03c8f99007a05bc87e8f69293e0f0c9899193016206720b7c0791f321484179407d80f2142c7cc407980fa43ac89c803d00fa43ac03c9089227642c4755805504ba4144170909d058e0184132851f21c20804135817b1d52132c15e900b1eb6001c7eb80b5005e4a3441e873d275e215c42a85d110c222bc99183d707a605bc944851b0a86436c0a780db01ba1234181845e857b01e4844807d21d63aac01e805504ba4144170909d0e0e44ec85882c72efa146c7eb90db005e3bba12ec03d00fa43ac28f90e100f2422489d90b10402021c75581a5044609748668961213a39f403d894484bb01f428490ea84af1fbc87e407980fa43ac89c803300fa43ac28f90e1010e01e416182cd213a42c49a38ffd2016146c82883d503ee39747f9407980fa43ac28f90e100c613ac019807920a20d2c0fb8e7880f301e484e807d21d6147c8708033010e3ff403f90b10402146c9a3900b07aa3fca03cc07d21d63f54019807d21d6147c870950d0e0e4144777900b00f2095a03ec03d00fa3da487e825d0a320bca12ec07d21b60b8c944908880fb01f484e82df219a021c01e84e305ba436c171908904ba0af403d807f2162402c1ea9051067a49dca9142e380fa427416f90cd0df60b440198eef201601ec12e42dd807a14642b5856921c23f5c87982dd21120b4499881ed03ee1bd482842dd8ace15ac28c84e300fa4274043803d00aa097415e801b00fe088c4b6819a80fb00f437e82cb05ba0bb442b8855246249a403e82e30a3214142b5856921c243347eb90f309e60a0c8288ab321110b8e03e84e305ba00f42ba82e3211115d686d807d05da21544578b490682215c91882cb010e00cc4989115062a1e24879857302ce0df203ec2cb007a3da487e87eb21c2141c28c9289219a436c03e908885db01841658087007a0bb4844803315ae02440f685750a3243840fb905112121bd60b880550ad6159c4b692508aeb436c88a83d485db0b7401e86f505c70bb46fe42dd859600f48588ef921120b8c16e8fd70666527c87b42e3807a215445790310fda414487e81711ed2527c8c987dc85bb00bc03082ef266e0b7216fc0830df10b7686d851921c10af616f8dfc84bb00f402a8eab04ba0b4c16890b1143e422212ec6f9219a1bec136803d1d560b8c87c871706be4aa489882dd216242243f8803321c2146486d8eef201615d40a3814f1fae3d6c12e82bd256515d601994e885c71be486686fb010e1c8401e80551d562a2487085350fe2))) (q (ReplayFast.packedGroup 6 0x3e6401a807d21b6017c858801110ae482492e8edf264a150c8798fd722020cec3b4880d21ed0046024803d007601f429890db1f3243ac008807300ad0046024803d007601f429885371f32017c85890c121d6389c82885f5006a004486d85852016024417781ed03f63f5c4ec900680bf00ec7cc8049007a01f4298805f21b64304875878721f2020c024803d007601f429890c11f3200d4008808f0b2a0f5203ec03b1f3200f4860804921d601f4041c08510ad01f601d8f9900220124875803d218201f4286858709ee13ec870900b00ba1384939902d03da07dc987905080fb00ec7cc804921d643340319383121600ec7cc804921d600f404290c080f322642ae407380ba437a01dc04921d600ec8798b2300220124875803d2182149c0b2909921c100ee70e9089007643e49e8909d00e60124875807921fa1fac8708515040101e6398803d218200443759101101a47e43b183150a86377a01dc04921d600f48608e1d211200443c390db2202149c28890e1219a1fac84d90fd201620349a180791215004602490eb007a00ec879807d21f200447cc878721b6149c40740118106427415f804921d63aac75682d305a242c400890888107012404190ea80fb0124875807d213a020e16582c51f323874844407d857e01248758eab1d5a01f400893d121120b447cc403b807a0124875803b213a0b2c7cc880f0a4e2c8a01dc03d009243ac01d908905a23e6440793d10a4e15fa01dc2bf009243ac01d92a90f0643e203ec04921d642c430090d880770afc02490eb007a43047558ead0032003c03d80750106402c7cc90cd05a642c480b80b506660cac7eb8f3f00fa00ea05ad01705220a541d986af0d6248a415b83130dad004637783351d9e0a4c008800f07720ecc4c192290d720c4c36b82b4811b20347014085a4121b4a02fc06100be42749c7905080f3482491891371bda150c18a876a80e700f4860890b24123842024c079213a01cc84480491f3200f48608e1111fa49a428b820080fb152487c407380923e64042807d205a44ec039407d80923e6403e80491f32145c8668079213a00f486092991216482426e854b0a9a43cc17b8fd680e742c4039931304ad01ce024807280fb14a486d404980fa42c403c909d007a4304024808d016a40b40a790890dd20bd4938414f80c21b841618e38816b0234024807d216201e484e913b21120bec0a780b50a8a43ca0a7c2fb26bd02d6161803d21821b84030803521fa4cac1ec9037120e07b40fb831f108e41447eb828502e201349d1408d809201f48588079213a018401e90c1016a43cc046814f22761adc372908921fa0b0c99583d9206e23f40fb831f115e41447eb8f5b02dd053e87c80b521e61cb401e90c10db201e484e8701009201f48588061006a09942648ea9011a44ec84482c3029e43f499583d9206e23f448381f7115e252c42382a5054e1e541428347100e237c978414f80fa42c404682fb26721aec395408d80f24274024803d218202d487986d9205a4c8447e926900c238e416190892efa3f5c01a81fd120e217404681492016053c10490da816b012403e90b100f24274030803d218200d405a82bf0586422489d978b066a40b41df81fd21fa472c483885d1522023205ac04900fa42c403c909d00c200f486080b5211244ec8168e390dba43f41df978a816b01e484e90f900fa42c401e90c1006a1b8417d80b521b607d47eb911f2016161c0af90cd07020c54820926483eb0cec88c40b5809201e484e8061007a43043708e39205a01f485882fb0e0200d466b91211fae402c19d8159016a54c41bd404980fa42c403c909d00c200f4860803521c207d484482c305f6149486d8cd71fae08fc87c91212016056428990cd1bb201241a090f306760dea11fd0e100fa42c403c909d03ea422429290db05f600f4860854521e65564289911711f907d68708513219a01f4858913b205a0bd43748079213a00f4860852521b649c487c929912161e14904872b21e644048e586bb24b243f203ec079213a00f4860803500fa22dc2068911266e4384289820080fb01e484e803d218200d403e88fd120e217499b90e10a26445a03ec079213a0184163803d218208fc0fa90cd02de01f4844851321c24cac87e825d205a38e426e86d90a8643cc19a936a84bb0bc4989423f83ea433403e9089007a43042c390db05e25df47eb854d007613748798881205907d603e908904d601e484e82c700c200f486080351266483c991905106820f440fa891310ba4cdc7008091011e438481681ed028e014c0b8823f1e2a35e211fc0870a4a0f520fac079224901f603e8857241207d2104c58704034a6486641f5807a3844860416fa13a43e47339126816b00f486091370a8601e484e8061006a335caac8fd721e601349b58de721f24484805407d80f24274030803d2182377481682c7082200d404393370af6024404790e120a207b40b88513219a149486d83d5205200544ec8b590b9e242c949407985ce00f48608079205a01f47cc81f521124d1c805805d016a377485840b583ea422405a807d1f3201e48168ffd02de5d3c828890321fa05ac43f8e1a83eb07d403e8f99268e5df480581491fad07d605a807d1f3200f48608079205a00fc3889347201601740468857241248c40b790b103ea) (q (ReplayFast.packedGroup 6 0x44dc1498f8880bb150c136826b044e41d47fb803300ba023c42b9209226e423c149c7850f0e15cc16a4227844e3fd489080032675089e2a1803313f644847fd85730a1240143c49002817309b4135907d1f1a3ffc8498ad700ce1c041a4911c804f06640b7801d02b220b43fe853b0b6a02d40a380b923ce20441c780270d924adc2e692910ac502e62a1883904da09ac73f8e7b1d1e378456b8857241244dc7438a250a121e2474b401d95421afc362801d252e11bc416816f0332198493e85b50ffa1584419401d82de0b9c1b9882d0332198493e880d10220a4c3fe8543016a048c55791e713ca08c46f082b7003a3834113816f028e09b413584c31c123a9473f8e7b11de1b7c05c8885073e0a14455840d15ad0b9e416816f03320a4c2da80b526b50a4e07c89a2847f16d407b95d283330664416419b8c9e066c4f282b70b4e5e0c50391df13bd066e17389ec8333048c0cd8199016a09b411f8fcd155e127c1498a3b06f228cc1789219096a281451c87930cea23bc8ce91992bc620941f1909685271afc3628aaf252e12740b786b704da1b241358023106616ec831831b2936056499c859d0a260bfa11fc123033606640b786c50d7e08fc90c878105260a5417782f313da29a454e899314a10bce4f2965685df008c00a810b11de466417982ef1d4629aa179cea314950a4e09985bb05250bbe478888f0d8a1afc3c0826b243628b453f423f8246066c0b7823f06e628ec51e8a3313c609c625391de847f048c0cd8833047e09c418c42e794a2264c5344271a1ce2794173423f8d8a1afc3c080230246066c00a810b0ffa06640b785bb047e479c23e827105ce435c7e9854f07490b9e8738a2d094e130c15e88ef11e2466444782e72436522450c42e7a912281a138c16f0b761b1435f87810246066405a827104da09ac86a8f9321de420c84b912f00c2432466b878721760b5628490e484e3008c00a810b1fa108fe0b785bb1d363a3c3c28ea0833706640b786c50d7e09b4137827104d60b541b8837506a6126c51b833f02b21e044d9419982de1b1435b826f04e21d8c3b387fd05aa0dc41ba8353047e28dc51d89e30462128c2418a05098623bc082d199291102d60b786c50d7e1adc05a81050ec61d9ca0b837106ea1e04177410582de05840ae81650246051c36286bf04da041431f9267269e39fc7158e090a46019c05b8e970dfa1e041a092f6820b02d40b7816102ba059436286bf0d6e04142858f6324b619849d58765252e3d7a082c6c50d7e16743dd92970c7a19e49d691e6816b05bc0b0815d02ca02d49cd85790a16474a05ac16f02c205740b2826f04d602d423388390a160cfc6398e091402294a05ac16f02c2048c1378271020a0b541ba8353016a396c51d8407204104160b781610d8a1afc00a8027105a1ff48fe82e723ce4a5c17782f9015606640cd810485df05bc0ae816502460bbc1899020833305bc0b091fd02ca005401382fd01560662173c16f02c247f40b281230d8a1afc24b82e705e20dcc17e80ab0f02005401381998332272456642f1947a1d4451942e782de048c0b0815d02ca051c36286bf04da3f4484b9005016e4cec3a5878106e628f451980d913c5048e179816f05e205740b282bf04da09ac09186370c7e119c3248e3f07fe167c17b881d26be3a5a091c2bf05ce05bc17882f302c21afc35b86c904e20bd41bc82f70ffa47f419c81231026204493e872b04da09ac74194af086a0a8a19ec4d712ba379219cc16f02ba059436286bf252e20cc189c59d0a2a4b4a17bc82d05cd0bd60b7826f04e20b541a9882c85e70b9c0b782f102ba059415f86c50d7e20cc41687fd0cba0f3c10c844d0a2a125c41c859d252e479a178c26d04d6398c4dd42ef82de486472d82d506f10bb6af8915722460b0c7d742e7857e09b41358e0b21160b8e87682c5213d0b8690c837885bf0b048ac42dda2ea455c1629122857b292c8ef8a6a856f128c2528a0c854729444f680d915390a5636286bf0d6e1b245548a61157e29cc88589fc852748d400e80270b3a283c54085f5240d0a4624794610ea64ffa141caab2b62444c165914884bb1a049a74257898a47241d6423f845e12648f3407da332467433a807d04a508262d6978084031f1400841fb8f8600420fbc1a52cd905be0b789b715b105be4db882d02dd07863a686550383129c85b416f82de26744db81c103c2101c4f6941f15062a720f0c0c50b5a437445a81e114760dbc0fb90e721f507de36286bf0f01078686e88b504d6422c7598eb104da427c35f86b70d9209c44f9831d03c2479c19b8f3706723f6430b90f505060e8c4e088a30822128445784c5054623d437e8701283107d636286b70ec643d43a68a3d063a0dbc53541c1936e05bc1178499063a0784397416f936e0df40b781c106820054137801d004607d43a781f703c23acc79741f78d6e1b243d98fe321fd07d635b86c50eca43d20e0c9b7105905be1be89b7133a05bc20381c082df05bc0e0ca51274e27b20b7c9f3274e297c2d68e5f2432281a0a7c42b1bed02d6137826b09320cfa042c651216d020ea2691950b2d01f6a1d8f1280e71854973405f8f86509430781c080af0a3409240498fc2004201ec54d226e4c5449b403b82d6019441b403580ca02dc41f4011807a430402490eb0076) (ReplayFast.packedGroup 6 0x51822adc0c301de038c07a855b05de48d22adc4c9099a28242ad8a1a8d7f0b5431d86bf0d97193c55a433d848e118422d82591eb2072419e82ee88b704b422d45d1a99e1b1422dc12700550b562f182d50c7619ac56d8ebd14fa122c5518651099e13342ea845b249d13ce25c826d04b10b562f185d109e612b425882d48d93526c8fe94e10d910b565458a2105aa29ba364c0eb0bad178e2f189ca8d8b04b4a64462d899e133411585d48c0319ac26784cb28ba18b4900845b294106e625b81b888ab133c26686890d8a24f422a88e48bc7178c0d781ad0c02069450a8a87096e3ef2363c651201247ea362c4cf099a0d8422d85d48aab1a1c72b85548bc7178c55146b78f861ada2f1c63b0cd6132c26785e1240225042f186888c770da456a433d8c760cf2361c49d0cca231c70980551ed213a43768fcc8c93192422d85d08d7f08ac324462d899e132c31646b788621fda352c65f25c9192626784cb099a19c43e1892a8c7f176c789434789324644074824501f60d1a316c4671251184e3d4842b0caa37da047c3d1011d17a647c841f0989175e0c582f08aff1d54261457b92ea39d22b8c61500e61a9c26fc65d10590da62bd84df0b8604cc2b8861509ee0da22b8caa3094e137c91a81a5159e19c4a12892d0ae1137e2db84df0afe175c2f486130cba5d9a309ca2f2772280a2f4c57b0bae15fc26f85e90bae2a643094617886e4a2a309caa30bae15fc3099077158d184e06886572af2223c47889e10b2e276ca008a9a8c03129c2e845e9932a2a644d245d79546182430a84a70ba22b3a047c7d7011d174626784cb0ba115fe55184cf099615fc3048615094e2b3c2e8c7c3284a19c4b3c45878e4e022c13982da8b0b107c936457f900650fa2add4610ea625ec48c855a8af7137c51045758cf6197c3524571899e132c3e185e88a0b10dc33344df89be1974282456985361c9c04582d88acf08ac26784cd0c5a228412945638a22043c12a93fb113e1ef44c5968b0b6e158627b931d2c01152632a85458e9a42da294c5db292d137e26f882d1f45147632d92208a3702b40b345178e9a5452288c4f72351143e24284a51bb51416bb384df8c12185430d84df13a213ce33984cf09961f0c27985de89bf185456786090ce6137c279d201130e5d6a270cf4111dd137e26784cb035a178226ec08b085a081a23ac3e31ed90a86253830309020a82163d1751f660b1c8ac446fa5c21a4a234c3d9240a0a3a233c4cd099e231222fc5b324ad11263ab819888331e3c4af9486881b107c21284191781101e32e881c867b0ce482b80c0803b0cf400e440183160ce21ffc67b05e615721f9c65127e651321f7c84d117e21cc393808b29aa10e4a10831f05b50f8625384852eca194426087e90fde4fbcb8d40078d0214ec331826f02ea11c4234855d000e09120bac22f02ea192a1ecc64f11d90f5e24e8f1e87ab176c2eb906687a7126412343c388d647aa1dcc8f7123623bc8cc84a70cda19447538084876f19e42d99392875b01bc4f89298874b16b4a6143a3a0ce41ac2eb906882af055cb044015802a3d221c7c0151eb50dee00a917886b700547b3434b802a3d321a4c0151e9d0d1e00a8fa486730054361431d802a1b1a003c015000d0c6e00a84748633005479a4313802a3cca17cc0151e590bde00a8f2a85eb00546f542f3802a3c9a178c0151e1d0bbe00a8f2485cf005479142d5802a0fca15ec0151e410ade00a876c854b005478e42a3802a3c6214ac01515090a4e00a893484df005478a426d802a3c42135c0151e09090e00a8f00844f005477e41f5802a3b1a0d1c0151275066e00a81a283330054365402b802a00aa0b7c06b2651048e99f8818817309041218461016b18bc2ae40b388fe5c5a047c7c900210186308924e805f12ec7984027892a38c2011c3032aad00764ae8fc6802b0074091826d04de09ac00a8a83004638bc013802f1476290c1bc8a3313c6279432992192116129c50284c311de296c8ce919910ea0f8425a8a38805f007400a816f0b6a048c36286bf04da09ac1b9909f2116437401780b300c2023c87a40b3815e05ba030c543028e059c7cd857313f6430a017c01d02de00542da802321ba3abc135908b04da427c3308123028e043c0ae81591f3649f47ec925b005e42cc17d8ef521d900be136909f1f360184017826b2116104417f80b321fe49fc89940b39d621ff440a91e7016644bc28490ce8047007400a816f0b6a008c1ba83730d6e1b143b290f521ba1afc047c7852bd1008e00e81230045017607b86630d0204cc7ac4023948e05bc36286b7063a28dc1b88765273228ca00ac01d024605bc36286b7002a1d8c87a8a6306ea07d4523401584da007484f8eb31d62048c0b7802700ba479c24f80b3281e005409984b9201a439c5168349057a0dd451b4015804e05bc00a8375204100567598eb123ce02cc013826b21161b1435f86b7002a1b240118767021643d49058fd90c9a1974151831f0f0a29844f29783140d017600e802704d6422c091816f0d8a1adc00a802308c2126c72d8767021643d47ec82f1063e0dcc529819b0a9e0a542dd90dc804f12744f3401d905a06640b785b50a8602d409181470d8a1afc136826b003a056401392970b3a02cc05c805d1f063e147ba870100ce0d2415288b12412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d62169c2d31f550cc6195833108f5251e3e2979a928b1f146d048518cde214486849358e9a1d3c697480f98d63a6461a45878ea229d216acdd305aa2d4c45a8dbb101e2f942c38bb924322e147a08e9c8b0f203c5f28a2324762e14478899116de464c2c3480f901e2e14494c4a50a91203e4aa8ba9101e2ee41a3941f16dd203e4aa8ba90ad62dbc24c83ff06db08045e942d5916a36ec1b682d5126a203c253967509af135c477480fadde24a447742d59b760db416a9219094e12145a984c311e225d44779199233a203c9e38d2f19663e5ca8d94871e260694087876f0f7a54e41c0480f890a203c4aa8da11bde32ca407cd1d1bde320a1b6c8b51b760db48c9880f18c9138e27188da92771ffc91f436d9b7624d416a836d16a524e621b928b1899185e659861718090db62538309090a130c47788f5233a466445f81e1196637bca4384372a3636843b7810f096a0dbc1b685698ad233b249ad21905a90d1e32f83469027138426142d585aa0df22c3c5b3126a161c41685748b0f128c2428c252ec6187c40a42d5916a161c6dd82d52326204c61a4937905a4b9216acdbb0b0e22d416a8935a15e48ea16ac5872326319201dc2d5007500d616a803492670b5473b404185aa0102498c2d52c8d003616a800c908b0b5442248e785aa239a474c2d511d124be16a894c8d5b0b54356484385aa210a41dc2d51075249e08781a52799161e6dd88b506fa161c4978931094a128c64645878cb22d4c493941f2476547425188f111ea3614a0590b7086e223c45f84930f461cfc9c69627018605eca7c8ced0b0e4e2a497c92f1263121426188f112ea4f1c6e2492f8946128461a8d51125b12641ff492b9ac2288c65949299e82320a26bcf411971007600e84d6924f507c6b04919a82a359a486d1e12a35242633d94c1056e001c27d87ba920f20b454149038cb24a6a312c975234649ac312832291fb1214328971691f712a497848e584da5aa2471c5412c65237e2518303270a3b8a465ce991ab122f633684a700c122de1008dac916b37445f5882b114b184472748a189161d6a44cc2011b5d220674c8c8c90af19447258fa690ab18443288454829f1ea40a7483fa2ae4c64891483da3aa472477143ff8cbe418c122804d017712dc1ff80bb25f502d6b0891c7280e064c31880e905de02d4235817905e120de07485d68f3719848f2853b0ec2192c3cd88fb27361bc491980130b991f96249828907161f9240ac4a7232e4c2206ec03701b9204e25384371e85203e4c88fac900f277476947f781d60bba1dcc3b924751fb625192468fd7252447c83448fbb019408c8787911e25d43c347b391de24f44b984c11f221fbcaf3478785aa124432c9627047a4f1c0b5803722091db64c5810f113e546a3b5c38b08763bda3b2c4850eab4f748ca96a68e23578c388951a8e970dbc4b443b184ea0b5c3ef83b12d3e3d1a39ec93d1e9508063eb82008e5f0ee4b77472d9ca63d2a38bc657096627ac76e96fa8203040471a471185aa1ea4032895723c6561c4be816b030621c40df8e372792220a37ec8dd11a2128414e95ca8df70ce4465463b890655022eac6911291133e3048566899b1ef42b342d5954618ec33682d50ca6133c26694dd0452175447889850906129cb8d87e909811b6618782f28d0b1a0409985b5269d180624181b70ce64a9a2b5c4a32b6d132e3f08808899313dc29d85b12bfd0b5616a863a88cf198c2df822f0a7619f495b8ecb0c9604ac09785c900550da62f189a0867b0bcc12c42d593ea0b5436c82d5067a0b541b48adb08ce180434284c90996526c8fe818b01fa13fc85a856b2189159ea5f937688cf0b541b48adb093a199430484c9099647f4a4084f708ce28846f985c709aa42d2233c66d045612cc2b38467034a2614ace86028df31c34371872a81fb03ac07e802a8dc71b943718fcc8deb1d3c7dd433d8c162b3a09fce0f01ee198c183818b0679011605d821d027e011401546ef83260ca4a03833903a2025c10e43698cda19444018369099e1334551882f07c23abca5246d98c22272a2b0c825104e1ef43b785608c5b0c0c8d540078272001a286c5a50ede043c7f042d58c76143416a4553832e09ba286d76515451156725868885ab0b545678adb0db218ec4fa86f51546115482e86ee88ab19b426484cf0996133422a8ab50c9e1a1c49e893f11ca245c2a9873f1f9a3da47868f030a1a3c1a22acab50cda193c2d4862d08aa263c36989ae88ab19b421b84548deb526c4fa46d98db22a8a377ca5709021bba36cc63b13ea0b5456786d929362b6a36cc66d032629f423f86d90c021bbe253866d098623bc47b91991236209c346876f0b4a587a36cc62d08aa288420994d315151b4e33f86be8d97140c9cb46bf8cca04cc12d8f5929c2038c1354649ac2209ba2f1c10f256d17462e481d7031e4f6a2adc76f0aab04d44de42d593ea18ec16a8ab505aa156c4cf866b0ba2132426685a90c9e15548fe45d195b617443244555818615522e8c3690ca2195456041cf838a073c19c455b8bc60b5435f855b293653840c585d10c030da43658ad48ab7156ca84863a8ab7156c0c581910ba1178622d8f548ba30da456a8a210ba22a2c3e686008ab70da426784cb15aa2b6c5108ab50cd6156c12080b90932069452b85e1124e) (q (ReplayFast.packedGroup 6 0x32cca8d95e31e26521c0878113022206943de89450f7e1f043b78771003e54e48f68d8519da0a6c215872705b20b5c0a48279047224c4356456998be120c25384c311ea22fc4779199233a10dc90c86170cea5764953951b1e26521c6d081a5021e15a2044cb53029e052c6dd80cd070e022425395b713f216ac1a089a52432301411583b111de23d48ce9199109a546caf18f130e4a043c0898111034a1ef4b7187bf0f8a007c3878c41290e1f043b787712a7223a44738c13110e50840df875111950ec63c984c5184a10d4407408996a6129cadb89f90112263a1c3c9191b8a127448884a7068219e432e85ab0b6e43c45c289cf045619d449c8bc708fe10ac1a291a1254e588447788f111ea043c0898111034a1dbc3ba87712332232446c88bf109a3c4c39287bd0f7e1f14474892f11ce2f4c44388b12a7206fc1548b97070e0ec44248884927308bc3fe893911de46748cc951b290e3c4c087876f0f8a58942cf859d17a6150429f84fb129924e62ac84c506ce107c5e949199222246465986752a1e10dc75f89a11b4223bc47a810f233a466445f95e3290e3c4c0d285698ede1ef48f695390ad1246648884a719722b2c044491189722b12066cdc516a636ec0a580cd094e56dc61a9415180a24445b794011295244625395b7186a5054602877913f216ac75f88ef11ea4664426963f10461c943c6961713461e3c49c87bf0e7e1c8425b88e9122216dc27692fb243a2b7a066c14b029e2d4c48c8982811319d42d584371d7e17bc47788f5022604448ce919910e62134af188271e261c940d387750ee21efc4748843011203340aa498399722b1425b87d700221f146d3495f8e66167a4a6c49d07161dac17b8243063254ec70948cb90920e1c44248819f42393a431c483147d203e1b78c128ab359d42628437175111a63088eea85770e2c21e8e55299e072c25b82bb1c750fb6b4c802a8297052c4e041f581f600aa0a5c14b0ab2053c5a985ad03ea0fb44ec866d298631921f6c3ed1dd211a2387c48308fe3102234c5ad139619b425397170d16120c23f893d129231048cc88f92e3613143de898f233a094cab681a5003e31321f6c5ad1dd2203a0fac14b029e2d4c62b866d2986349c0fa8ee91b6907d6336814b18ae194c345893f111e24f48cc8b532986349c465814f0ffa11a47148d7d089e209441987c528f236620a5cb53029e20cc0a585ad10c5052e0a788331eae518c3758b530ab2052c0fa83ed0b5a08bc44087670d821cd438787fd2e325dbc4a684b5271122065a9814f0ab2052c0fa83ed2432320c22c8cb287db16b43368d2707da275c6da43ed8b5a07b406987511e9624fc4a188c9122e21cc4269219064a155c0a981550f2232ac908811305a20fb20fac14f02961d2c0fa870f8c9e37120facb53029e15640a5874b03ea16b4419870f28c6257c440470fa8c6251c253866d0e1e257e0c9833b1c2522065a98947094e19b40a789f70d1611fc49e8949233a23e481a976f04a613143de81a50822260c8b484b523fa102407d839100551c3e64c89a9196507d60a5866d029e1d2c5a985ad1b6a3d2c4a1884d1066518c39f895e82970df45a9814f0b5a15644d9814b232607d20a5c66d0296193c7a5888112862524419884d11f2518c262873f0e1e5dba4d9c14f106f526c0c8883723f91fd6393942125461fd24d7c1bf119f4bb4006455993822d4c4d989d10ab216b44d788ce93b7129c3298894935f276490c8481094e59d4478888f298e26bc61a49d993de30922accb530b5a26cc4e88559029e275e41988628ab32d4c2ac891f8b5a3b62467ced916de397c5c2455997522f9422cc4810b5a193c069875113ae3d2c3148559123e23e4467845893af120449f8949119223e422cc9c908b259d24e8cbdd114b20cc452417782ee599a0a5c5ad1ab2052c51849c981a61d4419349b39ba227444d989c916a616b45a98ed916de29e45c249c993a232ac33789b318ae194c5a985ad17ba27240a787fd0d1624f449f919d111e4934a718d991afa0d9c3088e8f1d260dbc293961519cd274690c89c89397194c3278c5e939327045a985ad029e3ba44e489b316a6203e4078d611d76317a407c4a70c9e56dc40749c993662d4c62b8653119527066fc8b52936f1d7c3ac81989367275c0a749af8cda20524d2cb6f2b6e2f92392c7250e921e424d1c7730e861e324cfd52d0b2d26763e28d98932b1f1466f47658cea1d924c1cc992ada35da4a3c4b9061212644b6807909e609b41779635234d01e60e1818b00f124ae244823c829f053c6e949298fae251c00842d58c3614720facd61282a32ca0a7c98316a636ec242814f1256129c0fa414f9b760b544c1814f120e486425389292946267c3d4940a9257129c4ce4929980a24a462f414f93060b545a98dbb029e129cadb96ef11e226544c8892a932b50043eb8011132225120fad5b71b89053e6dd898305aa31945a9814f1972288c6b3414f894e2d4ca5187f7133e07d40a7899483eb197c4b6849903ea091400c85d6933f19546e2499da15e130a4cacd471b0a523c688498fa43230123d4c7a91b15260e6e8872f1b7525b624c8ae292c303a431882f105de05e24afd42106de339a4aec6510d16480ca30494d8f8a34724a5c7d72dc600423fbc681060e198c00393bf0fee) (ReplayFast.packedGroup 6 0x4bac136c1a50bd5094624c8193065215b203dc683105e2d4403d826104a20d9c136425196a201ec75b838f0cda1a2458b893d233246744d987bd09ee578ca4381a511c501ee1c7866d0d12252447c94d7167e0f845a1404589ee043c128804500f6464c018896f0cfe37cc8dc81cd0aa625b42e385c90c0603a43ea835b134125be58b93fb0f7a180c443c1d3110d154e6f9863107a501ee1288552808b0944341882f0062173c4b780e901f601ec2a98329119601124d0c6af0e1a13a429945538d0620bc018855292df501c341882f0aa7438c1c7c61115ed0946341882f00620944136c7b5139d094608786090062464cb73855304a203ec0748683105e12642e7807b048a09b4318862f2cd9094601881a5134209445899765163509b64d9826d139501ee1c782f7219e414c038807b1f36427c383929312de244c859885d077a2b5c84545538aa61ed4341882f0062273e94090fe8aa71264120803123265b9c304810f07a618c431785530cda1a244a488f913961ef430381a504a22c4c1f08b1a939719b4344893d27ee12cc4e68b128aa7063c2a949c18716103a4d9c9cd2ea22cba4d2c9a5005526a63288b5685a70b4c16349a789625d324d0c0e91341164e13785c90b265caa4d2cefb2781268e3209600934303ec135498f8c6603021c8c3910809260e97e8566929b5cac30386090f7a27324a5c1d3003d25164a488f9127331c426249318b8e4ba248fc47f037923b64a488f92d25232e0e888ca901f19f433697091c5a203c345487d8cfa16a447697091c5a203e49e876f021e3d4c32096b08c9313dc2f5456d849207d607481f4830b1d7c3db40318062464c0c286490ada203c327891f17c5203eb0884b30cde1a0c43e94bd0d12394491b9103021e24f43de876f034a4e5c97e880e90fb1264304887d101e18c449e83d3048a5bac2d284f70a220e3c2f5456da32615b43278d8317c610ac30889d28adb19f4259866f0d0615b443e86891ca2440c49e87bd034a3d4c97e860690fb182427b85fc8e1f0c2425a96d90d970e441a94649830a00c425986832326552cb798e51246e440ca7687bd0ede0694087939725fa19222fec67d2e5652e42fe4185806206144b68329280e03a401581d123265204a8485030c3217aa0c2c96d093200c43379193030a1c3c326864f07a609146c180e9031611fc21583450056588447781d10ede46748cc951b1e26043c3de86ca8e1f00c40c2896d096621f4a4d91fd031603a401581d10a0617ac30494bd1ca21c3c91b48e38ede4e5a43ec031030a12cc3378683105e1ed487f887d0c121a24728894911f21f8c262487d92da12cc337880f127a5bac2d285110edb1db42b0480f8cfa19bc7a989a70c621724281880e8e1f1ef43b7810f272d17ae33e86032e561ef432093fb2976043c49e8add2b9d06168c984992de625b4259818521a2546caf18d57021e069418488e30cfa19243048e51246e1ef43b793970a0617ac015818b048a05e4319846b07220dbc9b14649896613dc288972b0b4a4954a49456d893218c42e483d3048a03ec0cf4185a33a24f40c240318ada00c48c98ca90c9255cc02d8ed3129223e4bb294d71d7e464c02d822f17022e245be85a90ffa0d9c7488b788c9332a48c9957300b63b4c4a488f9068a3afc5bd456d8ada00c432487c129a619fc1178683088e1c3c49c882f28de2f2a387c4470d06200c417946f178919262b694d30cfe00c434183990c921c3c3fe86652db217240eb817504b6163c498470f8732111c41790b30852104c5eb46498732200c4178aa68adb534c01891932a961c3c2b6887d29c219246bd456da9a6200c3e08683105e111c2b6470f8062552ca69867f232608bc3418399088e1c3c43e89398ffa1994b6c85c903ae096c2c989318c0e5afc484c8331ead21f6a84879ba9ae3672387c3990d06200c417856d8f6a15b2324c67f0ba21924173879b08da584c77d426d8cfe12e48d3855d03ae09b20c2c3d91b65016e3278cb080631c3c4b681ed046e1a0c2e78909192e52040c98329280e20bc81780e90056016c0e8905302d606ec441887d030a00c404e8f9a92331864a044909a32632a41a288f712360f6465843f18f8a0fc2474c29d07c9232e0e3802a910f2d5c59c83f31681211e30c884690930d6c299484780560d6ca53480f805603a41e947c18ba25844173826f03b609ac77d88e28f37238c13546498ba21922387c96d0d93532c23594cd039a04e417885d7291915b66cb8d7b259e15b230bc8470d5915a675185ad20025db22acc5ab26ad138600d800f033d135e157807c876307bc81d43879f42374214ac68122520a5216cd5e111b5052e2a082f68293129c44a4089829236ec5a9808902960b6426b8c05070e3d0447783b089af129c24184d709850e1e61a941518090b6690c8dbb0292053c0a5808906fa14ec33c865d0ffa08c48f2879b018646fc76b82d921e22faa16ccebf11de46646328d672d7627820a4cdbb0112053c0a5865d20ba052425382d921e215642708b8485b336ec0a5814f0112052426b8ebe84f341741be41498a7616cc33c865d0ffa1b24a4d94e102ea24240cf40cda33a11fc21491b08113053c0a580cd1b762d4c1c3808918be05242b48be48293120c25384c311ea22fc478888f11de46648ce8ab92432))) (q (ReplayFast.packedGroup 6 0x4ad4a4d42c98b8e0b22169c4f723a50b263e787a0809714b40258534858352bc16082c92bdd0b0684082c12129012e02592aa859f0b7416f82c9059e444a163c2c705a63ebc165915685bf0b7c8a441e983d23ddc7c381ff1f1d0eee35783ba8a3308cc91643a9a42e522ca1682b5292257521aec7370f0104e601581f5018101ee328864f1ac900fe30c90588063122c2448c5a801301ec5a389770752002409c86830062486413089771d620d9c03d85cf2dca16b4b7590dd09ee24f4867919d007e242c489923110ba0d7430c85270a4a14642f58ca91f3643b4861844b0b26578a1aed6eb127a467465495e3034a192209cc07b168e25dc03d8139006238bc2d6835c827325dc00484f7219e04e42fe90e2827325dc01896e500f60024aa581390aa50d76b4b8e911aad09fe2d38e90837714b4025853480f7173c0dd897700120ab47598eb106ce13dc867803f121648c41848341006257ec2498399062a0dbc03d83290c32438c2fd87bd0c0a43ec32190f506760cd41da9699211600e4456835b04fe40341ae89c48c871e1409d460593020d8ca8545ff80da0a4a156c2ad0c320024156868312ee4bf486785fd8bfa242c918837f0bd70e6418a82bf0512422c1408ded0daa430c28f90ec855b17ac2ff8031037657ec0048643162e0ab43024643a99a073419482e70626029c10e46058c0a2c2c5a08b17256e19bc0878255233a23bc2cb46058942128c59645ff8bd625dc0dd800900622c2c5a6813912c62c5a2fdc4f70022180c0d281cd16162c5c241866f094a1fa4953407b889642cc58e807b163d17ae0dd838f12ee438a2b6c4f72a6d13be3978cbc872746647a242bb8c1215820ddc2bb0906129c92281bb05750dae2d68a308377194c0dd42bb80620aec1b5893d23320e4c222c4c906ca4ada1c9c683106638bc1c942bb89ee1a0c01882bb04c20dac49e919d00120e6418a85cf034220cc75890dd219e13bc1b3803f1216244c918885d088a15b487185190a4e14948618f9b21da2a948458289128a112c8c585939c4e42ca222c609088913be60190d118650aee27b8683006248640048399062a173c0d0883329a6433c1bf82bf0512437401f908b121648c413f8281154a00b43669233218504e630c84f70462124c0e68df3027218c4321838b1d6e0aec145859287271cbc1c94445adca317443e8c0287273a8c61c436b80621a0c0dd96971dd25b9210fc661063106ee2d696ea834316a462e41858ca6315209dc66d2b79024624d86310b8e20640c2920a80d3182427b95730cde12943b691a880c7534c2238251216501262d48850807f13bc94c84ed00d2427c37f900d06d643ea004c03f0c3200fc33e80310b9e00244bb804909ee17fc2e490e3219e132495b806306ca0dfa024c031001225dc717803f0b9e071c0e890e30f6a43fc02490cf0122232c076813b00c60dfa024c5fb009102462d884e5014e14ba036c2332ced002601f81ed0062173cb7284f712ee02441e881d3219e414c2f5800900da1812048c97709ee00fc01885cf012241642e490e3219e018c222821e827341642e386450c8618c427b8603049645844c087d529261c342c98139014e06ea048c4f70b9e071c87190cf00c6111485987e90fde4404b5f90fe80c707b415f80b11f36018c277891310ba02449c0802d034240ba10fc223043e029c0d041bb9efa00b40f6867d0b9e1f6c944805505060e4c36784ef121e244c976885d037602440b58f788d9f40f489a88591f610e4e8379065275e3e02136c97721b900fe0188683033a00fc4718833205d00fe27b8031033a1a0c2e7826d1066254c81790cf07a217f4485890f24124bb401f8f9b00c64d248298393075316c4367403f8a4214ac29390c321da437401f85a924b90e4e341826d106600c418a819d205e13dc86785fd12160ea487f92090bee00441c990ed0a4a1b3e2d690dc87271ed48f494d10d06254c4198eb1033a40bc13086cf21ea26dc1c987e721660fdc8ed46cf8d9e16b486e851924be430a2fec5cf09da13bc381806d0bf90ea6904923123960ea48619289211509b627b80310d0625bca69880f09921dbc41990e31c5e55ccb4b826d1529203e018868312de534cb72883321c6552cab985ad101d25be3418953888e0944aca490989061fb2076c9a501da00aa471cb0b15ee060459c4887894a5a4a424c499005607d40c882488fb717fc2e48848808b07440e38044881b26dc18c4251881a09422a9cca90b5a19bc345893d233a43446ab440d881a154a2fec0110bee414a2b6c61921c5154e21b842b177d09462068bcd086235ca0efd2cf1af502762149620808b07d48fe4031808a464c36180312dce1a0c48481df0c120e3c04e8837162e0944156c1d30c91094630496bf168213dc2fe86030b8e06943db87db0dc658f204ec6650f5a064c128800f03a2502427f809d0442268421e87d483bf00c48c9855303be5b9c769894911f20d1459c41df808a520402286831212154c01891932dce3b4c4a488f9139a1ef43328499048a0f4c0c783c103ea1f142b687fd045e0d9c0ef840b055a0dfa2b6cebf15e1154e0188b4680f7106c5784045808a00c48c9822f00f61864a66856d110e13dc4a985528adb13dc022822f0062464c03d94cd0c32154c3de940926c209422a9cb1716a2) (q (ReplayFast.packedGroup 6 0x223cb56843709810d5e03484b507a227ac3418261068220cc4f38eb1127a250c8cc884d13ca0e2c4f6849708f648a41ac8357213e43ec80682650e02019c15488b91e261efc2d387250ee21ab24f6c93d0ed243d44f68411148927b64a488f913da1d446148fdd183d27b64a488f9127e25d4447970524363c2428b8d2a93d70dc403449e78cde193c34b49e586e6269a43fc87f28c25d224a2c93f111e1844a878945086e19bc327976b0d1224fc4a4888f11f2251433396f509023072260c6110cda193c344893f1292223c47c96ad094e130477289e389022fe24f0ccaf249231f24d3c44d2166268e349842d25ad05162d38144929b2134a1048218ede18a609a8628828b19b40a288208127024cb58490b896245ba43fc61117111c4e3088ba68dab13dc0fb43dd8b725a8a16fc79105771d343a88bac855b18445db41f7a332467433e94bb2bc63c4c32081f6810719bc396407b84865522034c2df2a1201ec16f80830b4a21fc1ee866d00d2269a03dc08307ba21fc16f84a70e261a0c417890b0daa0ab433e85a509ee01ec0ee950912ee25343b789a280f70f7443f82df13be129c04185a5086e130415d865100f6369442c8d32857723dc48d88ef233219b415d8ed293bf12042428d328dab16945f484850cda5d943d986090da927660f88ed08e270f7443f82df0e26276404cc09918c5276643f84690e2504e677d81388dfb106c37e46018956180237dc0130df5175e0c885d693a3194c78b43dd8a860f721a5d30b06951c1e2499450875b1c1c1d6408f8b9e023a018c47f0061273e32f90f082af0024044407180e2055a4e5c4b5157526de2418fce936b129495345ed8cee17b24d9c483102926ae08791aa86bb11a460042df85be1c4c1ee887f06ba10dc4d5894f1abd26ae644805b0ef225da1aec4a3094a322216fc7a110fe020c2d281330da648ac3b784a705be0d72389c3dd17c50d76915835d0e261a8a403c6110c9e201a36ad1990ac101a625380690da9268632889a0934f2e04644960f196e128c4d04061890201824d2c4850906318a4d0c48500c1263e329848306c1226e214847f06c1133e3378985113624fc78994872bc6546c34487bd0ede069408784ce905312cc27b867d233a466412a8253021e069491593070ede20a430346d5a9da48dc08786d492ef184491b4909892e090c40c487f9b660f762d3808281675bccbb5408390fe2424059808300f63b641ee48ad8e9a468a1eecbbd1cb22de2059c0b31db22422059c3dd121225dc252866f10fe1a0c5da864f01661a2c716970902762ebc49e8949021e1dbc3de919d11f2094c0d288332cea3d5ca318b9d0f5a22b21eec87f07ba2606329864f18610f762e7887f121225dc25283dd0cde1a2c49e893f1292467444788f904a623f44878481183200243418833119f16e486e43dd894a19bc5da89b516c6193c09d868b1c5a24f449f8949233a223c47c8253231a5bec333816b00ca0f7401b80c9119d25de484887f010625be76c8b78921321fc6ab48fd890646340f88f08915b26ac4db487f90fe3b64b798e9090ff22b4748476d82d600d23a9c74d01091cde5ec924d1b29003643f800c8c5316e491540838f42020c76c86288107020ca84862911fa04cc75b8bd70cda1a2c4a488f92e2e247c2418bcb032e2dca35fc3cd0e7e4e52314c0832bb61afc6aa8d5d0e6e00245978cff0eda2574a3087530c524f2a39bc1331d6e35344d387368fab2f645f0895d17451afe04195db1d21020e04187d50f4219fc09986bf1d6e129c48486111dd630c4b6b8c2c92132d8c5d886530e6d020e04187a0915b193c5f1408382663adc33f86bf0faa3b640418b6b16ce1f14327813a8107194c041866d12111f563ea8d550c9e19b4345893f111e25bc67f921b115a30ba4b7cd550c9e19b4345893d233200240998eb7289a35323eac7d50f41254e3fe883328c63d5c37587670d821cd49c447db81b22c9a3eac1331d6e19fc35f89530fb604cc75b867f0d7e254c3ea86110ca61a3449e893f2332223c4b794d71b2925bea26894492a71f545ec8ba30c9e19b4345893f111e486c5b488ad8da61e823edcc530c9e1f6a3eac00902663adc4a988ad12de314c6ca86530fa925be327954b001204cc75b94d71b2d254e5ec864f09621f3c7264945ae6a311a487c611086e5d82484c90916cd242e0cb8062915b505c004487d8ea2391242cc41f289a21468ca880f890249b20cbc67f0ba2065c07780e308b609ac12d41978cfe17440cb85e104d6116c38147ef8b7258020cbc495032e09023edcc470fab18443368e068f9f1f145e647378f8a3932385c70b2e3223f439b47a180120df23b6ccff01a635523adc41f17611c2e328864f0e151cde76c8bac8e173b645f44703a34e11b44c78f5885330bdc70940538532014c0278e128dff19f49fc434ba5760d2a36ac76f24551b3e248875a8d9b193c13f46498ef22af21aec4f7107213dc33e922b05a64c1c1ae44758e0a11d2091c7fd28c6199409143b1876241b2322c0a909ca14c2321d0ed0c0b3e6c165909e89fb13f439545fd9c923e322fdca8f1f65048e09189b68bd71cc4385878080af030402b833e8b2719f42c885fe89fb13f4386860288e711cc0bc8efa8aa714d429786e724e1149e9e894fe85bf5b94304923685bb) (ReplayFast.packedGroup 6 0x2fa42d58bd7094e19d438c8bad0576034c3c99403121a23bc47887750ee2044c088919d2332232448b95e31e260c942ab81b10f96010238cd415177a2f5cb2188ef1d160dbc5cd41e183c22f6a38bc5b70ac116f60fa91908aff20b487a45178afe145c5f48be116e62fd425384832b6e2bf48ef8bad0b7a2e249e794d3177a1c645f945bd8cea20541b88bbc8a2f145c0f0895d17b107860f08be28a2f1c5c5ef8bd916d2145c2de8973174646643b28b7f279e534c5d991c317b91d968cc837129122eca38bc4a7090a07845f38b6b0cb25d8c5d2871717024f3ca698bb517ca1c6633888148e2f121433a881506e22ed2348d5e30eda546a2bfcbe30afe1a445f08afd0b462dca348c1e112b915fe38b869117c22dcc5fa8bd7094e120c9e7857f17791a4638b86550e9a1a440e08b688d23145c4bf88f90d222f345ea923b279e2ec2348c51712e646643488bdf279e58fc5d946918a2e1a444bf47178eca1c6438b84b311222f8457e95b716e522464488af1283e2d9a448c89112bb2bcca0f8b688e2f1c5c38ccb7f16ba2e243a684a70e311c5e38b8b67179a2f5c3a684b30e33195c85b47178e322f845b9867509061c5c40a80d9177a0dc45d64719828e19d43a68891137e2da428b84910e3225cc8e780d7233a578ca8d81b10069224632a8485238a22b23b2cbe917b22f3c3b28b8090a7224494d46218c42214a4a9c1af035a327a4a6c5ad1661115e3de845692875cbc70c8e708c47184421b8622914b018434188a4920b16b458a44558c221152448c181112123ee17b824891d309442239044910319ac8a2487f890221de2d3978290eb05648fe47b3835e1f2447d473780c21c2e3418880895313ac2f3439789520e5a195c32b12091b6622590448d2f0c3c392455f81ea1264b0883d304821b1431a818f1df64fd2265c6d927e90a6614c8d0287df11fc13a96b308ba0eaa14ac4b705290f864198e4e852b1ff433294e1052a526a1cbc42111d10d564a6894285bb3274b05893c853351846b74149a9c20b7209ec7d703f504de2599278817b1f0cba8406180c21c2a059c485094e19b4bb283e10f6623c48cc897509965c6a04cc6512ec501a6214835480c302f409b8009029201a434180b3026e09840048099045e018409e8665093a47f4a8f9711061e157a09ec00913be542445e413780d21bcc04c8137027a505c0a4c0610166052414c8c7f193e1204126c24d2d4d0a6603080b3086e1a0ca878d1909025bd448788ef0b4a1c0209ec061016604dc09e41498942129464f413d8cda129c4d08da52a1e32da09bc09900d21a0c4a280b300c219b425389a11b9102ce030861101662d142d6868d127a466409b944d1b2904de04c8149016601845a286110b5a1a3449e89431a460fbc671893f12ea11e46dc839700d21a0c75b810f026e04f443b883301863d5ca318299265d0e5e24e8665233a01840348ca72a3e19bc39b830f096a0aac43a40b380d21bcc0308611194e02cc03081491a46201c6dc8953013102ce0598d948293173c4f5815681330e5c04c806102922c240d08ed88293018404c839700d207e490c865300122c540a48c7e872f0264004806100d22d146918c530ca652dc447893f24321a5c65341f98906194c33784a503f21a241b089d922050d5620e8d74813301a4030835501310d76240848318410d560988eb706e2257204cc06106ba0264b72887f0d2d026604c893d2dca1a5a04cc0690d0609844198099096a12cc336919d233209541298f13104e043c0d287bd0ede54e48f68355072d02662598683106619b403480612d561a5c49e893f1292260c8ce919912ea23e41b8825504a63c4c413810f034a1ef43b79539134e418420889a50cce02624d2cdb91a46475462946978cde1a5a4c1c94911f224f48ce80610cde1cdc4d284371e1125764ae865318a631246108437090251348ca96f492bb19b434b887f929223e430894d71b2a1414624435d86ba329a403cfa70e23480c23c470b80c22f8a260d1e312e6467438840bda43201a2030c0692432018405e8b7f0c9e13040048ae716ee143e2d49718898302f403080690b4e2dfc253866d0c9e1a2c4a488f92cea0dc45bb43d78a1e2d821abc83b27c902f633780610c9e1c2c00485a70d16130400484b306ae489c24e866523fa0f5c3b780bd2a3d1c2e385893d00d2466441094868fab01b4b6c470b8cde3d2a356c48123ad157e39296d88983252447c893f111e130490d850f8f262da2260caeb16c229e45d14357896619bc3458e4d0faa24fc4a4897511f2143c3c98bac812716a44ae40618d5a01842d48807127e25d41ab80090d061304419870b23fa53841eb8f5728c643742af86eb0125018640383570012193c03048078daa24f2380d1991e261ef4a43876f233a546c08795e3034a1c0205ec0bd2d610186589866d161a129c030470ba60621fc33685a90e162782392c4b5251d0e5e7588397134d067e28c819e86af201c654864f0cde1a5c2d38ed906ae19bc49e919d249a365a1abc9e713ba0d5c392895380d21a0c4a2c4b5045e0dc44a9472593ce24f434188352a9607dc97e90e28e03260c0fb41f989061c044e88f09111a07e47ed4701a31a120c4e881ff1e110d5e4f58357098225144f3435793d60d5c260c4c10d5b19b47a544c1927e)))) (q (q (ReplayFast.packedGroup 6 0x23448cc83030ef20f7ca12948900462f3c5f296c1170104565d381b1022a12043a8827116c60c0cb768a75102a1de447781530cea0f7c0f0932d16cd04560d8849d022a120425384c311de46640aa80d315da522429f41558902129c26188f510e623c448b88ef23321d4453a8aed284a16ac0aa411589021d448fe80c314ea129c2dd84c311de4664a128114836306c45ed427788262d9a0d8c1b117c609dc48884a705762ddc57387512cea16ac06988ef11e223d48cc891710e650940aac55702aa022426c808708dd0aee5d384a72cea23bc8ce91992bc6509478981a501121ef44534277922212743fe91fd094e09dc5bb967511de16ec8cc94250ae22e1213bc4a704ee59d41a284c510da2e7c20f8b8b0ed62e8213bc4a70186051c117834111de23c48ce91991192578ca8d9425290e3c4c032876f0ee21dd43df87c505761d44b57832504ce0c04182811f10d224bc13b827d06e62e443928b8e857718a45d441b183620d745d28b6b094e130c47788f12332223ca128be505762bd4a5b861f073a514c5c087c52c9a2f3a15dc1b1094e0d7426188ef233250945f293cf0b762e0433a8828836306c4253839d03c23b5c1d696750576130a1d6c1a5094e054c47788f12332237444788c9284a02240ee83ad16c22b945b3848113921f1420f91bc875b195cb7d439d873a23bc8ce91990702578ca8d94871e260694087876f0f7a1f14a9c8bd083634f3c0f084a50b760e7447788f1233a46644479425075a120c0d843ad8cea20a45b741b18cae486c4bc823d006e06c21cec4a523de0f5a15dc48316c107865ae827116ed063e40c920b0dd61d9c398895e81d3578ca8d8f1302d6046c3e289ae8097012c1d680e928460dfa074c04b075a010424d80e917b22da41148657031e2dfc1bf85c30ae22f74047932d1799063e5c9872717661de432e9415291219d454a841915e626144c38989109621343c581e10e7e151c5ee881d118a1f0c3d185d30fe503a602583ad031e2e545da8b6b10da10d424188ef129e46bc8cc80e8831f063c15d837f09460e744c688f9098621b42418b5e873b128ca12963f03c22e149968bd285bf154cb0042bb831e253c33a8815090610d45af41e18b8615c20c7cb6303c20b7c24191af0b8604562b88bb880970eb4020849b00962f645da811528462bd4a0a8b8107fe145c5e7411597b2128c5b58483098623bc8cc9489238603a6b1f8b8117ca534c5e7404b875a01045ed849b0846508c0c7853f0b5603a415d84110ef216ac2539423057e10ac20f804b0112470c33887c3130e26244c6881526ae480446a884d11f2114c3a487430f1e585cbc3834d0fe2045413282a7263622c42ef85c5125d012e2db861509ee4ee45be8b7b07164984361804b05fa11ba15dc7792846131447788f5233221348e1878f0f1a022439f8fcd0e4218542db84f7009503a6a11849b16f20ffc5d882bb2322538404780c301d202241ce826b021e4f3229fcaed15ce0ffc57885178bd258fa0c7c42328462bdca0a8bb6813f1eb40c7822f0ffa027c2e6853f0c9511be2db86152b7d108e24d865d0ffa0dd40f084a30ef2108c2db846f0b5615ac5ae82310a2e26244c688d5109a23e43c69787068a1624262873f021e2d942298411083e20741a68b670f5e1eb414d84b71d6e0e2c79b923d27ce589228bc779238658fc411808916ce1ef40ee88a688df16dc5728483102a19c42b88088884719d4a0a881509062b921d6c36f00820eb45ec8b95094e21b421a88ef23322374a128be508de108c5c0446f861208c425c964d1dae0d4c5e781a507065012211cbd9094e2e5443688ef2332509436a8be4875b010424d836f06e20c241a0865d0ffa145c1178347029611bc5798b9316fe16ac393842307a20d9c5e0842f21521b8ca82872b0b6e13e48a983ad22c5108e3e78bcd1e26108c4c38989109621343fa446f8ffa126c184822f068e19742538af70b5615fc5ba846f10da1c9c47788f511e64664426884b284a1e3ca1087f50112207c39f8fcd0f461fec30487168aff126c11787fd061211bc26288ef23323c4c3e28bd106ce1c3a237c43508de107c2bf45e98bd22632394c7c5133d145e020865d06e216dc2b880890a2e1b2c1b7872b0e1a07ea28bc30909361ff41b792190a2e1c9c8698e970b562bcc0a58e048e33043cb0146cb89361d7c372881c8aff1c945c8451796ea2ba45af8b93096656da1e9c6751029052e22687250895027e11787fd04861eb40c784f90e521734298864b013e052a18dc309096a1b2a16fcbb3086a2e320f0cbb3094e078215dc75b176507865d98aed2b6e2d8a0d8c9b1028e0d049e7869116ed054e0a980d301a22d820a9cae501b22baa089c44b2b1104460b589328083145c0f08be917c22fd4088804102262e241ff84992da5044e57e85ab094e19d4a0a8bbd02262eb415d80d32cea500c48688ef11e223d43b7810f233a46644648873109a578c789832502aa0b7c0d287bd05a254e45cd411395fa50545de836f173621b4477919d2332578c78981a50f7a1f0c453808882232fa4a118769057615fa020cbd717c22fa40208b892da62bf42d58347177a1de4b20865f07a603a4061886f11de256c0aa81531d16247c262878f010e043c5cd8bcb08221c849e68289063601fc17f404195fa) (q (ReplayFast.packedGroup 6 0x36a2efc4810bbe0b5c25385e1196a4cb46d1841d05ca3b8c6e588ef0de629ec6b145e185ae12042ef86751bde20546d189451ac5177e24e8e3101b1087e3ae821e87cb253c6b440cd894a310c0668c6a85af34dc2a180d903da177caa3848105ae09c425384bf11de466462787c52c7e0b944118c37104231aa16bc8330902150c06c85df05ae518c7ab86470dd61dec3b387311eae07b4aa385e10da6526c30e897122fa45cc30783e48bc3129c25f88ef2332328c172963f197e18a464745df9a6e150c06c82d704e2594441980d928c63d5c37587670e621ccc9968eed0fde32fa1aec48106b90b5e2a180d905ae5a442a180d903da0b5caa384a5090259d473588ef0daa37bc6d642d78a8603640a385df06820b5c52e84370eea251461342d78bbe0b5c2a18271128a310c3b587ca8bbf12942a180d90bbe1204b3a88ef233a39c436a845c8bbf34142c2c437129d11761e98d6c87cb1f146d642d785ae150c06c839907bf20cc0f689e4819b03347384053893a1994a33805285af12942a180d905ae195c12742d78732150c16b85c5186d0b5e1cc824b0a8617143b642bb8f864fb48e1429b843617dc1124127824e02ac2f4821a82db08ac8cc88851e261efc0b640d981b2371a116c0d91b6e01041168cb50536505c63084832826368ca178dcb05ca106c1ba8cee8537486469884811ac60c0c3bc829b1b460f7c4778584853746e4a678669135508b606c8db7008219d414d822d1b46593c3c9422d8cea08b414dcd31282e3184241881506e2358a116c675094a12043c9881511de23c447a8d63233a466446488bf026a0dcc1298f13290e33bc0d287bd0ede007c8f68d870536109c13a82d70f062004061857e827309d488d40d9808208b406c8dc302724f1c4b99199057632b41f291cf1ab6567c2688dc11de2366a15dc22d01b2370c02081390cea473c6ad83710bbd04e62458491091e35fc62c8ec51a51036611688310082117409c8371094e1da456196df090a1954456897b12fe233447c943506e648642088c8518ee1d9434d8c9b0e86301c06c8ff1064a0584bba413988ba129c11680410bbe04e41ba85e1090a19543a688ad286a25cc8cc886f28261fec20d8ef1057517866618c6f09064cb4a17875b1b620b946eb4139894e41fc24c8ec512da03d4319864d0482062c1ba81391986326c63b84850e9a109ca1a413981ea116c2f081c90271177e116870e88bb08b422e83710e1d117611680410cea1c3c22e8675094e41fc762864d06ea177c242874d239e50d440f8d488bbf129c6b88cf91b2652248ca869a8a2f04bc015445d894e117432b8483102a15146b8445d98de30dc24291ce845b08b46de43e58ce250bc6e0422d8082177c28b837104590d3e72d923508da070c0e482ef044e511216fc8dd11a246643bc9309053a0f7c334834f08ba043c1f281a504b50aeea178cf4845b145ca0b8147045a1044215956b0f1a10d463b87af19b108b628b9417094e1fc4431822d05be0aec24184bf11de46643fd82e52c7e1fd23fdcd5323861fea15dcc37189e1de415d963e845b3054668822d19c1218ea0982df894e323c6038779090612fc8d788ef197e466441187bd05bd1fc6a0b81470f190b9625382e48f5f12dcafa45178a2e1ebc3f8957f10c655ac268886f886a31da431d219094e12fc47a884d190a31dc3a88727235e1e2c4108cbe8f5f145c1a081470fe21ebc3e5d5b92afe0d042538147097e23bc8cc94870ede1f2c428c22b0f9d207e2138cd08ff750bc6d647f5a85e35b23f8d4810b8b20cc2e245df86e6177c02047718cae218a2efc3750a2f20cc3b885df0a2e55fc40a86690ce246e4a1788b68ee320cc2ef87708f9f120c253866711e215443ba47af84e2332c52e87ae8f9756e48d7862918d51e3633a878d090620545388cd10f5f10d43ba478dab72253c61b47758cea120c32b84a70cce4e344da8e2311de035c0b5919d006a09523b8c5170edb55fc40a8675190a264c60345179a0a145c61b468f88821a3a3b2cc770836328a3afc65528691d6e6d8841b19f11d2604b802a8e870e2c8da470f95861da48f946e388fe49b44788975278e34fc8b78db08c0304bc8fb42df8b7202b430c84f7263a0b7a2f4c18d032a00aa2efc665238e1716a31932f1ead15fe2dc851a8ad70694af94557861651122a3c61907b9150620f86008a7f10d466c400d801a0622134c26704d2221228bc99304e2356a26cc5b709ee4abc03944198f861062237c28d0055108e505942488331f145e943f1ac1a51821f4d48512e50f5e20f963f131a23e44c488d5130e23843e2926d08a61144aab892707d10eb6b1f841f10a10d761ae9464873b1de44cb435daa22203a15dc98911aa261c47083f085431f0c5dc41e18f862dba0d8c1b1083648ba0d8cb91084e2efa074d1c301d1055647796ec82a7104c1c282a0822b593c1a2404b8b3e16742a084fb05ed010602580411bf22bea020c04b17be010408a883302a6505c5b8932d24322f541168bba82a7129c0258be700822eac8ef815316e2127433286810266063a08ac04b17ce04540204153a3be2b245b84115970e2f7c08a8bab17be0dc45dd83752aba253a08ac4a52cea477c4778b71233247f40b187012cf9012e020804b17b606c408a8bb509462e9424096ed11de) (ReplayFast.packedGroup 6 0x35fc242865505225bda036c2bf01b2035c116806900da0dc45618d3f1a6234a424582b480db0afc06c80d703da01a4418837900da09cc19a81a91a260b449968443107e0b8ca3b41a9857e036406b8069106206a48bb406d857e036406b806900da344c23f96f511de0b4499684a705c6358c16f8da285c7129c23f96f511de01a43a68d7105be36c2168cd1308fe0b2c253861307a501b615f80d901ae01a441881a922ee06a415f80d903da01a41dd806c83530afc0d442cf89161954405897312fe466447c96f52da2356a165cdc31986253c6b8427589161954405897312fe466447c96f51ab65224656422d80d20c545618769057e036441881ed01ae45dc221822d229a09d46c98d871afe4b8c15ac6552ded08b615f93bd27623f9481f91851f6a07bc165907307f6456a102cd29045a36da0bcc46302f107ae009800f03d501d6102807485231d346c9420599f21d3467740d781ae0814674424f8102078a116cd5b1b860c0c14841a981b207b422641a786ea1da206bc42d086635fa03accf919d233646778cd109461214214875e80db1cfc41a806d074e40cc8919175059e0b4415c80751f5d03260ae80bf8a2a1672036ccf919d233642c58cd080d301a41c2806906e220cc06b822d03da557403480c9282e02fc2258da92b5201b48ab867f242e524415a94e500fe181c0078faf2e1a0ec205fc0690192505c11680bf29a61e8c22e8dbc817f03244198069017e126c3fe93f5065e205a036c1ed0fae1f1430e806d22e1032611681ed0192035cad7844b2b29035e1ba8068819301a41b8822d03da20cc2ad80bf071601a40a383752aba32ec1278dc7019211b475880690ffa0cdc1978fd921ea153c46740c9a1663ac405f8069071608b424d87fd06a64b0c36b83f70022414c0d481a70732126c064881707820efc817833f03de05847cd40c9a13e099418a8335076a422c06b80c91076210c45888ab02de2a9417189c50a46430a127cc590f1a3182036c1ed00d902fe05f837100d102fe6de8d8d045a10a42ad80bf03da111c1c340bf817e093c9968cac849f093c05fc22d00d2051c05f8d5b1afe36dca448985111e156c8bd8c58817f07b41d380bf129e358c4288c36817f20cc0f683a70ffa08bc332894f1a9202fc1a2867d012223bc7a987010b0207da127c55b049e534c65d424f9b1a371c11681ed0c3a06743ce85df0cae093c2518d688bbf08b40f683a700d231ac307903906ea11321c3c1ed070e3632116c0691dd208b217cd4cd0652116a096c2ef0c6218bc2ae825b08d604b422d82f902f10e1607c87610709171e07c876124f9156ea0b806888bb11742538c6b0f86183ca12843727d911768968dd088af028417743e7888245f2055c21b0156565a1efc4972b650e1e0ce879d203d08162148cd882ab0604102815510a50e16330927c82fb04d433e817c867b242c4c242398cc208e218bc4390e4e017a0bbc4b9026208c43408ed70a7616d42fc817685af12dc19e42bb8c1e0aea0aac6211111036e8cc88d1110a115c41140bfacba35b2034c0691b7901b6307838680d334dc2ef957f05ae1ff40aa806d046202fc03481311b8e198406d86d50eba0c5c33f817c862f1ff40f68661097205da0bec53b137a192c2e382bc81b7129c0be967511e236a420e80db1b1905f66278c431c2e1bcc63540db8452036a034c0bf00da05542ef957f05ae05f4330806904731b540eac1330d0216d40ea417d9b46358c20e8a7b11de5bd2034d5172dda23bc478888f00d219840be82390186076609985b503b108e611c97450302187c40a8d4883b31a0493e81d5a69e0d2c3dd417d986e29ec627406998c208a403440159dae16d40ec81d5063a5a6492d84e5002902fe996806d82aa177cabf82d700da02fca9a817d2cea23bc8ce9199197607b42ad85f682fb32d46f78da281b706041c2831680d331846c380691b460604766838508b902fe036834102aa07b42ef83e72afe0b5c3fe814707a2129c1ef84970716371c33096750daa23c439f8757119220cc758881912121c94914855106e602fc37b8301213e557480683272d66019c15490b3016e00e445883c110c220ec817817d01b5156e09a968b1379033606686750ab501b60aa85df2afe0b5c036445d862e23c2036c7fd094e0f4c33086690a7659d4477919d08ba19f40368a170c510f4e65a83d31ac5117625387fd0e6219843348e7108b91cc665a89431b951b5624b96528d3714ec34d41558daa54f40aa45f98c9617e43dd41778d0205da1d7c7bd1295055636a80d90cc2177cabf87fd0cd20eac0aa942f094e59d44778731094e0eba398cd6d14f636b2191c3230ce231aa0aacbbb17aa29ec0aa43abaafe504c1d54669991e129c29d88152cea19a433888ef197e23440368023021e18a21d5c3ab170e19c4ae64177846214ec09982590b6a192c0bb93068ab7156c41346d58cea1b5425280d92cea23bc8ce919904aa209c387c10f1dc10ace15993708dab1294b3a88ef233250946e846d3821e14ec33e869b80da18a633e85b5137a1eec1a585030c51191e25283afaba259d21d5c81517750c8e40a8c36863f110410d431791b2223c11c83ab075e0c7c18b83228a7f10ac29f4629863a4e6a2efc2d7093a177c7188d308bbf127471885de8bef2f24af145e190be))) (q (ReplayFast.packedGroup 6 0x2ee218ec295004e30cc2348bb6840b2edc3068d6680af015c0c341e18c222db20c7d21b1751015e02b818f039704cc1a780f10afd063e02b812d024e0be4341942f1d46262c48d8987240219b441981330d02396c14a923508c2072c0d281d52dca1a1c2d2818f23a613ac76d85a718bd07563058c6483971f5c341882f22aa072c6128c1d0f86284420f83e71815072e2518859189a31242118c50824f12dc1c594cf087a072caf686c5024d015e02b820500c222947d081d5282e5b9417c81e116d605163bc814485f319b44d941d58d06015c419820500c218747d088a503aa0c7494187792301081611c805683ab0754030860b29de442c5f241d58cda128c0d3405780ae0814a8481d5114a0184341882f0cda2fbc24282f90abe1f5c7d0861d0832460a0eac23701660e4a02bc2052326015c0ea8b73090a19b4984898d11f249b421a837516bd075610284a301f204cc34085b503aa4d3c93e876f0c9a25da02bc2050946015a102c683105e1cdc013915504090e4e452806117d22dcc5f985a709060e4a1cbd4b1072d0e4e33587ec84731a0c11c431d8cda2dac5b085a710f90be68e78b6a85c7124c72d834f08d65cea0ecc4830ca61dc485b854f248d015e07c849302661a0429d85b5269e1eec38a81d503b24c2c3c083750c6a0c344d693f502f613ec02b844b28bd0a5609992350386072414a412da38e501c07780e302590b3e17c819505f20734050821c852b0c742bf42058d0204cc251853b0b6a167c3b7820483ff194c33692372c423d140ff973e840b130c1c988ee830f061c6a28187052a0812150c2cf1d810a561be8157052a5204341825713020e9a14ac37d02ae182c004868304ae22941508bb50c9e2732102c18706fa055c30597651ad5061e1028187167108160c3820505c60df40ab905d106e22945e185a92eba0a5412842e389460b8c0ab866b0c16069c1cd8c3d0c9e0e9e167975887371a0c77442e3987e194c8c78d0e840b061c1028b3d09464a045324205830e128c10281570cd60b8c305839b0fee542492784851b1d0e6e1d3894911f248ec262843717950b8e33584a30c16069c7398c44840b061c171839b25c6162447b891b0e5e08121cdc18707350e9e335860b1f22363a1cdd2e3064622f41c3c6511b1d0c8e3978bca85c7061c17182e78e5e3112171c653231e02cc68a42cf859e24f216fd5fb034e493c2408b008597182c044418786fa061c16594810d06095cb7281570946076a165c2cb06f90b462d48be28597002415ac68310661c2a12bc6610ec21b520edd75913fe24f20c3c1db030e0df405a872f02ae19ac57e89a90c45076e0c38b572bf602ca0c3c18703b6128c12b8a650f4602d4b3d82b484af471c31791b91d7a5424a038683016a59cc417837708820ad48fa9577002248941ed8d210a1e36920edc18703b6055c12b84a30ca219ac24282ca84af095c20884c511de0b3e8cc86bc83b7061c2519155098623bc8cc81db0d7a053a0edc1cd0946455426188f7123623bc8cc866d104e1dbcb4b81db0d1618242d2856c830f0b3c341882f030e1c2a167c683094620bc16780090e150b3e3419155098623bc8cc82cf284a22d2167c66d22aa130c4779199104e1dbc26480608597182c92742b788360b9215ad2d52cd2284a148c7cd1c9909d6329848313ed095e63484830b1223bc8cc971b1de21ef47218daa845b3bc45a0420587b21fdc6c441dba2aa5a5c92741c1adda5c6447785a923323bc46cf41a98d063a641b5864d0e7e1b520d3c6531e79061e03085d12982018415b81db05cd00ee01d8dbc827f129491d88ef11e2467412a87dd04a5036625280758cb25d8a01dc03b1b1901b62da94450a2e059a01dc0691baa01b403a8375232614fc26288f1111e0364253803a81b3240c633403b898a23c44ba888f00da00ec03a837106ea11fc034883101b204fc27a8a770e7e422c54985b520bd04fea17832281b35ad45b840d799e235a437e8da880eb00ec03a84270852035c1b981311d02105206bc42900da035c09f8bbb01b22eaa06bc0d71a0a568c61340d78852035c06cc4a324760e6c47840d784960eac93a407584ae34da01dc03b06ea0dcc215955b08fe12fc4788d691a6e1d3c18186248077129c01d807506e20f9465d403b894e036401d9018819b12d4522403b80da0de40668237094e11fc26188f111de46742a181470456154433a825304aa33c469b88d911921d3c01d8624819b129c0668c85107a301a066c0cd107a34da066c47f098623bc8cc806d019a035c613407588fe01b421380750cc641fa01dc305007503662138cf080770fbc40080370076178206bc47f098623c4115855111b22324477919d0dea3f7c7cb874f0c3e305431283ef100209541828037007605ac43d818680eb3054b6284c280db01a40368d931b0e35fc32a8291038101b603480d900da01d41b883731586332c67c8ce919de035c24382b480eb01a441880d900da01d41ba81a715863d840d484291a5236dc6ad8dc3040a121ca30830309620fa20d4c069158606a46988dcf1b6e277c6b184a72dea0c0c31288f0835301a456181a9045a370c6b884a7265a1b8a116c069158606a42458655059e202c4b9897f11f25bd46948d5b14f6366a0d4c275059501b615f806901b2035c0368d931b0e) (q (ReplayFast.packedGroup 6 0x4ae152831f00ae0dac077827f025612bc33782790c120ce424184c311de467412a918b021e06941ee4339895e0ce462e875318d10ce633784af256e1324087876f04aa22748ce88d511de5e1a13cc4af2d2e084433781a7297a188c881810f07622dca095c66f067231540958db30d9e36fa095c5b50c12552c19484f7015a4adc297812f025609e219cc2a506720eae32986488673316c328864884ff0c7c02b82a506d603bc19c82a5095e19bc1d5806104fe120c26188ef233a09548c5810f076306942a3427fadca09fc62e43ab854a0e4e257866f06ee043c12a889f13163a8a1bbc67d0ffa198434d4339854a0c7c02b836b01de0ce40c2827f1b650ce6341866118aa0ce430485b50daa552c26484f7015a17ac29a43398ca619843fe84af0da653b218fc057054a0dac077831f05f2300a18fc057195103be19c866f01de0c7c0138ec5114a2f945ee8f4b129223e44368375172d03be19c868301de0ddc41a8dbb0726501c75e80c30ed243d449a8d3d0b0e37321c9cbeb1a6a201c6e943779b7652042c28bea867332e4077831f9d8a0dda077c3770652064ca0380ef01c60ce44658097063e0de21bbc02700c10dae3d0808886d3194c14c42a580d6351214cd0232eb1073e2d3894c81570e2c24a8193280e073c055427989ca00aa11cc60b029d01ae03586510166355a088c065022208ea035c23900d6182c6b3406b80ae01ac11c8c8b0cde0da46ae84a504f235bc24a819312ce2cd470f8ec505160a64152436980d60da43379481094a069c619436980d652046ac8c2f063b408c760423980ae322c11c8d6a84f3069c61c423980d608e46ab827906d2051ca4096f10456357c61985a70f9e1fa4bb742798c121a0c41984970cc2206c40c875704860c7412ec43d03a61f44205871d0c0508e603582390f42520433796f10d12252447c893f111e24f48ce85cf03da097413c94bd231621b4032836b231a5bec2cb816b006e02dc0df8375110628d441d436b86ea303213cc66f0d1224f48ce84b329ae3944af18d4d0f7a069421e81f708160dd4887425d8cde5bc4344894911f2097425281a704f109766aa8c2f0e5a33fa11cc683106601ac24b866104ae206c40c875704860df4a40836b094a19bc12e893d129223e43c9886d0472331421e84d686d7061425982a086d300246ab8b331abe1164680431d8cde355c6a7841f06d108e611c859704f101ae0358d44862714ec171c67d0fa90ab63fe846685531cfc11f42a59aba1e4c683423984723532150d7310e1e53b2145c6511ad5097634480998ca630ca035c057013201ac6ab8bb7055a0a2c33784a504b90a2ebb28c9084bb26846b5406b872619842e38661092e1ff434188330daa2064156875d0eae1eb412186f705160974758870b21c616942e785010a76433caff85f109da0d2478590531226004484f806b11720f8c154428b8ffa322c5db965d08ce359a12ec2ad0d1a24f449f8949233a223c47c8d5712de462c12e88fd04f31e4c60c425d8f262e7211cc79319f908463288e94840b1774008409986fa1a0c0ab809900120f8204cc5cf0409015e02b80991aad029632980a4841b061c61d409980ae02646bd40b5879649bc02c40a58b5a131a04cc057013202940938683106650bc3eb81a90cda12c4412898b1236261c9009235034a396c230846b052a50bc099812d2ce206148c18687041a084c10885a50afe0f1417192892efa02d4254853083531f0c4ce40b5896236d41d88d26814b026402b8b47016a12c4052818702ad029625880b5014a02240c3c65303b5029605a84b10ca60ca40e683770882061c25b94cf1c860a9418987bd014a51ac72841879b2e3494a268fa9298d02f62b08088816b315405a819326f218bc8dc80bd028b04f404440bd892a532c364846b05160dda04cc057013202f45ed88a5004e315205ec09900ae02f4341814516d22bcc33286d50e7e0daa0a2c0bd028a06a4583414584f2229205ecbdb0f42053c30896e90179026604c8057028a2f6c11c88a4828b015c0a288a50cda2f845ec8491239d051602b8bdb013212c432985b504ba1dbc4bb4099828a229457b866d00c202640ab8be5175216a4a614145828a12c43298fa1030d05160048653028a3a6459441878ef248da0a2c3030cda4adc3bc89aa8133182c32980bc80af015c0a2818701320a840c38099028a015c329942f28260a546a38d411a8604ee3e685a7027502660a28057094e061c5d788a5063a30aca4e91931a96026467d431d894e061c24181ff05e31dbc34242a1839230aa12ec13304b9051602b818705420be418e942f05e20724327814518810c760c382950543015c0c382a1063a01844528bc3178e193c0a2c60b0f86051218ec4a3063a1a0c419949d1c5e2d9460d84370cda1de42409620863b0c741d542a180ae194c1508061114a2f1c1e9c60b01790bc661e81c982661a0472d923508c2070c0e483390df61c0c17843b59cb611b491a8e6f288a115a1d8c66d0ef21d44a3f43ab80ba04cc34085b5269e31145b28c410ede19447b5431d82664ada150c4a300ae061c09986810b6a4d3c3b7848303fe2f1202bc18700ae0a8418e812d18650c7618e8393914a2eda14cc8f111ee25d448d975905323582150c31d0542049ca1789288543018445282050542) (ReplayFast.packedGroup 6 0x359c0a98dba81d708a407581931a36353c8858d9e83273bc48ca891e8313486402b932d18960624a178c6483133bc44c688f9123e3152075d219265a355c6cb80eb2bf905b620982e482574d145a0833d0459047e90c8c3281e720cc40c920b0dd61bfa075cd251216365a051c0f30b7e028c0b340cd8ea2169c1aa8686803f0e6400f8057001a19ac07580cd04fe173cb70811f0d110336075818f019a56b4b4b40eb8732007c02b812b01d6063ca408c02825703ac1cc801f001a01ac0c79481019a061461196ed2e6623ba08fc93d2332470c03540eb8ca60e6400f800d07a601aa066c399003e0034053806a8157194c053c4af03b5026e1888198803f063c053809b0156064c70780cd01d6007c90c8683106a1da487a811f06e624e208fc18f0326383c47b891b023e1864377411f84fe5b847cf8cc08137486400f80cd04fe03ac0c780a7032612541c08441023e04ac250809b19024764b708f9f011104ae13f80b31949026e90c80a7003e03ac0668381013604ac640409b831e1104304809b088904ae25091d904fe3b4a075c01f08d1026e1948193092a5304331824901d603f4465809a823f0e2c3cc89ca803f029c0c7801f023e12cc0959671059652048e3864d02da02ae21e80aa82db182cbb188988257007c08f8609031e029c0c9849506521bbc1c084410ed604ac240816d0cc6092407e81d1013505b60b6864f049a367a0b6c4b30cde09344fb8b408137026c110412b803e063c30480a70dde047c33781d31b7e08245a3411f8c12063c053819301621bbc3478380803f029c0c7801f023e03340df818902d9047e0c780a7023e007e066801f2b5a04aa00fc66f031e5ba4344893d127e46744ba84b31ca2578c3de81a5003e11e43cd41d3a902063a08fc0cd0312047a0dfc6511a7106261088d38823f063cb7484b32e6e0ebc72840cd831e5204053d219023e320408f80cd1846029c058c60b1a69029e05884970ffa063c1948189071610f4a2d83cb046a074c053802a8313047c68d8729023e34920b6c2991a4d0336066811f1845033608f80b1092e0334241866f0ca61a244a488f91e12104449f888f231a5bec01b94bd016e24f48ce918b02d605ec0d2806514f212941a08399031e07b42ea816d0b9e062412e416d837e220c41d826702d909765278500819b19bc3298689127a047c0c7825d019a5c9a12ec0b1023e194c0c79737092e1ff41c5843d096a0f2c291894b2b2e0a6a08fd219023e300c90c811f0162063c341839d09561824b7082711962198441986d50eae242412e96ed11de466418744ab873a486408f84a9867208e21ced219023e32a2159c5a7164106261c584b52542007c1598404823f0e7408f84a5031e59d447791990d7a51347898c65075e312a08fc39d06820e640c781ed018f29e432984a50cde59d44d688ef11e24674447918b04aa5d14032816b01aa031c0c4811f10ce21ea1cecc55073a194c337872d074a12a4b3884671b6512a61c08b4d0966076c3b58b5316821c6495b439d8ca619bc1a094c50d1224f449f919d111e5d14b8f80d5153e1a42066c38b087a0332095c48125b502c609580b12d2e02cc692412b9a7202c6b4b80b1016604ac23440b1825602c4b4b9219195e08e6336839c825704ac05896970cde1a244a488f90f2636fa095c0b12d2e19bc3888688816302c490c8cbd01625a5c90c80b3195102c6058969718d202cc62a40b1847202c425481350c12182c0958dd2895312a406c9670895304d4304812b8b721442058c3810ed619bc304818f16820e0405884ab08822d5c09591d4847312a426b84ed0472135cb4b853d0a7d08e60a3823909ae5a5ca5b866f09d514fe62d85ad2e3114f633782088a470aac2be44a9ad2e148c3378689129223e427687930951148e90c866d2d2e1a2449f888f197a300c9e28c808a03578c01a951a83ab182c0ea83a51a6913b66928a79184513aea61888f0b4a133a26bd219197a320460194c7112e25fc23c44c7878e00141e544a99a4a531462a4469a43232a21cec4a7073911166588cbd195232044aa8b16859b0b342fd8fae859b0b345569122859b0b34547914887970e2ca2d85e9046b08d434b40a78c32029c110436da46e3944a76885b22050c3ea268ca0856b16d49e1418f888a018415a412988360db2073c0610796063c5b740c1861e04a429e80e70181119e09a92b6843f1abc358821e88bb117495b44458d0620cc3858399088a0f92231c5b10a69117633e853b0bfd115e1c58725000a0f1a0ffc4a703fd110e80e893e882b1054015442d8d0237c220dc5cf02791066246865304750b462d382d115e905de00a8176882b0c3c9e043fb85ee09021f7c65117dd0fa665e847919010f9e32781da87cb00341f1c5cf05690f8632796eb0b522c5a129c6cd05490446088825287bb227c4c5948887b702843a443cb914a2f921d8c4830902308a1d5c6510ca630221ced24f034e278a19cc65318050c7e3458f4b120909fe3288cbc83f31de452a412b92e625f48ce887104a615acb13411b8e9e123c1ce40ef8ef218b2006c2a506d6015c077831f025609fc257866f0672075432981f9090626b426188ef11e24674447825523165bec08c811b02d600dc565800c867309fc257866f034e319213fcc572ce20eaa13cc8a517b9))))) (q (q (q (ReplayFast.packedGroup 6 0x32a2066c093014a2d1a05ec72f1a29024e0d080fd009e320406680fd0126013c05281a1190200a4331822f0d0620cc05e94631eae23bc3ae8152817b129405e4153803e46748cc8153034f0224079c53b0dfd0336252866f003e429c0df89f6812703f4027893d129223e406681a7233203f405280290cc608bc24e801f0d0614ec0798089110e024a0d3c4a5129223e400f90a7098503364a488f90199068607e80a5165103f605280fd034219bc252879311de46742f182548343191c044415383a63b5207ec04f01fa13ba095c0b3197903f60528029009e007c64b849d0a76198c117868301e608b205cc66d017103be07e83ec8173129c1b040a58052020e71884651c1e062c18380f7288a0d6c03640298052349405c80290106043c0528b47009e020c014810f026a19b407784b304aa227446a80231aad03be0778c8681733154014c083021e02e424180290cde4682014c04f00523202066c01f068a31ea014c0290172194c02784a7112a2c5a014c083005219bc08784a504aa467447796ed017b5a4c0e44029818e013c05c80bd010604d406684a700525a4a066c01f18f6325488582a4805323c44478028818f013c64040bd8172020c0278c81026a013c066834511de23dc468891b0ca6043c645975909460c0c1a88cb90ede132205cc083021e007c0d3866f094a09548ce88ef0f265a4c60d4083817a349406380bd010602e433783a5168d02e605e80b8818f013c05e8bff01060e040c28b07282a30bc259866f0b5a1a2c726893d0f7a4674af180c7034a054a063d199038102f605e80c7009e276c53c8c80818f04ac05e8083003e031c592866f090620542528653135a130c0c1817f11de23c41069740818f07b406384a50cde120c32982290399031e3378483018d04ae0418220817b013c09580bd0472068411d84812dca5e0a11dc01f183628ac6104239980211645fc412b810604ac6ff92b7011108b66ff8088817b013c0418aff094a19bc58095fb0f2623bc16f9719233a466430485a523165c6c2ed80bc8443013c58b42118cde194c344864901a905ae090834b260d035649e919d2bc624fc4478653091a1064ba280d502d608368ce822b03ab12cc13485008387194c3278c008173013c65440838172013c0e181d501062ffc63e8ca71326321a0eac1c3017207540c286491aad070e05c804f038632a4041cc551a4a020c6d941c38172070c0ead2b72ce1074e31f95e283870d0405c8185028e013c00f81c3195219bc344893d127e46744478d7b153e3494495975701aa05fc28041c3817206140278bff0966070a0e4c01f1a1d06667108dc8832719bc79d4189894a23b205cc1890326066405c89631a5902e605c818903265b940cc81c90906129433781470f2609c447788f1135a4674447817b030605fc8c58255047a2ac40d28035015a08842a383411b8a0de49f4843f1b3d0726241801f039221dc68641c9803e09c46c14199adca066423f81c910ee30820e4d1dd0cde3d2c62e4199803e30f443f8c1a8327062405c81930332072424184a52b4e1294337919d2332462cb8d88270bb61dbc4de8d34839306240c981c90906194c252866f0456051c0e6c79311de23c44d6919d111e060c0bf918b04aa08f42a888150069072600f8d0f090619bc0f680c7902a031a0ccc4830ca61294337898f22061a2420881a5127e223c9d4823a832702e40c484a50cde04ac611879311de46748cc85b523165c6c41381a50f7a1dbc2b38198819b013c06641898312013c0c981a7809e300a0c9cc8104e232c20c4c189009e4adcb7040cd803e325a05cc19301725b94304804f034e19bc344893f111e0334692921b1b65033630480b92dca013c0c981a7019a192461740cd832602e4b72866f18a6307c0668373181d0706a268c46834f2ffc63e82b3194d033630480cc832702e4b728609032619bc2528689129223e4b498609034e04aa0b6c47f0cda129c79d40b9817218240a3804f02da07040c2866d0d1224f449f919d111e32a411584b303921224bab892b04d200dc0bf86490a01072625981850c12070e15081db18ad070630481930cde12940d3866f0b4a308c3c988ef105206666ff8c64832718240c4c04f095105b600f804f0c1205b46498185096648dc3b789bd041a35f20b6c609009e04ac329848325b608e2095c01f187d02e62da826c81271af4685408f960a37fc583404f831248640c9808f025602e400f87b500ae1a0c41780930112073402740b980ae2ca45a68b3316ae12c41f984231682534c0444093831248640c9866d0126015c00f93450172349468d90a702d902e6a8481c11b66523c6df40939a02357c0498d6a809f1b240c880b9009e4b720c9c08f031205e600f86830b8901e61838079038623941774079897213cc2ae818b00f218e40bc41898fee023a095c1c9011d03ae8f18dbe811f0624047921901d619b44f48d251aae531ca6194c5096204ac44640eb83124864047865301d62ccc5948b4709625bb433688ef05be5c84095d1990c1216942b0408f831204ac336808f1a6a0754a62408fa68a064c0478d1a832719b4524412ba432015c0c4822901d62ccc5a9812b1651062600f8c3f1846121c3368c55243220546194153887e52a2075d32d03124864a17822900ae0a540758da71a6a) (q (ReplayFast.packedGroup 6 0x29c08c8029191616b4751898b1706246c732411999163a6482e8338814f19b4001805b063e24f48cc9309191501ae58b8003800601ac09182cb00d61b345a680a716ae1cbc5a340a7803e1a0c12b4003814e000c08c866f054a12cc14589991aad04660e786610ffa04640ab80290006029c0d680990626359a0d6c157005216b4152866f0d1624fc44781ad1866538c1d28b9c835b055c0148089023719843fe83128233259c00140a7a82a000a024c60b02ad000e59980031671010eafd81da8007073c00184af0cde4c244c5889f04aa043c95b8b528007073c2a180a716ae00063288137091612bc337822b26121de408d8e910c9226144c3898b23322a544cb85db0bb2174c4ba8551036a06cc02487470e821e2446b8809023214e446187a50f0e217443288451202239c00184db0e120d0c14f887900020e841cf8042814f19bc9848779131a2a5447c81ad014e57ec13c905d15d65bb457941cf85be50540e7806105ca22a46b042e580c2068404442df80c22d4c16f81cf11510b7eb7384af00c2076c5a942d1abca2c4a11ac493087a08d40e0838b05d2516c23740858cde04a40068147094626e45e586512ec6021409f873f047e2d92165d0d10b5a467449e93fc8567302413a8b1a85471944214971311010a8600c80288537464c0144279a0ba00a2136cb69051e2f62030c061001200a2133c157005109763638b1a84a7063c577401984ba062c2eb8253003207d212ec96d054611ac24c824112c20912129c6810322062c2eb826f0e050936b2c8d2284931f0cb71423d911e24aa0c0c18118a908eea4e80e0847310a4b8941778ffa19840bb40c78732173c00680c6844318343358689129223e47ae813720922ffa106d49d0251077e6ff965d1951074e5b18f511779072e996841a82a7054c5d141c980ba04a20d0c64f053104a6006812901c212cc0d0800d031e018407081c9178637fc5f241c9801a01840708beb0c9e0a6409441bf88fe20520d0cbd907ce06fa094c00d025203840c78b7b16fe01846ff8b8482a737fc5d44129801a0184070932d0251031e341932d1066111c12887c32cc5003601483710019008601081a0806f122449f91ad129100360a9800d006e0a9406381231af6120c095c66f102900de00684b3006e054c0148d5729121b344c28db312ea0e14075403782a6122433781ed028e221c21580e911de23c44da888f006d031e25981c8801b054c01480c7054a04ac00684b1039104ae09582f91925031e0e5849f03a6054c2538e5b018d072e0e981530052077c0e580c7990e32bc06391e283bf074c0a9865308565ad49c680c30b720ed465e41d382a600a434188331c5e12242dc81cd191619b440a86cd194d07361a780f1076907260c3815281d319bc25281c8806f46648ce865304521224495975704d202dc01b817f01d200d20e4c42b2a89068622085e90e0d056e072851682a700a40a980f5093209044b6818b00520394015812f0afd054e62a81a102a6056c337847f039220543978c3882b700a4337847f03920e140ad87eb1e95056e40a8c3082a707340a983ab052a5aaa0a9c1cd0c9e06840e481531802056c4c041cd8392073401481cb17f60ee460441cd834211fc25381cd0b4e5c920e6c1a1039200a41c28c011862056e0ad8ea28343073417381cd03920a940d09697077231b432441cd839a072412941cd80520e1462e41c986e200a20e0c43d079505de14a8176837f018413c41bd89460d3206fc49901bd069e1688040800b0014198407b8d7601ea0d0c5cf0019049e2688126833308cc18d4193854a35220c4c1ed031d05e61cc83e482470e64006406b873201aa072c0e50aad03860f688a481bf08bc091400381c2000c06f415b88fe263447c81bd265a31220a9c385005104ae1b88056819b5644260407f80fe4902063d1f11d45024e1048d8e80fb1ef4a5a404f8cde110c3444029805234940148093003e1a0c03e80cd009d02c6bad8ca8814b20d487f407d8052024c6d9404f8ed220d43a887b503be461a024c4b329da176c9fd402982f20294337802903123d2a014c64f00520294252866f009e007c59285a900921a2c152893d1292466447c886d198e5134684843f055601f2014c0a5009e00a40e48e211a7100a601480a5009e024c696864f018e056c23f84a50cde02c479d40c7809e0722052c0c7009f013c33781790c9e0294095801f032612040a9888711ee246c34585a5094a23bc8ce8255021e462c0d291990c1210acb10971b0ede13320c9c6ad1671013e0958179009e007c0c9834511ee246c1f041938c9e143c587412b82f204ac327887e8257064c0bc864f009e04aa0c9c029014a024c0add49b23fa100404b94e101c6232c0c586c30c32246442384ff0a5e14cc0ad86f905d647da0bcc01f009e024c0668cb10332360a0a9c481094a064a07ec5a91961029600f8683014a033441787b521fe1ea46e940cd812605e401440a5803e024c07e804f019a029207ec64f1bfe360a066c4810c164b6a052c66d00b65b84344894911f20e9c1a28c988127024c05286831066007c0ef88ea814b1a0c41980cd01260294014801f28c63d5c07e875d0cc608bc2d6868d034e173cb3840fd81fa24f401486831066518c3ae8f57003e0294331822f1ff2069a07ec04f0126) (ReplayFast.packedGroup 6 0x31ea02dc009006206246c7803101c214ec01a8663031207b43fe82e3006202243068ed500620624004893d233a2adc6494035801200c40c48b38801300d423f80310852038400080090cda58843b78555006a19b4018842908fe58843b78009031203840f680010d0601ac418805b097204c412c8e311c1e42cc0b8846509c21ec40f3405b80d600c401a805b197a0a8c65c406b841a002602d803508fe00c421480e10cc608bc000866d20925884478876f12ea01ac004808f07d219fc29d8ed70286167cb028ad10b05023e018806b031203840f6811a80d708b401a405b806219bc01a842908fe3c244779199094a551408789b5034a0624000868310665884a29876f0f7a07b44d390b32a72111a02bc123006100d601a81ad006100d601a8dbf0062051c02b808923fa00c40708663031208bc34188331eae518c3ae85650dfd015e0f683e2806b00d401880e1039e2d1a01ac03101c2385c01a8d9d293a2cfa01ac035168e00c40708001018204c405182d6806b077c018c057006a016c0358035094e015c336803107de2662035c18f0645016e01880350cda015c02d8be104122e8a02dd1930062051c030803500ae1a0c415870a80af00c42d6805b00ae00d4018814700c20224253818f1bfe076c3278bc280af00c402b85ad00b71a0c4eb4057800248640188147006a069c018814700c2022401a88a916fd014e90c8000806b00c4029829b006a129c0008029128e016c0ed8002806b00a48c9803500ad018e653973d20020f6202bc0010052251c02d80030cd60c2424c822f01fa1a2c6538caf127a24fc450874d233225d464988052e7a10f43d18456806b0a6c0008029128e016c001866b01fa00d416e868a80a700c44b3800280870a640014035800200a41848683096a00d4357883301bd00d681a86650612126411784b5033224ec1a98849057a0ac40a083c2806300d4018800d07de2f6c0598bee80632bdc01a8043000200a44a3822f0d0620bc001866b0052182c4d48689127a3acc0184043806a000401489470006097425989a903b500d6106803504a61ff411780010052000c4a3874b006224f430596e71da500c6000919d233200c41b3975b161d00d61cc849d0cca00041a0868300860034094921901ee387c09a8385055a20cca5584e102a6014c7d0861d228248e495e8fef2036098c13d8169006a41c2021c3990cca08bc34188331eae518c375806b02ae2d4c07985c480631af41684003805200340ab400180c6023c03180030132010c070866d0002015c05380ab02661a143b780cd006202746ab40cd81c20ddc6b340ab965e547458140a78006026400080571eba220411c8c2e80c700040e4836b0002010c336800300ae1834031828b1aae129c44d40638002010c070905d03920df2021c04300c6023e00180990002015c6ab866d094e2662031c04300060004031808f165e1cbc59a408f80ae0034094868517661dbc0e940638006000402b806303960462031c0030002018c006812902660ddc5dc40638006099c5764043800600041508bb68007000c2b4804280bb24fc4a4888f11f2538c8248c548087000c336800100ae3ca43418833000607b400080570732010c02e806318c9017600080570732072c047404380060384000805700ba01ac1b54003819a2f6c0018043028e00a40ab800100ae37fc053802907365ba474c40a7828e00a40ab800100ae37fc0a3802902ae12c40c383e718a5010e001800100ae010c05380ab020a1a143b78bdb1ea22db2082c00300862bda055c4b10cda04a457a8ae503b22bca053c0030086000405380ab019b19b400081bf00ad02ae02b8af317c2031c099837717b9029e258812900c2029c5a94043896200340218028800700043368057037e0a845ed40018002322c0008003001a05e464b866d037e32a2042c00d170500060018001015604a42da86510966021493c82a50916359c267888f12ea4a6c40582a9186502ae00082a50cde02ac7948003000202ac0668c330252359c1568d6a819b0a945148d56815700040018085801a2eda000c003001a05e40558085000204a42da8651026e0414267888f2c4e1de432481f3152900060068179178a003400089c7019902160558003010a00340bc8857187e194409b812b090a35ea042c00d02f2200c0da800d010a2f020dac00d091600045b6812b825216d4328823f0e7e202c4ba8f1b099e36ea000c1290a86051c00040ab800604ac329800d02f204a405585b5036a2fbc08284cf111e4a6c6c741b5825200340bc81b5072604166c594e3020a22320dac129001a2fac1bb810f07ba546a095c12b000600340da8c6518d20e4c09441b5836a2db2095c0030cde00340bc812b04aa09e413f8291001a05e4094881508a6560408783771b1d0a46257866f025211fc21496210e1e551213fcd8b0cde06fa13cc66f0252003413c82ad037e021213cc1bf178d09560958129039f36ec1568dbe825700340e781b502520034095847f09022e7c1c28bca839f2f6c0dad327113e262c8e141b398022ff42d482908087010c0ab41ad8ca219b422a4123a326038208ccdff165d029e07083e715e901ae6ff8b468007029c001806b02ae322c75184b10ef2262465c8c8111aa178c966406b80d6000c08c827f1d32322a08cc00300d6))) (q (ReplayFast.packedGroup 6 0x33d2063c00119a103160008c76817b000467040b9800233a2059c00119f102c60008c588157000463040a78002319a052c0011829028e0008cee813b000457d409b8002358a04cc001186d024e0008d5a812319d42b14085889a1a4c03ec5f3203d01e6298869d0a6500c632f91c7006101ae30a86770a39001e3fb853b0cbe3b2c00393cd04be10b4040930f0489018e0ba94b308c2247413740618b6e24da02ec4831cd5016e32f937880af000406b4049800234ec8e18d04808b3ce44778f411b8900fe07c8e348077196c50e4037800200ea018c9cf006e00c40008f7e806f20bc018c49d0cca00c4044861910663d5ca3194d123d21bac0cd89310f6d00664e7803700ae000400c803716b62cec5a584a70092184c5a74037806202240228833012200fa00cc01900021ed473480a48033000400180092936062c8fe81f50062022402280191ad2000465d8503022e016c0fb85ef11de104401b405b800259144e18001032604546a94037800221b4443819319b2045c03e93fa8063000401b94a30061015e0008ef2806f273c00080371b19014e0008cf0809f000469b40498002200c41a80c500f22c642528fed23262caa021c4f9013500de6ff8002806b00040864031821a002200fc0011bf10056000958e801b00046ea400980022d52001cdbd0003000490c80090ca202cc00f8015031e003401a80090ca2000c589804f1939007e0048015031e194402140098062005400f818f00121a0c00680030cd600d401b804904ae329465784ad0565012600a818f006a194c001866b0092129c13a8015031e003401a804900062c4409d8b14809300540c78003001a018c5894037806200540c78369000500d60008015003e0c240c784930d0600a44188eb11d661c92018c015031e000c006801f00020024341803118122ffc57f802904ae129c0e181b28063005400f818f0002002434180032bf200c412b88312b063142018c009002a063c00195f9006206846244031802a063c001866b003e002400084b5071610f40148a450e7a318a014c7fd033208d200ac0290092124401a8037006204a400a86850ede07fc6bd4049806a00dc0148031025200540248d8109060bc40ff4049806e00c40948177000100de01b8015192d00de01b80310252119c00040378052194c01a81370062051c00a800106e234443088210806b00c40068015178900c63368015005200c459c83a50092343a018c0150062014c64b4031806200a4329866d0d12005409b8157006a53146874035802a00041a080d5164900c60188029002a094c4f48bc08063005401486530cda1a2449e919900063bc401880012ace0c7458789e9195100c66b989e9166d00a600a8009187d005600a8037005200540188157006a19b41c783a50e25013e25687cd0b5a393201bc129001a00042338fa0805300a400a40358062000c00a800903c100c630580148053182c00140158062194c3368689127e223ca7180150052535c0068bcd04a23b92018c029002a00d400480010062013c01b86f3067100de1008036809f00040048e47006f2ff4379813d189900d60148147006a19bc11580010682194c244804f0d12060c0bf893d127e00dc11e40358052005401a950f0012312a00ac02900020d040a3866d002a08a432984890d1224f449f888f12565d5c0c1817f006e538c0068085018e1bcc5f54037a33a0752018c00d001200045ae80c70de62dba00ac0150cda00a400680092d2e05b40188688802b00540148001006e266c02d4037802a00a401b812900ae002419c816d17fd015e02d84b30cda10c402b847f121e03a4286962080b700246324015805200dc0948661000200540048221030a28a419c4037805200d600680608063002402e8b688053002401896970cda1a2449f8949111e23e401a94e300522fbc8dd866717b500a600480312d2e19b4344803509120004014805b094e02e401b842706de33ca02dc00900625a5c3368689127e00d44ba80ea806b19b40048031006a2db442a8c68806b0024b4b80010052015c23f80b9084e0dbc01a4031801219b4018841b0006016c035847f01265bd405c88f72bf6246c76a4093885209da035c009030a0024018841b0cda016ca6b8c4a80af002462a40318cda0024018800300b6015c0b695fb16da10a44e9405b82ae000c00486530d1224fc44794e32eae238ca628ba680af00240c2803100b6015a030c00916d9016e33686891282222c0018009000202245b494d3030232a426e84b306da0aac607405780122c2a018cdff0062015c7ae8bda80af00c40048001030a2da490c8220806300c41cd8028806b0024608403180125b943368689127e223c01a8dff00125b943368689127e223c018803581c20024001815701cd00c60188061027900c600496e50cda1a2449f888f127a46640708001168e09b4ab380b08013016c0188009031200d41c3805725c622f202dc009006206246bd4035806208ec029800900620624070805b100601ac8c98035017a19b4049406b80b600d403580310312002402d80350cda0384104919318f501ae32880090062062409b81570a7a342a02dc00900620384331818903da016c8c984a7006a01ac044853b0cfa363c047c7fd0fa901ae00480310312183476a893d1292467447c972f2cea) (q (ReplayFast.packedGroup 6 0x3427a874d02ed01de24980e520fe090417b807723a5020e9d088ef233a4c9c0b6408180d20574002837506e20c540a3804101d60434091819b01aa464c07992b7020a020c04081ac810701a40758485265a0adc07e4059800a0dd402c803728460094020819d089a07a202cc4930b720394002837506e2051c0e48069106a028402c8167021e04cc0e6812f07f63e6c87190b3014a40bc0fe81ad01061f849fd40a582f60ef44e280b90166029466681ca80b300140508069106a0dd406180f901ea0cb419990b300d220d4225932d00b2271475882610dad06ee33c8186800b001433c81ba83a3124c19f8e030799073688797550a69072e242959a83930f3c32e882d282104a60e48093095e04a20d4c1a90021071e31993e2838b543c02041bb8b86065630d81868323528c0c6c027008105560aa861f10a504463398110831325943d541878d4e137c350415b8e9e123c250841d2869055e1bd867b0cbe10040c8845b1eb104f6896813c827f1294ab29426824b12b41eb4115886e46ba066c38b098e510a063c41f0f8a5a72048c6150b6e0242062c1c105d100d601a800880ff58c403f88fe817b14ec2d9867908be0d2c2cf40b58b66196c16c8e34815b183c35b40ab8cb6236a051ce3d1bc207bc73040a182ae10dc2188115014200d40c340a183da074c9968437025201a44178dbf086204540f681cb03a602843b581f1012652243bc8985111e25d487d962701620dd406f963728c208fc08c40a1886e10c409481150ed62a543bc8092813b00d404e80692c59020e0798123013a06b403484a5136e03aa036c37f00d220d202bc8311f36453c845402f82a6014c0a0829d072d00560c480ab152e1512002c06901ca00bc00280ad006e20d42dc81cd09260dc41ba8015010617a410d82250142015c944958b2d91015e762853100ae443c01582c7038a01b2050c5e90926147cb5280570e560494abb83c8810701a40178005015a00dc41a85b9039a3b141b88375025e13ec2bf859d01860ccc02c921f05990206339813e80b302e406280a3014a12943b8405781e25ce200ac0e5002a076c1ed4015800a005430c8222802b001401780e500d2232c0788037032a56341468e032b85001601b837506e210f400285b92b8d00160348037106a0dd402c82191d8a084c91a800500ae10f40368015050500161b88037087a01642dc8213246a0864199828d0766059c0ad8233000901660348037106a10f4762837106ea015c0728059041e082ca3885b9039a07ac0368081025e056c09282330c8620d400a80058976001200ac6b3002a45448ae82c31f6d02060348835006e124c1ba80e502ce0ccc14180970dce1b9429783cd01020492036c0cd014a031405e85410171016601b80e500b216e40364059825e057402c406d815a00dc1ba80e50106025c373806d0a5d025e39592712c49020e29a806d89f601662f4821c80af039402b88cb038e07441138213041e19f40178069006e0dd4b9c85b909ee139c0dd855323121d8c39595772cfd015e07280ad006e0dd41b8843d0752186410e86010bd100be07c85b501ca00dc0178195031a0f6c0ad8166805f000c1b88295010601b4017841100ae1cfc06381de805f00dc02c829503c2124c1b880f90b6a039419580b502ce20e43dd8097014218f401740b5806e124c07c80e500d204bc0ae81e7066a0f1405a812483cf0164112803706e20dd42da81e12b8e03e403485790a3e20d4163805283c3124c07c85b5071610f41e28335051a49f48e9815d2d42056a036c059006e124c1b8837501f216d403480b300da0e2c21e83c5066a49f48e992af02ba22ec90f87d880db571c41a806c83bf000406bc4852869031e32c80a680af0dc41ba85b5006e10f4ae38069106a104402c80f9052a49f400186310c9a474c000810f00da37dc3d1970102b659940d2805680db070c84f4059806e0dc41ba80f90b6a0a54072806903be016419a828d24fa15e400186312756142c087812f02b6141c2f49665044a06940e28411001a015e0008485097e015c4774059806e124c1b880f90b6a0a5429d80e5015a059c063812f0af215dc9338059065e18c431a806d1e6259940e284ba818f0dd42848315052a020c1b8910f00d2051c4188283014a02e406280d70166031c33a813e83bf03e42da85950a35076e1948036808f011c10a895083b31ff424b93f5096e19ec118865d07161b0435c87350e761f4cb8e864b237e173420489c1003610ec15c40018002556a034c00100d10106000804083ab000456141d38002551a0e7c0012b5d072e000955c83930004a9a41c380024eca0dfc0012a2d06d60008920836700046d641ad80022e1a0d3c001175506860008d04833700045dd4199800235c20c9c0010b5d063e0008dce83130004637418780022d2a0c2c0011ba1060e0008d5283030004627417f8002366a0bcc0011b6105de0008dc682db000465d415780022fb20a9c0011b5105060008d68827b000469d413b800232fa09bc0011b9504c60008dc08257000465a4129800232b2091c00117bd046e0008dc2823300046db4115800235fa086c00113a904160008bf081fb00045ea40f380022dc2075c00117e903a60008d1e81cf000469f40e1800234c206fc0011a51035e0008a4081ab00045cc40cd8002) (ReplayFast.packedGroup 6 0x441fb8097137633ac02e904f010e3e4a02ec05d20fa152c83c405d8db60a0445188af00ba424c0b7904a80bb152c3c490b880af20e48ff80a28077124c01d405589260efc01dc407105900b600a803d007e4a2400a803d007e00040238699092600b44638060805b00f42498371067e0c340469469000200542dd80c9000200f400a85bb0a0e015c00a85bb02ce04bc0178083011a0ff41ba80010a3e26ec02c8959007a124c19f830d000a00fc020803b0cf2508c0a385990c8200b423983c119d6101c30a805c805b00b4b3f8055034601ec37b927b00da4322046c03d09260cfc23683750002011c28f8005002a00fc02080830d3200bc2dd8059105a20741e085212556185400784d313824aa402b807b00da413c043c1ef204d01ee82681ef204901b63c4878321ad015e7c98f8d0f0a3e5201ec047007a0e14416403d865e0cec00080470e3e00bc1c58493002a16ec1ba808d00f600f423d8e411d0e3a3c10b8e08807b0cd4023808d092600bc1c5807b00da0cec04180150b7600041fa83f707f2004402b90931f86410c83a908f007a4244289951880db01b484386dd20f101b637086df217d015e023802f105a1d6404183f900220fdc1fa8015000a0cd4249838b011a0f340bd807b00820cec000869900760e642dd83d10c120dd41b88315028e0274043815d0a561454103816b0c2a01b4444888b012a1dbc8cc88f3098a015c05280b911460a1c55280391f8d02e6457926902de4a6416290c6814b412c823854d1f7d027638280a51eda02747bd40a5a0fa3f047c190790a9a3ae40da89bb0a2641ea04ec7051eda3dcc7c48f8d0a9a00f46758f8b0a2626ea023c083005e0e2c24980150b760dc418a940f25ca2a0c7468637013a0cec19783350776380c0e892c30dae11ec965807b00220fdc9d590c32116414c84f90ff008e1b7423a8f9a813b00541ba83710b7643d486e87850f12498a02ec05d19c9020e01d80150b760dd41b8809d215642943c487852152487c856403b800a0dd401d8083008210dc672409d810600bc1c58493002a0cd41e3808d281e380a041c077002900ee20880150b76000404180f90a7600ec71a85210a3e0cd496f4083800a10e4020407ba5120f343768e1480db5c0c03d840c80af24946da4015810600bc01b838b00d200141ba837100da02841308eb1216616e400a809d07ea293419b81672eaa015a04ec37106ea01b40418001028e271484f86050b720ccc19a90ed21ba3f6487a85130a9e06d4867408380020dd41b8814702ca05840ae852700da437484f8fd90a2a148486790c3010315340da402f805e0dd400280b8805f00041ba802f0c2a1f5c008807d8f86265202ec05d090601f463c8e6b19ed01f62418c751e1215ec478405d9826305c7b78bf6805f0dd4000807d0a56001422583710b76571c16085bb00fa0004017805d02c2148470e801c80fb0dd4002844b06e216ecae388ff06ea000401783710b76571c002844b00fa01741998335003901f628f92891f3900be03b802f06ea0dc42da95c7000a00dc0cd80d501fa0a7404e402f805e005403bc385120d00be1ba83710b6a571c07c8001000a01dc03e842106ea0dc42da95c7070a464c02c8005005e044c04c402f8252000c2108483097a23bc46888dd02da050400681ab053a13d40178785212501f61ba83710b6a571c07c8001000a054c03bd2131c6a112c19a852111fd01766cf805d00fa0dd41b883a9000a010403b80810226026a040c0010c2a017203ec37519d501761ba8005008201dc02c81e500fa020ca1180811b42312402e8c9e810701a4095818f1ede04da040c00500b20dd4020808303ca0202041c953035632ca040c04100ee1b6203ec005008201641ba83710232338c6aa8d95194e16ec0d5829d2b8e410a03bc077086610846ca407799c6107466e405986e20dd40008059017e508c06e8005246a4cb47e480770082020419981610b76396c230846b28e204cc22580b300fa020c17640818b764cb4052930b2b8a020400840dd817e1854000407782661a042da80f90f7614540b3405980ee00142a180411cb6127c230846b06e24cb41ba923528e204cc00080e5089602fca1185bb086e0164061816101e20ccc13587d70ee209248be808388961a6441680971f3a01f621b844b24a2020c03e40978d96025a02cc0bf06ea4cb40028543008201dc21b85bb2846112c72d849f026600040b385210ae21f5c02c82490ee242842a690a4817f00141ba932d0173112c03481cf2b5501de996923501ca01dc078826b01671f5c0d4408388960f1203bc0770105029609980bf02cd01de000861501ca48d41358371265a0dd4a388133000201a401b883101720a3403b81670a4a0a0a041c133265a00041b880030b76059c28a859d261a06a202cd16d1fd615348af400180b200040b281ba810337143e68d9e800301640ae816102ca021c002837506e20c540a3806901020004125932d246a073ca728831034a01dc7ec909f21ba40342628067038602dc47888f3023a12144ba888b10d2575c101886101b901dea728093017258740bf400186e200540008140802b0dd40294001800601640b2816102ba00dc03b8081274223bc8cc80830002005427b8184802b1eec2ce867d0ede521c09d400186e200042198069002a)))) (q (q (ReplayFast.packedGroup 6 0x22c65886c300ee16ac3a88c8106de322c3bc80690f1d022e3fe806d180641746408053170610dc0b685b30a7601b4601865f1dda32e426492b71d961dbc2c9810f11be322a03bc0531706009c58b8eed197201b46018437098a23d4426816d19621b0c2d5879100d316dc27b86150e4214b2029c027162e01dc0b6404f804e2c5c63a8ca902da013c6408069012e12645c1808b08664e8447a88bf109a014c65e809d196216ac39380b128420b6c061873f04e64e2a029cca9004e2c5c0b68069012e2e0c63a93a111de4664479888b094e10cc045804f190215240298cb10e7e032c85b817b0c3e028c103808f0a5232e2034c04f190232a40348c0280ef025c04f404f804e0c541c04027995205b40138c970b7637fc2b88cb8804f32a4013882d004e05b402794731805009e654809b004e0dcc645402780ee32c4013809f80da300a03bc0011902125c0b6865d0ea201dc1388c0280ef0644123843700ed026e6548c75000232040b6848100da300c0c884330b7615c48d78cb880db01a464084a72cea09c44778cb1233205b4a2b806b197101a62418237094e05b402780010172130c3b088ef11e238d48cc888f0186515cb7d8cb90c3e023a027ccbd090a129c0b684c30a92013a029c16d094e15240808cb0809f42bc6584037826a3b9c71a876f25dd00b6000800d243200dc25396ed11de4664000800d06e600b410f8497071612d490c813508be3b9c3b7871506be0d643be82bd1046090c1ca82c90f7a093c20740378906129c26188ef1e823202016c4970ffa196c2e0838b087a026c0e080a1263e3d942bb8579101a071a006c03700d20004016800d0006009c053400d809e0dcc0168069001a0504001816d02ee12bc2a4404f8002013c034800d0e9e014c393802d02da00dc0428003014e10d42528ee301ae23d43268655109a05dc3c580c101ee1dbc04f806c814f003402780a701b205b205ccc03162e56dc65840b1909e1312052d7670b6e0b4a051c4332b7500ae25b802a806b076401a40a1887a031204fc12f056902760008968813710f406640998316055a04bc14700610256000874a8043006c0104047808e0c62049c047013d023e30a8716811b10cc214841d19a500560d880151725021e8c98040810b0de4000837e810716dc8e9869e81031aa4039407f82d60af4090400f801e004c81581e2806b01a401a4047808e197401a407b8bce189c2f2407781860d72036c49511f5018e26188ef045209a432c96cf11e2223c8ce8f71022204fa02ec43b0fc9001e568800680b3129c4094033864a0c9c019830506ad001e2d993b90cf2197c11780590a76018c00340598a7616cc2f6800680af10846b94019a946006202ac8ef1d11012633c865d0f82012404785910011012633f814904b500ae17983910055011e32e8068807f196c29d8694803f007c12680cf18a5002626c8008803f03440698c228013007c01f8037001100fe0168034807b00f42db8570807b50bc01dc01f001100be3ae8448805b000401680df006e00bc01d80b1004e065c996811902620fc40bf403b805a00bc00080df091e486404991d512e64cb453d817e805b00bc01e84a3007e01d4017803f046e00ec90c800100d200b409e81d5052a069a01fc02f000200dc01e84a3265a011c01f83ad030100fe01b802f004e00fc32a8176807f00dc096803f005e000401e84a3265a011c3a7803b090a202c0ad89732e6606ca023c48500d2308c074812d004e00fc0ea80e1083a1d7a01fc18d01e500f60178037000248640d0803d013204b4013819b013619540ad932d030500f690c8001034200bc03a802f243200040d08037037e049c023403b806e48640178197007600f401f8099008f02847ef403f805e00f401b8197094601d4053403d8002013a01dc619059d00be01780691062046c253800101ce120401b837303320c0c3bc83ad02f212dc21d8127014249b477f80db11dd00be00082e0805b0124bb98c22803b253c42840178926502c85b87a30d7d00560d892d9178100161ea91668003001400a85bb002e000402080f90cb63b22000c017002a16ec0008371003a057428a92bb0b390076016801d002a508c0028375007a06744d180170d5e11341b886b52aea1f62016c01d002a508c0028375007a06744d180170d5e113400083710a561ba435a957511fd005e00e8375000a113400a9423005e01640008371005a147c295872b2a0a185400b870d0082102c01e84d300fd00b600e8375000a00542dd800106e200b401d853106ea001400e80150076005c020837100020164a11802d221e268c226819d007a1ad47ce85f509a60a5a01ec19d010900ee1b88375000a000402c8015284600740168077089a01044d18615033a13a426986b4805b16ec0b0815d0a4e145429092130082268c22685bb028e428484690a31f8a0204852401d802a16ec000837506e20c540a38083008e00f401f802d00aa00ec196801d00ae3f4486a908300ba42ea02bc5bb003a33ac1cc814700ae14ac0b393470bfa1e140c989232462487c85e8aa52109015e2dd801d19d60e64393805680bb24540c94057a102224c85c403b805e00540418047007a01540168005007e0104000871f0d320e2c24983990b760dd418a833f02c2056401d83c100ae4b0c36b847b105a) (q (ReplayFast.packedGroup 6 0xae016803a805350ac01d4003807616dc00140278c2a00ea011d2e50075000e001882d0d4a00ea00ac03b284600640434009804e0052002c03b093250aa001c0030076508c00c836f0d565b62001c03b2846000c0a2803b0c2a00ec00494230032000c2238251012a0d1c002836f0045001604481e50fae0012011c03b2846006432f80230d96052427e40238d8614ca004c03b0cbe5d9c1b7803b0c2a000c289803b0932197c12383330045000e01d84990cbe09141b7803b000603ec8c840038076508c00c92b50076508c00c844d045e12d424c840508ee02a2000c003005200042db8b47093619740048e2f241600dc6d9873f1b7616ac3e1867126ae45fc6ab83490805002601482310006126c32e87fd1006012c02b84b7005618540ee8009008a4c2c95d92cb0f02101c39c93888057200c001865d005200f402580571aae12c45ed849b0ffa36ec3e186710c1e470c18b898719ca212c02d87a3101a51d40568083082235ec39093f507160a2401a8047061650e4157957b0055016e0258d57000600045a3849b0cba20748f2873f0ab236ca02bcd57096200f45ed80031b2e58fc3e28425130e2384900884b0f7236ec30782bb0f6606bc04592ad00be0fac03d87950da201bc0c484f080974864014c04f000600a45ed84b32cba0192014c4b30cea000c014889f1316012a014c00300022d1ca0a8d5700ae223404b8c550966578ca8d810f00b600a46cb81b700cb02446dd405b800619e40008b470cba35ec1478db30a76117c2d991e50ec202ac71a80512d6e016692984fb257d015e00184b30cea4664025d75b011e36ea01ec03d00162d1a01ec04b0006025c62a803d1b7650046cb90f10cba36fcb0695148097000c33d82d521e236cc32e874d1b7d01163e88ae08077002c01d4039807a010201bc6150d3d00ce33884a7232e514a016c0a50b1a1362013c08d00ad003e0058380801b0424005c03700b236ec0078027001a00b400592f902c6012c26288ef2332521c3b780388017016401b800b094a362c76688f3111623c446488ef2332467421480011a6a1204565802d00ce18240f681471fda374c8fe949d29365b640618dc502f605a43a8951b2bc652241038065006500b602c803700160004006805b00d200b403e84a51a6a362c21480451d9900b6007802700b6129403b8069000200dc02c8075009634d479c8dc51ba600b43948da680ef00dc02c8d6700b6003c025894f004d01d603a8d3480d300dc02c8c6480b700dc6dd805980b21854006405980ee0032025c437001500e6006867900b64be40ac804a806f003c013965d0017002c006861b013d002e00580011746003c5bf800d0126170432d803706e62e4c39386790a762a0c09a8069105a167c3dd80af0efe1df439f804711b62f042268509013100de000800b17462ecc181800f16fe027c00680930cea560408780a68017024c00689070002024ca4e83b1006e002c2528675104a263447c9638806f00dc00580930002003401c8bad293a0ec402c4039812600342408059001500de01b8001174d00de242800b094a08ac3a78fed006e0d041818085057e02c405a880f11de23c447a8269110a23244ba884d0f2e289c93580390f4e1f7c14280a30f1502d63f381f881631d3c242835d28ca1f8c968403780160364006803703222db201bc00b094a3fb406c8093001a2d945d780f706e62e3c393967511ea213401b40a38eee1dcc30b400b801a024c5418093001a028c71a84a70002003c5bb8481028e20b43fe949d16ba08a40588b7506e62de405e83030ef2002c087841108564b344608b7b11a60e0c46483de8163024c0068e350cb617047648001001e2ddc240809f057e390421a808502fa46bc5c240a3812614ec0068679013e1704007800102b205843dd8ee70e2a028c05e837306b20d7c5ba80691c8220b481987fd1022052c7ce40a3813e003433c80930b8205643dd865b014502be00680930b821c9c52a876f28f5027e006802501250276643862d18f9024e00680930391026621781388127003430d804080cf024c033800c812719e400640838f8650949f587f280fb003c02740778cee019e058818680471f5c00889bb00f9002e24083030ef2128c77188ef11e246644688a7b1192208c9848023037a1c14315806704ca0a9c43c88b111661e5c435811d001602dc1c4835d064209f43a2892e801f00342dd8083001a396c238809f265a04cc91a9219010a02bc04e816700ee000400794370215020e00680830aea4864042867b105a526ca7091fd10ea5274562809902c202ec07193cd04d605c4b3396d90d8601e4bbe82fb01264d4a058c5bb0019027e33c8231243204cc04f93be81530c2425a8367033d029e2d986790cb61eec05e80a38a0e236a050c38b13960aac265969501524f648d2409f8b664d3c01f802526164a1204ec6150149026e149803f076e172c15e4057802a015c66d841719a9015e96c805681171c8c3e387f88107003432f867b02c6057c7ac4077801a19ec0ca4005874600148b285dd22e100162ec800480db196c05a8d910a0e117a034cf65227a168490640538c2a13dc041404f9952014c5c1816d094e3bb465c804f197a20b42a48cb10c2a4852027c16d00da300c0298b83004e2c5c7768cb9086e131447a884d009e) (ReplayFast.packedGroup 6 0x11c034800b905a0034241800b00ae0454048400b8006003421b84c511e2223c06088ef2332120c0058dc90cb2255c71b9627018605ec0278d83225a129c0488017013e01fc146826e801b36fc05a8db3001601ac00680910c1e255c6bd8025051201746cb8425035e1f24958896b02f61e8c9b9853b017d003601b8ce48017002c6df808d1a49002eb828437098a23c4447809b001601546e4400b886e1314478888f0136023403b8d2c800b028476b400380060014b2e80350075001600180350076000c0188015008200dc002803117b50016bad898d11f212cc3398dff018e1314b7680a3174210445ce8b8b2c5e2e7a001c003010e59740484003810e000c0028091008e0214025804116d200dc5af87c300660dbc1d84005814630ca001c021008e000c03480210006001401680912cba01f40204005846e001400d80930a4214ac28a805b00de01c40558088800b02dc00280130035001611b8067000600144068811003200b400580650992043cb148090801714ec02382bd011600340258027003e016c03c800b0b2a003c04e835906c602c42b782ff088e24ec6f08e2b00563a3a00fc04709ca15cc14980bc801b011c231853709f6165427285730829001611b8052800708dc00180550019000e05c80c900b2011c0029705046e000c00f8db3007a3f2a001c4a50006018c6e440598ed20156416806680a701b400d40218042014c6d98055016a36fa02ac00100a701644168055233a4664a8d975b021e014c0644059813200b424180412ac600ee04180908043019c01b8025105a1d8424d91e50076506c37880ff010e0244b2e9629021e01cc037806500b213ec98580ed015e333c0108bb680ff075c2e493da80a314ec04a822f011e13ec077402f80321ff401f804500fe00bc27c85cd011e02ea026c051012d002e005804c8013002c004406d801601b2064c00b029d03160288174800756dc00140c1aaf2000a05fc051071902f67dc80028177002c42040b5a83e000a051d4150005026e7148002811b4e9c001408980164b22039c117000500f62d5800280570534001401d8016041a001c00b168e002c0518b4d007a010405e800b01462d340018b2904e201cc585802b0111000e00580bb16821ff4051803d008210dc5a6800301362c2c0448657003a1414711804f11de238c1188eb711a202d41b3810f0602555c5994003801602ec5a087fd014600f40208437045e0234027894f16660d9c00140bd817a467c73a4073814600f403980408177002c05f80bb0112028c5a680c1165209c40158b0a8183002c05f80bb01121284051803d0082030402780491616120c31d88ef233258fc5998143013d0306051803d038902fe00580a3007a01045a680bd1bc639d205ec00b16ad02ee051803d008210dc956867108a21d5205cc04700e902de005837c8147028c00d405980a2011429d8025269e166c02c82bc8147002c02580b7004e2d4c0518af6816f002c003804b004e026c5a940138a26004a05ac7fd02a102c6028838d1be9028621d80a0811f023c03740af805a1352056c02508b902ae0228644815300c40a440a780625b6204ac0451d95022e119808a8063002c0184049906e012200fc00b003e02545a6409f8016011c08a8089004e027a052c00b1682365c6cf85a31895026e0058b4701362bda051d65d009d027e91595df0d45026e8968b0a8057011c01386c32b7e00ac17e800e810f12cc043408b8ffe172c01f407389020452026c04d2e8e040a02bc057004e022a01bc051013e01cc02280250a0e00da039c09f008a014401280730a2a00da039c0a300e60afc04d89ba81470114012809f00a2144c01b409f80160afc009837e80e301bc022802524b601c42984073857e01cc887809d80a229b2039c06f117601ca04dc03b0b42016a01ec03d013300b403e403d905a011c025803c810b01440424097804a14ec17a8072812b1f6c58340938096006a031c4a500c50246005808880d300b4034403b804a3642003c0070075014e029803a811f026c01d406d80da00ea046c92d007500c6018803a80d701ac01d408b9d6a00ea024c049007500fe01f803a810f024401d4085830e00ea03cc07900750186030803a81071ee401d4081824a00ea03ed0f1007501ee1ff803a80ef264401d40758ae200ea039c3b7007501be22f803a80d301cc01d4067950600ea032cee70075017e9dc803a80b7484c01d40578cee00ea028c6790075012e30d803a808f16dc01d40458b6600ea01ec6a7007500de350803a806b197c01d402d8cba00ea012c65b0075006e012803a803300ec2d9865b0eba138a009c03b0b6619e43dd8365076d00261a080090ec20df2004c03b001202241a0853b0b6619e432d8e3511b6389402892bb0101002601d8779068214ec2d986790ce2002471a8e252616173c92181fa801300ec3b080bd021e0272002ce350075000e01d865f0932091401d8009000a12641848003096a14642de400380120dbc0028499000608bc99e86bb02e648a2004c03b06de508c00c844d068e004c00292bd000611dc2388e6d0812002474240058076508c00c84e10009004e01d84990cbe091401d94230032138401d85bd00760dbc0019423003212641178013003617240b8802d007619dc38d871d0c0d00b699e8ad10151))) (q (ReplayFast.packedGroup 3 0x47a001c003009e00143fe802d03da001c24e807b005247f4a7080a9014e5b5400e93bf018a163c02480910fae094422388e9040a428a003c00700133bb405c8090800b001403580911dda001e0008c54800b0014003802d0105001e7768090800b001c001822f0ffa14ec0048c870032025402880ad011e022c0178042800300340488015022a0004009800d0122183c00b80050f8635ec21881b902a900160058497002600343fe8017000a003a00bc00d016500562418001091a120c244847d08a2113c009800d0122002c3fe8d0b284a0c5c4c38cc911c2299c68b8005800a02da000c0010015004e001804e801b) (q (ReplayFast.packedGroup 2 0x42002c045004a008c0098007105a006438f803f000a1e7c80787d30d720132003c2310025000e03a8002800b0004035803880071f0c04840018012000462a8003006a0182001c003092e0014009807b000e009c3eb81fb0121001e0028013008e017a002c00118aa004c00280011dda0244a6980a50102) (ReplayFast.packedGroup 0 0x402380848003012c00180010081000e02280050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39445 : (runProg 6 (evenMask 217) (s39445,get4 s39445 0) p39445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h42 h56 h60 h63 h64 h80 h88 h96 h100 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s39445 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3151 93) 109),(R (R Z7075 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z585,Z4182,Z585,Z585⟩,⟨Z1400,Z5064,Z1400,Z1400⟩,⟨Z2238,Z6024,Z2238,Z2238⟩⟩,⟨⟨(R u65 Z129 65),Z3422,(R (R Z7405 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z905,Z4446,Z905,Z905⟩,⟨(R u29 Z1502 29),(R (R Z5215 u42 42) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6305 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z293,Z3635,(R (R (R Z7488 u16 16) u64 64) u80 80),Z293⟩,⟨Z1042,Z4753,Z1042,Z1042⟩,⟨(R u103 Z1808 103),(R (R Z5424 u42 42) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),(R Z6532 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z471,Z3880,(R Z7829 u64 64),Z471⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),Z4928,(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨(R u103 Z2004 103),(R Z5606 u96 96),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6778 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7194 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z615,(R (R Z4227 u42 42) u106 106),Z615,Z615⟩,⟨Z1421,Z5093,Z1421,Z1421⟩,⟨(R u45 Z2298 45),Z6084,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z178,Z3467,(R (R Z7434 u16 16) u80 80),Z178⟩,⟨Z957,(R (R (R Z4526 u42 42) u96 96) u106 106),Z957,Z957⟩,⟨(R u29 Z1554 29),(R (R Z5251 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2483 u80 80),(R (R Z6334 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z324 u39 39),Z3689,Z7520,(R Z324 u39 39)⟩,⟨(R Z1116 u24 24),(R (R Z4792 u42 42) u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u100 Z1859 100),Z5452,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2628,Z6564,Z2628,Z2628⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4024 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1317,Z4954,Z1317,Z1317⟩,⟨(R u103 Z2028 103),Z5674,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2942,Z6800,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3323,(R (R Z7293 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z718 u80 80),Z4293,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1453,Z5121,Z1453,Z1453⟩,⟨(R u109 Z2322 109),Z6182,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z244,Z3521,(R (R Z7451 u16 16) u80 80),Z244⟩,⟨Z991,Z4603,Z991,Z991⟩,⟨(R (R Z1629 u16 16) u64 64),Z5301,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6378,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3760,(R Z7551 u64 64),(R u103 Z345 103)⟩,⟨Z1148,(R (R Z4842 u42 42) u106 106),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5509,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2736 56),Z6624,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z537,(R Z4078 u96 96),Z537,Z537⟩,⟨Z1349,(R Z4980 u96 96),Z1349,Z1349⟩,⟨Z2071,(R Z5738 u96 96),Z2071,Z2071⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6932 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,Z7318,(R u1 Z91 1)⟩,⟨Z776,Z4352,Z776,Z776⟩,⟨(R u93 Z1484 93),Z5160,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z273,Z3575,(R (R Z7472 u16 16) u80 80),Z273⟩,⟨Z1019,Z4702,Z1019,Z1019⟩,⟨(R (R Z1736 u36 36) u42 42),Z5358,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2532 49),Z6444,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3830,(R Z7696 u64 64),(R u88 Z391 88)⟩,⟨(R u88 Z1182 88),Z4906,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1956,Z5553,Z1956,Z1956⟩,⟨Z2780,(R Z6685 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z559,Z4124,Z559,Z559⟩,⟨Z1376,(R Z5010 u96 96),Z1376,Z1376⟩,⟨Z2211,(R (R Z5970 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u60 Z3055 60),Z6950,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3181 u61 61) u64 64),(R (R Z7079 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z593,Z4195,Z593,Z593⟩,⟨Z1409,Z5071,Z1409,Z1409⟩,⟨Z2242,(R (R Z6042 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z152,Z3432,(R (R Z7409 u16 16) u80 80),Z152⟩,⟨Z920,(R (R Z4486 u42 42) u106 106),Z920,Z920⟩,⟨(R u29 Z1506 29),Z5226,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6312 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z297,Z3642,Z7494,Z297⟩,⟨(R u93 Z1070 93),Z4759,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1847 100),Z5431,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2600,Z6538,Z2600,Z2600⟩⟩,⟨⟨(R Z483 u42 42),Z3884,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1278,Z4935,Z1278,Z1278⟩,⟨(R u103 Z2011 103),Z5623,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 Z2852 56),(R (R Z6783 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 (R Z3237 u61 61) 63),(R (R Z7198 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4232,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1425,Z5100,Z1425,Z1425⟩,⟨(R u45 Z2303 45),Z6102,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u100 Z183 100),Z3493,(R (R Z7438 u16 16) u80 80),(R u100 Z183 100)⟩,⟨Z962,(R Z4534 u96 96),Z962,Z962⟩,⟨(R u29 Z1564 29),(R (R (R Z5261 u42 42) u96 96) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2487 u80 80),(R (R Z6341 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z329,Z3718,Z7532,Z329⟩,⟨(R Z1121 u24 24),(R (R Z4806 u42 42) u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u100 Z1863 100),(R Z5459 u96 96),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2664 100),Z6578,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z517,Z4050,Z517,Z517⟩,⟨Z1327,Z4960,Z1327,Z1327⟩,⟨Z2045,(R (R Z5688 u42 42) u106 106),Z2045,Z2045⟩,⟨(R u60 Z2959 60),Z6812,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3329,(R (R Z7298 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z722,Z4308,Z722,Z722⟩,⟨(R Z1463 u124 124),Z5129,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2326 109),Z6200,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z256,Z3528,(R (R Z7456 u16 16) u80 80),Z256⟩,⟨Z998,Z4616,Z998,Z998⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5316 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6406,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z354,Z3764,(R Z7556 u64 64),Z354⟩,⟨Z1167,(R Z4853 u96 96),Z1167,Z1167⟩,⟨Z1935,Z5516,Z1935,Z1935⟩,⟨(R u56 Z2746 56),Z6640,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z543,(R (R Z4094 u42 42) u106 106),Z543,Z543⟩,⟨Z1356,Z4986,Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R (R Z5800 u42 42) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),(R (R Z6937 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3384,Z7346,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4378 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1488 93),(R (R Z5176 u42 42) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z6249,Z2382,Z2382⟩⟩,⟨⟨Z281,Z3595,(R (R Z7476 u16 16) u80 80),Z281⟩,⟨Z1023,Z4735,Z1023,Z1023⟩,⟨(R Z1763 u106 106),(R Z5368 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2552 113),Z6500,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z406,Z3854,(R Z7704 u64 64),Z406⟩,⟨Z1192,(R Z4910 u96 96),Z1192,Z1192⟩,⟨Z1962,(R (R Z5567 u42 42) u106 106),Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z6694,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z563,Z4138,Z563,Z563⟩,⟨Z1383,Z5027,Z1383,Z1383⟩,⟨Z2215,Z5986,Z2215,Z2215⟩,⟨(R u60 Z3062 60),Z6957,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3199,Z7084,(R u65 Z20 65)⟩,⟨Z600,Z4206,Z600,Z600⟩,⟨Z1413,(R (R Z5081 u42 42) u106 106),Z1413,Z1413⟩,⟨(R u60 Z2261 60),Z6058,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R Z165 u36 36),Z3454,(R (R Z7414 u16 16) u80 80),(R Z165 u36 36)⟩,⟨Z930,Z4493,Z930,Z930⟩,⟨(R u29 Z1510 29),Z5233,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2466,(R (R Z6320 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z302,Z3649,Z7499,Z302⟩,⟨(R u93 Z1083 93),Z4772,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1851 100),Z5437,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2605 113),Z6544,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z496,Z3978,Z496,Z496⟩,⟨(R u93 Z1292 93),Z4940,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2019 103),Z5638,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z6787 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3314 u96 96) u120 120) u127 127),Z7204,(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4248,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1429 60),Z5106,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2314 109),Z6130,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u100 Z187 100),Z3500,(R (R Z7442 u16 16) u80 80),(R u100 Z187 100)⟩,⟨Z979,(R (R Z4593 u42 42) u106 106),Z979,Z979⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5278 u42 42) u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2507 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z334,Z3733,Z7536,Z334⟩,⟨(R u88 Z1132 88),Z4817,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u100 Z1867 100),Z5476,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2708 113),Z6592,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z524,Z4061,Z524,Z524⟩,⟨Z1333,Z4967,Z1333,Z1333⟩,⟨(R u103 (R u100 Z2057 100) 103),Z5700,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6855 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,(R (R Z7305 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z746 u16 16),(R Z4326 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1469 29),Z5136,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),Z6210,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z262,Z3536,(R (R Z7461 u16 16) u80 80),Z262⟩,⟨Z1005,(R (R Z4652 u42 42) u106 106),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5335,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6416,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3773,(R Z7566 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1172 u24 24),Z4874,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,Z5526,Z1943,Z1943⟩,⟨(R u56 Z2750 56),Z6656,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z547,Z4099,Z547,Z547⟩,⟨Z1360,(R (R Z4995 u42 42) u106 106),Z1360,Z1360⟩,⟨Z2191,(R (R Z5838 u42 42) u106 106),Z2191,Z2191⟩,⟨Z3045,(R (R Z6941 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3393,(R Z7382 u64 64),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4401,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1492 93),Z5196,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6270,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z285,Z3615,(R (R Z7480 u16 16) u80 80),Z285⟩,⟨(R u88 Z1028 88),Z4739,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z5398 u42 42) u106 106),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2556 113),Z6510,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,Z7716,(R u65 Z434 65)⟩,⟨(R u88 Z1230 88),Z4916,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1968,Z5579,Z1968,Z1968⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z6712 u64 64),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z568,Z4156,Z568,Z568⟩,⟨Z1389,Z5042,Z1389,Z1389⟩,⟨Z2222,Z6002,Z2222,Z2222⟩,⟨(R u60 Z3072 60),(R Z7030 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3207,(R Z7127 u64 64),(R u65 Z24 65)⟩,⟨Z611,Z4218,Z611,Z611⟩,⟨(R u60 Z1417 60),Z5088,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u100 Z2277 100),Z6070,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u100 Z174 100),Z3460,(R (R Z7419 u16 16) u80 80),(R u100 Z174 100)⟩,⟨Z934,Z4506,Z934,Z934⟩,⟨(R u93 Z1534 93),Z5241,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2473,(R (R Z6328 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z314,Z3672,Z7515,Z314⟩,⟨Z1102,Z4779,Z1102,Z1102⟩,⟨(R u100 Z1855 100),Z5445,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2615 113),Z6556,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z506,(R Z4006 u96 96),Z506,Z506⟩,⟨Z1307,Z4947,Z1307,Z1307⟩,⟨(R u103 Z2024 103),(R Z5657 u96 96),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2921 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3318,Z7241,(R u1 Z41 1)⟩,⟨(R Z692 u16 16),Z4266,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1433 60),Z5113,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2318 109),Z6152,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3506,(R (R Z7447 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z985,Z4597,Z985,Z985⟩,⟨(R u93 Z1593 93),(R (R Z5292 u42 42) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z6362,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3741,Z7547,(R u103 Z341 103)⟩,⟨(R u88 Z1136 88),(R (R Z4831 u42 42) u106 106),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1894 u39 39),(R (R Z5492 u42 42) u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2720 113),Z6606,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z533,Z4069,Z533,Z533⟩,⟨Z1344,Z4973,Z1344,Z1344⟩,⟨(R u103 (R u100 Z2063 100) 103),(R Z5723 u96 96),(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,⟨(R Z2997 u106 106),(R (R Z6886 u16 16) u80 80),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨Z87,Z3355,Z7311,Z87⟩,⟨(R Z771 u80 80),Z4345,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5143 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2339 45),Z6224,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z267,Z3564,(R (R Z7465 u16 16) u80 80),Z267⟩,⟨(R Z1014 u24 24),(R (R Z4666 u42 42) u106 106),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1712,Z5347,Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6428,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3823,(R Z7622 u64 64),(R u88 Z382 88)⟩,⟨(R u88 Z1178 88),Z4889,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1948,(R Z5536 u96 96),Z1948,Z1948⟩,⟨Z2769,Z6668,Z2769,Z2769⟩⟩,⟨⟨Z555,Z4114,Z555,Z555⟩,⟨Z1368,(R Z5003 u96 96),Z1368,Z1368⟩,⟨Z2198,Z5954,Z2198,Z2198⟩,⟨(R Z3049 u124 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3408,(R (R Z7401 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z898,Z4434,Z898,Z898⟩,⟨(R u93 Z1498 93),Z5206,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6288,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z289,Z3619,(R (R Z7484 u16 16) u80 80),Z289⟩,⟨(R u88 Z1032 88),Z4745,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5410,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u49 Z2576 49),Z6520,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z455,Z3876,(R Z7729 u64 64),Z455⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),Z4923,(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨Z1973,Z5593,Z1973,Z1973⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z6763 u64 64),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z575,Z4165,Z575,Z575⟩,⟨Z1393,Z5058,Z1393,Z1393⟩,⟨Z2230,Z6012,Z2230,Z2230⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7071 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3158,(R (R Z7076 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z586 u16 16),Z4183,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1406,(R (R Z5066 u42 42) u106 106),Z1406,Z1406⟩,⟨Z2239,(R Z6026 u64 64),Z2239,Z2239⟩⟩,⟨⟨(R u65 Z130 65),Z3424,(R (R Z7406 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z906,Z4462,Z906,Z906⟩,⟨(R u29 Z1503 29),Z5216,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R (R Z6306 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z294,Z3637,Z7490,Z294⟩,⟨(R u29 Z1044 29),Z4754,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),Z5425,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),Z6533,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z476,Z3881,(R Z7832 u64 64),Z476⟩,⟨Z1254,(R (R Z4930 u42 42) u106 106),Z1254,Z1254⟩,⟨(R u103 Z2008 103),(R (R Z5618 u42 42) u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u56 Z2841 56),(R (R Z6779 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7195 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z616 u80 80),(R (R Z4228 u42 42) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1422 60),(R (R Z5095 u42 42) u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2299 45),Z6092,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u100 Z180 100),Z3488,(R (R Z7435 u16 16) u80 80),(R u100 Z180 100)⟩,⟨Z958,(R (R (R Z4527 u42 42) u96 96) u106 106),Z958,Z958⟩,⟨(R u29 Z1555 29),Z5253,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2484 u80 80),(R (R Z6336 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z325 u39 39),Z3690,(R Z7521 u64 64),(R Z325 u39 39)⟩,⟨(R Z1117 u24 24),Z4793,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u100 Z1860 100),(R Z5455 u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6568 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z511 u106 106),Z4030,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1321,(R Z4955 u96 96),Z1321,Z1321⟩,⟨(R u103 Z2029 103),Z5675,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2946,(R Z6805 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z61,Z3325,(R (R Z7294 u16 16) u80 80),Z61⟩,⟨(R Z719 u80 80),Z4294,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1460 u96 96),Z5122,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z247,Z3524,(R (R (R Z7452 u16 16) u64 64) u80 80),Z247⟩,⟨Z992,Z4604,Z992,Z992⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5305,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z6380,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3761,Z7553,(R u103 Z346 103)⟩,⟨Z1160,Z4847,Z1160,Z1160⟩,⟨Z1924,Z5512,Z1924,Z1924⟩,⟨(R u56 Z2737 56),Z6630,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z539,Z4086,Z539,Z539⟩,⟨Z1353,Z4982,Z1353,Z1353⟩,⟨(R u100 Z2074 100),(R Z5745 u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6933 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,Z7323,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4362,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z5163,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z6237,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z275,Z3589,(R (R (R Z7473 u16 16) u64 64) u80 80),Z275⟩,⟨(R u88 Z1020 88),Z4704,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u100 Z1750 100),(R Z5364 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2549 113),(R Z6446 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3832,Z7697,(R u88 Z395 88)⟩,⟨(R u88 Z1183 88),Z4907,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1957,Z5554,Z1957,Z1957⟩,⟨(R Z2781 u120 120),(R Z6688 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z560,Z4126,Z560,Z560⟩,⟨Z1380,(R (R Z5022 u42 42) u106 106),Z1380,Z1380⟩,⟨Z2212,Z5974,Z2212,Z2212⟩,⟨(R u60 Z3056 60),Z6952,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3182 u61 61) u64 64),(R (R Z7080 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z594,Z4196,Z594,Z594⟩,⟨Z1410,Z5073,Z1410,Z1410⟩,⟨(R u60 Z2248 60),(R (R Z6044 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z158,Z3434,(R (R (R Z7410 u16 16) u64 64) u80 80),Z158⟩,⟨Z923,(R (R Z4487 u42 42) u106 106),Z923,Z923⟩,⟨(R u29 Z1507 29),(R (R Z5228 u42 42) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6314 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z298,Z3644,Z7495,Z298⟩,⟨(R u93 Z1076 93),(R (R Z4761 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1848 100),(R Z5432 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2602 113),Z6540,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z486,Z3885,Z486,Z486⟩,⟨(R u93 Z1281 93),Z4937,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2012 103),(R (R Z5632 u42 42) u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z6784 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7199 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4234,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1426 60),Z5102,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2305 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z184,Z3495,(R (R Z7439 u16 16) u80 80),Z184⟩,⟨Z967,(R Z4535 u96 96),Z967,Z967⟩,⟨(R u29 Z1565 29),(R Z5262 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3719,Z7533,(R u103 Z330 103)⟩,⟨(R u88 Z1122 88),Z4808,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u100 Z1864 100),(R Z5462 u96 96),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6580,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z518,Z4052,Z518,Z518⟩,⟨Z1328,Z4961,Z1328,Z1328⟩,⟨(R u56 Z2046 56),(R (R Z5691 u42 42) u106 106),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2971 u42 42),(R Z6817 u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3333,(R (R Z7299 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z724,Z4314,Z724,Z724⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z5131 u42 42) u106 106),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2328 109),Z6204,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z258,Z3530,(R (R Z7457 u16 16) u80 80),Z258⟩,⟨Z999,(R (R Z4649 u42 42) u106 106),Z999,Z999⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5322,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6408,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z357,Z3765,Z7559,Z357⟩,⟨(R Z1169 u24 24),(R Z4854 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,Z5519,Z1936,Z1936⟩,⟨(R u56 Z2747 56),Z6642,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z544,(R (R Z4095 u42 42) u106 106),Z544,Z544⟩,⟨Z1357,Z4989,Z1357,Z1357⟩,⟨(R u109 Z2128 109),Z5802,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z3012 63),(R (R Z6938 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3385,Z7351,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4386,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),Z5178,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6252,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z282,Z3596,(R (R Z7477 u16 16) u80 80),Z282⟩,⟨Z1024,Z4736,Z1024,Z1024⟩,⟨Z1765,(R (R Z5383 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6504,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,Z7708,(R u1 Z408 1)⟩,⟨Z1193,Z4912,Z1193,Z1193⟩,⟨Z1963,(R (R Z5570 u42 42) u106 106),Z1963,Z1963⟩,⟨Z2785,Z6696,Z2785,Z2785⟩⟩,⟨⟨Z564,Z4142,Z564,Z564⟩,⟨Z1384,(R (R Z5036 u42 42) u106 106),Z1384,Z1384⟩,⟨Z2217,Z5988,Z2217,Z2217⟩,⟨(R u60 Z3066 60),Z6990,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3200,Z7086,(R u65 Z21 65)⟩,⟨Z601,(R Z4210 u96 96),Z601,Z601⟩,⟨Z1414,Z5082,Z1414,Z1414⟩,⟨(R (R Z2264 u36 36) u42 42),Z6060,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩⟩,⟨⟨(R Z166 u36 36),Z3455,(R (R Z7415 u16 16) u80 80),(R Z166 u36 36)⟩,⟨Z931,Z4494,Z931,Z931⟩,⟨(R u93 Z1531 93),(R Z5236 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,(R (R Z6322 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z305,Z3651,(R Z7500 u64 64),Z305⟩,⟨Z1091,(R Z4773 u96 96),Z1091,Z1091⟩,⟨(R u100 Z1852 100),Z5438,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2612 113),Z6546,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z497,Z3980,Z497,Z497⟩,⟨(R u93 Z1293 93),(R Z4941 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2021 103),Z5645,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2895 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z7205,(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4254,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1430,(R (R Z5108 u42 42) u106 106),Z1430,Z1430⟩,⟨(R u109 Z2315 109),Z6136,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z188,Z3501,(R (R (R Z7443 u16 16) u64 64) u80 80),Z188⟩,⟨Z980,(R (R Z4594 u42 42) u106 106),Z980,Z980⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5279,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2508 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3735,Z7537,(R u103 Z335 103)⟩,⟨(R u88 Z1133 88),(R (R Z4819 u42 42) u106 106),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u100 Z1868 100),Z5479,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2713 113),Z6596,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z525,Z4062,Z525,Z525⟩,⟨Z1335,(R Z4968 u96 96),Z1335,Z1335⟩,⟨(R u103 Z2058 103),(R (R (R Z5718 u42 42) u96 96) u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2994 u124 124),(R Z6873 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3341,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R Z747 u16 16),Z4334,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1470 29),(R Z5139 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),Z6212,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z263,Z3538,(R (R Z7462 u16 16) u80 80),Z263⟩,⟨Z1009,(R (R Z4654 u42 42) u106 106),Z1009,Z1009⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5340,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6422,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3774,Z7580,(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1173 u24 24),(R (R Z4883 u42 42) u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1945,Z5527,Z1945,Z1945⟩,⟨Z2754,Z6658,Z2754,Z2754⟩⟩,⟨⟨Z548,Z4100,Z548,Z548⟩,⟨Z1362,Z4996,Z1362,Z1362⟩,⟨Z2193,(R (R Z5841 u42 42) u106 106),Z2193,Z2193⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6942 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,(R Z7391 u64 64),(R u65 Z116 65)⟩,⟨Z883,Z4402,Z883,Z883⟩,⟨(R u93 Z1493 93),(R Z5197 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6272,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z286,Z3616,(R (R Z7481 u16 16) u80 80),Z286⟩,⟨Z1029,(R Z4740 u96 96),Z1029,Z1029⟩,⟨(R Z1789 u36 36),(R (R Z5401 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2557 113),Z6512,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R Z7717 u64 64),(R u65 Z440 65)⟩,⟨(R u88 Z1233 88),Z4919,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1969,(R Z5587 u96 96),Z1969,Z1969⟩,⟨(R u56 Z2791 56),(R (R Z6716 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z569,(R (R Z4162 u42 42) u106 106),Z569,Z569⟩,⟨Z1390,Z5045,Z1390,Z1390⟩,⟨Z2223,Z6004,Z2223,Z2223⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7053 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3208,(R Z7157 u64 64),(R u65 Z25 65)⟩,⟨(R Z612 u80 80),Z4219,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1418,Z5089,Z1418,Z1418⟩,⟨(R u100 Z2286 100),Z6074,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨Z175,Z3462,(R (R Z7420 u16 16) u80 80),Z175⟩,⟨Z936,Z4507,Z936,Z936⟩,⟨(R u93 Z1535 93),Z5242,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2475,(R (R Z6330 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z317,Z3675,Z7516,Z317⟩,⟨Z1112,Z4782,Z1112,Z1112⟩,⟨(R u100 Z1856 100),(R (R Z5447 u42 42) u106 106),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2616 113),Z6558,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z507 u106 106),Z4016,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1309,Z4950,Z1309,Z1309⟩,⟨(R u103 Z2025 103),(R Z5658 u96 96),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2927 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,(R Z7247 u64 64),(R u1 Z42 1)⟩,⟨(R Z694 u16 16),(R Z4270 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1441,(R Z5116 u96 96),Z1441,Z1441⟩,⟨(R u109 Z2319 109),Z6158,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3508,(R (R Z7448 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z986,Z4598,Z986,Z986⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5293 u42 42) u106 106),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2512 113),Z6366,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3756,Z7548,(R u103 Z342 103)⟩,⟨(R u88 Z1137 88),Z4833,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5494,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2726 113),Z6608,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z534,Z4070,Z534,Z534⟩,⟨Z1346,Z4974,Z1346,Z1346⟩,⟨(R u103 Z2065 103),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z6902 u16 16) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z7313,Z88⟩,⟨(R Z772 u80 80),Z4346,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1475 29),(R Z5146 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2357 109),Z6226,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z269,Z3566,(R (R Z7466 u16 16) u80 80),Z269⟩,⟨(R Z1015 u24 24),(R (R Z4667 u42 42) u106 106),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5352 u96 96),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2529 49),Z6432,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z383,Z3826,(R Z7626 u64 64),Z383⟩,⟨(R u88 Z1179 88),Z4896,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1949,(R Z5537 u96 96),Z1949,Z1949⟩,⟨Z2770,(R Z6672 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z556,Z4115,Z556,Z556⟩,⟨Z1369,(R (R (R Z5005 u42 42) u96 96) u106 106),Z1369,Z1369⟩,⟨Z2199,Z5958,Z2199,Z2199⟩,⟨(R (R Z3050 u124 124) u127 127),Z6946,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,(R (R Z7402 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z900,(R (R Z4442 u42 42) u106 106),Z900,Z900⟩,⟨(R u93 Z1499 93),Z5209,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z290,Z3620,(R (R (R Z7485 u16 16) u64 64) u80 80),Z290⟩,⟨(R u88 Z1033 88),Z4746,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5418,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u49 Z2578 49),Z6524,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z459,Z3877,(R Z7731 u64 64),Z459⟩,⟨(R (R u88 Z1250 88) u120 120),Z4924,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z1974,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1974,Z1974⟩,⟨(R u63 Z2805 63),(R (R Z6764 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z579,Z4166,Z579,Z579⟩,⟨Z1394,Z5059,Z1394,Z1394⟩,⟨Z2235,Z6018,Z2235,Z2235⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3179 u61 61) u64 64),(R (R Z7077 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z588 u16 16),Z4190,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1407,Z5067,Z1407,Z1407⟩,⟨Z2240,(R Z6028 u64 64),Z2240,Z2240⟩⟩,⟨⟨Z139,Z3427,(R (R Z7407 u16 16) u80 80),Z139⟩,⟨Z907,(R Z4470 u96 96),Z907,Z907⟩,⟨(R u29 Z1504 29),Z5217,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2446,(R (R Z6308 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z295,Z3639,Z7491,Z295⟩,⟨(R u29 Z1050 29),Z4755,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u100 Z1845 100),Z5426,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2590 49),Z6536,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z480,Z3882,(R Z7836 u64 64),Z480⟩,⟨(R u29 Z1255 29),Z4931,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2009 103),Z5619,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 Z2843 56),(R (R Z6780 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7196 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z617 u80 80),Z4229,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1423 60),Z5096,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2301 45),Z6094,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z181,Z3489,(R (R Z7436 u16 16) u80 80),Z181⟩,⟨Z959,(R (R (R Z4528 u42 42) u96 96) u106 106),Z959,Z959⟩,⟨(R u29 Z1556 29),Z5256,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2485 u80 80),(R (R Z6338 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z326 u39 39),Z3691,Z7522,(R Z326 u39 39)⟩,⟨(R Z1118 u24 24),Z4800,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u100 Z1861 100),(R (R (R Z5457 u42 42) u96 96) u106 106),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6572,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,⟨Z1322,Z4957,Z1322,Z1322⟩,⟨Z2030,Z5678,Z2030,Z2030⟩,⟨Z2953,Z6807,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R (R Z7296 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z720 u80 80),Z4296,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5125,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2324 109),Z6190,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z249,Z3525,(R (R Z7453 u16 16) u80 80),Z249⟩,⟨Z993,Z4614,Z993,Z993⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5313,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z6386,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z347,Z3762,Z7554,Z347⟩,⟨Z1161,(R Z4850 u96 96),Z1161,Z1161⟩,⟨Z1925,(R (R Z5514 u42 42) u106 106),Z1925,Z1925⟩,⟨(R u56 Z2738 56),Z6636,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z541,Z4088,Z541,Z541⟩,⟨Z1354,(R (R Z4984 u42 42) u106 106),Z1354,Z1354⟩,⟨(R u45 Z2095 45),(R (R Z5796 u42 42) u106 106),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6935 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3380,(R Z7331 u64 64),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4370,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),(R (R Z5172 u42 42) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z6238,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z276,Z3591,(R (R Z7474 u16 16) u80 80),Z276⟩,⟨(R u88 Z1021 88),Z4733,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u100 Z1751 100),(R (R (R Z5366 u42 42) u96 96) u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2550 113),(R Z6448 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3843,Z7698,(R u88 Z398 88)⟩,⟨(R u88 Z1184 88),Z4908,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1960,Z5557,Z1960,Z1960⟩,⟨(R Z2782 u120 120),Z6690,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z561,Z4130,Z561,Z561⟩,⟨Z1381,Z5023,Z1381,Z1381⟩,⟨Z2213,Z5978,Z2213,Z2213⟩,⟨(R u60 Z3060 60),Z6953,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3195,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z595,Z4198,Z595,Z595⟩,⟨Z1411,Z5074,Z1411,Z1411⟩,⟨Z2249,Z6046,Z2249,Z2249⟩⟩,⟨⟨(R Z163 u36 36),Z3451,(R (R Z7412 u16 16) u80 80),(R Z163 u36 36)⟩,⟨Z926,Z4490,Z926,Z926⟩,⟨(R u29 Z1508 29),Z5229,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6316 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z299,Z3645,Z7497,Z299⟩,⟨(R u93 Z1077 93),Z4769,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1849 100),Z5434,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2603 113),Z6541,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z488,Z3886,Z488,Z488⟩,⟨(R u93 Z1286 93),Z4938,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2013 103),(R (R Z5633 u42 42) u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z6785 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R Z7200 u16 16) u80 80),Z35⟩,⟨(R u45 (R u29 Z637 29) 45),Z4246,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1427,Z5103,Z1427,Z1427⟩,⟨(R (R u45 Z2312 45) u61 61),Z6114,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u100 Z185 100),Z3496,(R (R Z7440 u16 16) u80 80),(R u100 Z185 100)⟩,⟨Z970,(R Z4536 u96 96),Z970,Z970⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5263 u96 96),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2505 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z331,Z3722,Z7534,Z331⟩,⟨(R u88 Z1124 88),Z4814,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u100 Z1865 100),(R (R Z5474 u42 42) u106 106),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z519,Z4054,Z519,Z519⟩,⟨Z1329,Z4964,Z1329,Z1329⟩,⟨(R u56 Z2050 56),Z5693,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2979,Z6833,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3335,(R (R Z7301 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z741,Z4318,Z741,Z741⟩,⟨(R (R Z1465 u96 96) u124 124),Z5132,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨Z2329,Z6206,Z2329,Z2329⟩⟩,⟨⟨Z260,Z3531,(R (R Z7459 u16 16) u80 80),Z260⟩,⟨Z1003,(R (R Z4650 u42 42) u106 106),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5329 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6412,Z2522,Z2522⟩⟩,⟨⟨Z360,Z3767,(R Z7560 u64 64),Z360⟩,⟨(R Z1170 u24 24),(R (R Z4869 u42 42) u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,(R Z5521 u96 96),Z1937,Z1937⟩,⟨(R u56 Z2748 56),Z6644,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z545,(R (R Z4096 u42 42) u106 106),Z545,Z545⟩,⟨Z1358,(R Z4991 u96 96),Z1358,Z1358⟩,⟨(R Z2133 u106 106),Z5805,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3018 63),(R (R Z6939 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3388,(R Z7352 u64 64),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4394 u42 42) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),Z5181,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6260,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z283,Z3613,(R (R (R Z7478 u16 16) u64 64) u80 80),Z283⟩,⟨(R u88 Z1026 88),Z4737,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1786 u36 36) u39 39),Z5384,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u113 Z2554 113),Z6506,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3861,Z7710,(R u1 Z420 1)⟩,⟨Z1200,(R (R Z4914 u42 42) u106 106),Z1200,Z1200⟩,⟨Z1966,Z5572,Z1966,Z1966⟩,⟨(R Z2786 u120 120),Z6704,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z565,(R Z4146 u96 96),Z565,Z565⟩,⟨Z1385,(R (R Z5037 u42 42) u106 106),Z1385,Z1385⟩,⟨Z2219,Z5990,Z2219,Z2219⟩,⟨(R u60 Z3067 60),(R Z6991 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3202,Z7088,(R u65 Z22 65)⟩,⟨Z605,(R Z4211 u96 96),Z605,Z605⟩,⟨Z1415,Z5083,Z1415,Z1415⟩,⟨(R u100 Z2273 100),Z6062,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R Z167 u36 36),Z3456,(R (R Z7417 u16 16) u80 80),(R Z167 u36 36)⟩,⟨Z932,Z4495,Z932,Z932⟩,⟨(R u93 Z1532 93),Z5238,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2469,(R (R Z6324 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z306,Z3665,Z7512,Z306⟩,⟨Z1095,Z4775,Z1095,Z1095⟩,⟨(R u100 Z1853 100),Z5441,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2613 113),Z6548,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z499,Z3983,Z499,Z499⟩,⟨(R u93 Z1299 93),Z4943,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2022 103),(R Z5654 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2902 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3316 u96 96) u120 120) u124 124),Z7208,(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4257,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1431 60),Z5109,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2316 109),Z6142,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z194,Z3503,(R (R Z7444 u16 16) u80 80),Z194⟩,⟨Z983,(R (R Z4595 u42 42) u106 106),Z983,Z983⟩,⟨(R u93 Z1590 93),Z5280,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6350,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3737,(R Z7538 u64 64),(R u103 Z336 103)⟩,⟨(R u88 Z1134 88),Z4824,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u100 Z1869 100),(R (R Z5488 u42 42) u106 106),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2714 113),(R Z6600 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z530,Z4065,Z530,Z530⟩,⟨Z1337,Z4970,Z1337,Z1337⟩,⟨(R u103 Z2060 103),(R Z5719 u96 96),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z6877 u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,Z7307,(R u65 Z70 65)⟩,⟨(R Z748 u16 16),(R (R Z4342 u42 42) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1471 29),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),Z6216,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z264,Z3540,(R (R Z7463 u16 16) u80 80),Z264⟩,⟨(R Z1010 u24 24),(R (R Z4655 u42 42) u106 106),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5341 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6424,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3787,Z7582,(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1175 88),(R (R Z4884 u42 42) u106 106),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1946,(R Z5533 u96 96),Z1946,Z1946⟩,⟨Z2759,Z6664,Z2759,Z2759⟩⟩,⟨⟨Z550,Z4101,Z550,Z550⟩,⟨Z1363,Z4997,Z1363,Z1363⟩,⟨Z2194,(R (R Z5845 u42 42) u106 106),Z2194,Z2194⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6943 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3397,(R (R Z7398 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z894,Z4422,Z894,Z894⟩,⟨(R u93 Z1494 93),(R (R Z5201 u42 42) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6284,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z287,Z3617,(R (R (R Z7482 u16 16) u64 64) u80 80),Z287⟩,⟨Z1030,Z4742,Z1030,Z1030⟩,⟨(R Z1791 u39 39),Z5403,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2558 113),Z6516,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R Z7722 u64 64),(R u65 Z441 65)⟩,⟨(R u88 Z1239 88),Z4921,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1971,Z5589,Z1971,Z1971⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R Z6733 u16 16) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z573,(R (R Z4163 u42 42) u106 106),Z573,Z573⟩,⟨Z1391,Z5049,Z1391,Z1391⟩,⟨Z2224,Z6006,Z2224,Z2224⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3209,(R (R Z7188 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z613 u80 80),Z4220,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1419,Z5090,Z1419,Z1419⟩,⟨(R (R Z2291 u106 106) u124 124),Z6078,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨(R u100 Z176 100),Z3464,(R (R Z7421 u16 16) u80 80),(R u100 Z176 100)⟩,⟨Z941,(R Z4518 u96 96),Z941,Z941⟩,⟨(R u93 Z1536 93),(R Z5247 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2478,(R (R Z6332 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R Z322 u39 39),Z3677,Z7517,(R Z322 u39 39)⟩,⟨Z1113,Z4787,Z1113,Z1113⟩,⟨(R u100 Z1857 100),Z5448,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2617 113),Z6560,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4022 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1315,Z4952,Z1315,Z1315⟩,⟨(R u103 Z2026 103),(R Z5661 u96 96),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2928 113),Z6793,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,(R Z7264 u64 64),(R u1 Z43 1)⟩,⟨(R Z695 u16 16),Z4278,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1442,Z5118,Z1442,Z1442⟩,⟨(R u109 Z2320 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3510,(R (R Z7449 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z988,Z4600,Z988,Z988⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5296 u42 42) u106 106),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),Z6368,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z343,Z3758,Z7549,Z343⟩,⟨Z1140,Z4836,Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z5497,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6612,Z2731,Z2731⟩⟩,⟨⟨Z535,Z4074,Z535,Z535⟩,⟨Z1347,Z4977,Z1347,Z1347⟩,⟨(R u100 Z2067 100),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2999,Z6903,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,Z7314,(R u1 Z89 1)⟩,⟨(R Z773 u80 80),Z4349,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5158 u42 42) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),Z6228,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z270,Z3572,(R (R (R Z7467 u16 16) u64 64) u80 80),Z270⟩,⟨(R u88 Z1016 88),(R (R Z4668 u42 42) u106 106),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5354,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2530 49),Z6434,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3827,(R Z7632 u64 64),(R u88 Z385 88)⟩,⟨(R u88 Z1180 88),Z4904,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1950,(R Z5540 u96 96),Z1950,Z1950⟩,⟨Z2777,Z6676,Z2777,Z2777⟩⟩,⟨⟨Z557,Z4116,Z557,Z557⟩,⟨Z1370,(R Z5006 u96 96),Z1370,Z1370⟩,⟨Z2209,Z5962,Z2209,Z2209⟩,⟨(R Z3051 u127 127),Z6948,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,(R (R Z7403 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z901,(R (R Z4443 u42 42) u106 106),Z901,Z901⟩,⟨Z1500,(R Z5211 u96 96),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z291,Z3632,(R (R Z7486 u16 16) u80 80),Z291⟩,⟨(R u88 Z1034 88),Z4749,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u100 Z1799 100),Z5419,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2579 49),Z6528,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z460,Z3878,(R Z7732 u64 64),Z460⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),Z4925,(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨Z1975,(R Z5602 u96 96),Z1975,Z1975⟩,⟨(R u103 Z2829 103),Z6766,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z580,Z4170,Z580,Z580⟩,⟨Z1395,Z5061,Z1395,Z1395⟩,⟨Z2236,Z6020,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7073 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3180 u61 61) u64 64),(R (R Z7078 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z591 u16 16),Z4194,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1408,Z5068,Z1408,Z1408⟩,⟨Z2241,Z6036,Z2241,Z2241⟩⟩,⟨⟨Z141,Z3428,(R (R Z7408 u16 16) u80 80),Z141⟩,⟨Z908,(R Z4471 u96 96),Z908,Z908⟩,⟨(R u29 Z1505 29),(R Z5224 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u64 64),(R (R Z6310 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z296,Z3641,Z7492,Z296⟩,⟨Z1065,(R Z4757 u96 96),Z1065,Z1065⟩,⟨(R u100 Z1846 100),Z5429,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2591 49),Z6537,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3883,(R Z7847 u64 64),(R Z481 u42 42)⟩,⟨(R u29 Z1260 29),Z4932,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2010 103),Z5620,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2846 56),(R (R Z6782 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7197 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z618,Z4230,Z618,Z618⟩,⟨Z1424,Z5097,Z1424,Z1424⟩,⟨(R u45 Z2302 45),Z6096,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3491,(R (R Z7437 u16 16) u80 80),(R u100 Z182 100)⟩,⟨Z960,(R Z4533 u96 96),Z960,Z960⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5259 u96 96),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2486 u80 80),(R (R Z6340 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z328,Z3716,Z7524,Z328⟩,⟨(R Z1119 u24 24),(R Z4802 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u100 Z1862 100),(R Z5458 u96 96),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6576,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z513,Z4044,Z513,Z513⟩,⟨Z1323,(R (R Z4959 u42 42) u106 106),Z1323,Z1323⟩,⟨(R u56 Z2044 56),(R (R Z5687 u42 42) u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z2957 60),Z6809,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R (R Z7297 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z721 u80 80),Z4306,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5127 u96 96),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2325 109),Z6192,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z255,Z3527,(R (R Z7455 u16 16) u80 80),Z255⟩,⟨Z997,Z4615,Z997,Z997⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5314,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6398 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z353,Z3763,Z7555,Z353⟩,⟨Z1166,(R (R (R Z4852 u42 42) u96 96) u106 106),Z1166,Z1166⟩,⟨Z1927,Z5515,Z1927,Z1927⟩,⟨(R u56 Z2745 56),Z6638,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z542,(R (R Z4093 u42 42) u106 106),Z542,Z542⟩,⟨Z1355,Z4985,Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R (R Z5797 u42 42) u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3007 60),(R (R Z6936 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3382,Z7344,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4374,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1487 93),(R (R Z5173 u42 42) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2381 u106 106),Z6244,(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨Z277,Z3594,(R (R Z7475 u16 16) u80 80),Z277⟩,⟨(R u88 Z1022 88),Z4734,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u100 Z1754 100),(R Z5367 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2551 113),Z6494,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3847,Z7703,(R Z401 u80 80)⟩,⟨Z1187,Z4909,Z1187,Z1187⟩,⟨Z1961,(R (R Z5566 u42 42) u106 106),Z1961,Z1961⟩,⟨(R Z2783 u120 120),Z6692,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z562,Z4134,Z562,Z562⟩,⟨Z1382,Z5024,Z1382,Z1382⟩,⟨Z2214,Z5980,Z2214,Z2214⟩,⟨(R u60 Z3061 60),Z6955,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3197,Z7082,(R u65 Z19 65)⟩,⟨Z599,Z4202,Z599,Z599⟩,⟨Z1412,(R Z5077 u96 96),Z1412,Z1412⟩,⟨(R u60 Z2252 60),Z6052,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R Z164 u36 36),Z3452,(R (R Z7413 u16 16) u80 80),(R Z164 u36 36)⟩,⟨Z927,Z4492,Z927,Z927⟩,⟨(R u29 Z1509 29),Z5230,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6318 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3647,Z7498,Z300⟩,⟨(R u93 Z1082 93),Z4771,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1850 100),(R (R Z5436 u42 42) u106 106),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2604 113),Z6542,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z491,Z3975,Z491,Z491⟩,⟨(R u93 Z1287 93),Z4939,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2016 103),(R (R Z5636 u42 42) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z6786 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4247,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1428 60),(R Z5104 u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2313 109),Z6126,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u100 Z186 100),Z3498,(R (R Z7441 u16 16) u80 80),(R u100 Z186 100)⟩,⟨Z971,(R Z4546 u96 96),Z971,Z971⟩,⟨(R u29 Z1567 29),(R Z5266 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3729,Z7535,(R u103 Z333 103)⟩,⟨(R u88 Z1125 88),(R Z4815 u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u100 Z1866 100),Z5475,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u49 Z2688 49),Z6588,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z522,Z4055,Z522,Z522⟩,⟨Z1330,Z4966,Z1330,Z1330⟩,⟨(R (R Z2052 u36 36) u39 39),Z5696,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2990,(R Z6838 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3337,(R (R Z7302 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z745 u16 16),Z4321,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1468 29),Z5133,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z6208,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z261,Z3534,(R (R (R Z7460 u16 16) u64 64) u80 80),Z261⟩,⟨Z1004,(R (R Z4651 u42 42) u106 106),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5333 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6414,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z366,Z3769,Z7564,Z366⟩,⟨(R Z1171 u24 24),Z4871,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,(R (R Z5525 u42 42) u106 106),Z1940,Z1940⟩,⟨(R u56 Z2749 56),Z6648,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z546,Z4097,Z546,Z546⟩,⟨Z1359,Z4993,Z1359,Z1359⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨Z3041,(R (R Z6940 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3392,(R Z7369 u64 64),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4395 u42 42) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1491 93),Z5185,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6266,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z284,Z3614,(R (R Z7479 u16 16) u80 80),Z284⟩,⟨(R u88 Z1027 88),Z4738,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z1787 u36 36) u39 39),Z5385,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2555 113),Z6508,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z429,Z3866,(R Z7711 u64 64),Z429⟩,⟨(R u88 Z1228 88),Z4915,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1967,Z5575,Z1967,Z1967⟩,⟨Z2787,(R Z6708 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z567,Z4154,Z567,Z567⟩,⟨Z1388,(R (R Z5040 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2220,Z5996,Z2220,Z2220⟩,⟨(R u60 Z3068 60),(R Z7021 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3206,Z7089,(R u65 Z23 65)⟩,⟨Z607,(R Z4212 u96 96),Z607,Z607⟩,⟨Z1416,Z5086,Z1416,Z1416⟩,⟨Z2275,Z6068,Z2275,Z2275⟩⟩,⟨⟨Z172,Z3458,(R (R Z7418 u16 16) u80 80),Z172⟩,⟨Z933,Z4496,Z933,Z933⟩,⟨(R u93 Z1533 93),(R (R Z5240 u42 42) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2472,(R (R Z6326 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z308,Z3670,Z7513,Z308⟩,⟨Z1101,(R (R Z4777 u42 42) u106 106),Z1101,Z1101⟩,⟨(R u100 Z1854 100),(R Z5443 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2614 113),Z6552,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z502,Z3984,Z502,Z502⟩,⟨Z1304,Z4946,Z1304,Z1304⟩,⟨(R u103 Z2023 103),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u49 Z2908 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,Z7209,(R u1 Z40 1)⟩,⟨Z671,Z4258,Z671,Z671⟩,⟨(R u60 Z1432 60),Z5110,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2317 109),Z6146,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3505,(R (R Z7445 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z984,(R (R Z4596 u42 42) u106 106),Z984,Z984⟩,⟨(R u93 Z1591 93),Z5283,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z6358,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z340,Z3739,Z7546,Z340⟩,⟨(R u88 Z1135 88),Z4826,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u100 Z1870 100),(R (R Z5489 u42 42) u106 106),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2719 113),Z6604,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z531,Z4066,Z531,Z531⟩,⟨Z1341,(R (R Z4972 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u103 (R u100 Z2061 100) 103),(R Z5720 u96 96),(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6883 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,Z7309,(R u65 Z71 65)⟩,⟨Z767,(R (R Z4343 u42 42) u106 106),Z767,Z767⟩,⟨(R u29 Z1473 29),(R Z5142 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),Z6220,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z265,Z3555,(R (R Z7464 u16 16) u80 80),Z265⟩,⟨(R Z1011 u24 24),(R (R Z4656 u42 42) u106 106),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5345 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6426,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z380,Z3813,(R Z7587 u64 64),Z380⟩,⟨(R u88 Z1177 88),(R (R Z4887 u42 42) u106 106),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1947,(R (R (R Z5535 u42 42) u96 96) u106 106),Z1947,Z1947⟩,⟨Z2768,Z6666,Z2768,Z2768⟩⟩,⟨⟨Z551,Z4104,Z551,Z551⟩,⟨Z1365,Z5000,Z1365,Z1365⟩,⟨Z2197,Z5855,Z2197,Z2197⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6944 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,(R (R Z7400 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z896,(R Z4426 u96 96),Z896,Z896⟩,⟨(R u93 Z1495 93),Z5203,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6286,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z288,Z3618,(R (R Z7483 u16 16) u80 80),Z288⟩,⟨Z1031,(R (R Z4744 u42 42) u106 106),Z1031,Z1031⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5406,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨Z2575,Z6518,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R Z7726 u64 64),(R u65 Z447 65)⟩,⟨(R (R u88 Z1248 88) u96 96),Z4922,(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨Z1972,Z5592,Z1972,Z1972⟩,⟨(R u56 Z2794 56),(R (R Z6749 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z574,(R (R Z4164 u42 42) u106 106),Z574,Z574⟩,⟨Z1392,Z5057,Z1392,Z1392⟩,⟨Z2225,Z6008,Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7069 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3228 63),(R (R Z7191 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z614 u80 80),(R (R Z4226 u42 42) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1420 60),(R Z5091 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2297 45),Z6080,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u100 Z177 100),Z3465,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u100 Z177 100)⟩,⟨Z943,(R (R (R Z4525 u42 42) u96 96) u106 106),Z943,Z943⟩,⟨Z1553,Z5249,Z1553,Z1553⟩,⟨Z2482,(R (R Z6333 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R Z323 u39 39),Z3679,Z7519,(R Z323 u39 39)⟩,⟨Z1114,(R Z4788 u96 96),Z1114,Z1114⟩,⟨(R u100 Z1858 100),Z5449,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2626,Z6562,Z2626,Z2626⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4023 u42 42) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1316,Z4953,Z1316,Z1316⟩,⟨(R u103 Z2027 103),(R (R Z5673 u42 42) u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2933 113),Z6795,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,(R Z7286 u64 64),(R u1 Z44 1)⟩,⟨Z714,Z4280,Z714,Z714⟩,⟨Z1447,(R (R Z5120 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u109 Z2321 109),Z6178,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3512,(R (R Z7450 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z989,Z4602,Z989,Z989⟩,⟨(R (R Z1628 u24 24) u64 64),Z5298,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z6374,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3759,Z7550,(R u103 Z344 103)⟩,⟨Z1146,(R Z4838 u96 96),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5501,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z6620,Z2734,Z2734⟩⟩,⟨⟨Z536,(R Z4077 u96 96),Z536,Z536⟩,⟨Z1348,Z4979,Z1348,Z1348⟩,⟨(R u100 Z2069 100),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6917 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3372,Z7316,(R u1 Z90 1)⟩,⟨(R Z774 u80 80),Z4350,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5159,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2359 109),(R Z6232 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z271,Z3574,(R (R Z7469 u16 16) u80 80),Z271⟩,⟨Z1017,Z4686,Z1017,Z1017⟩,⟨(R Z1735 u36 36),Z5357,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2531 49),Z6440,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u88 Z389 88),Z3829,Z7695,(R u88 Z389 88)⟩,⟨(R u88 Z1181 88),Z4905,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1954,(R (R Z5552 u42 42) u106 106),Z1954,Z1954⟩,⟨Z2778,Z6680,Z2778,Z2778⟩⟩,⟨⟨Z558,Z4122,Z558,Z558⟩,⟨Z1375,(R Z5007 u96 96),Z1375,Z1375⟩,⟨Z2210,Z5966,Z2210,Z2210⟩,⟨(R u60 Z3054 60),Z6949,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,(R (R Z7404 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z904,(R (R Z4444 u42 42) u106 106),Z904,Z904⟩,⟨(R u29 Z1501 29),Z5213,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z292,Z3633,(R (R (R Z7487 u16 16) u64 64) u80 80),Z292⟩,⟨Z1039,Z4751,Z1039,Z1039⟩,⟨(R u100 Z1800 100),(R Z5420 u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2587 49),(R Z6529 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z465,Z3879,(R Z7817 u64 64),Z465⟩,⟨(R (R (R u88 Z1252 88) u96 96) u120 120),(R Z4926 u96 96),(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R (R u88 Z1252 88) u96 96) u120 120)⟩,⟨Z1976,(R Z5603 u96 96),Z1976,Z1976⟩,⟨(R u103 Z2832 103),Z6770,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z581,Z4172,Z581,Z581⟩,⟨Z1396,(R Z5062 u96 96),Z1396,Z1396⟩,⟨Z2237,Z6022,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7074 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39445 ok39445)
