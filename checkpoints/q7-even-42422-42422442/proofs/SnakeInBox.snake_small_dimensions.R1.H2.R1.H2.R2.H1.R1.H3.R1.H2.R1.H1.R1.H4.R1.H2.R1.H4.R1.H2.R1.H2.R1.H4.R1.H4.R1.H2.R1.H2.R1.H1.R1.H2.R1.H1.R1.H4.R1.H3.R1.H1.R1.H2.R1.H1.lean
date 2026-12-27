import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 130855172161606) (lf 57349)) (node (lf 8412526040113757855906) (lf 138548666662936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047702584) (lf 7822239236948668891180) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 8560036922513145774088) (lf 1925315) (lf 1925315))) (node (node (lf 9740205152083657170950) (lf 3244397) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11068532865973856059404) (lf 105565330604086) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12101532526851584983048) (lf 828747552714588168) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13429788191944845590604) (lf 129751768203276) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 29139004497941) (lf 13691805772) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 9297978751853001097240) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 138001997414432) (lf 6510223437) (lf 6510223437)) (node (lf 1135041812513980596) (lf 108861718052886) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31338296188937) (lf 954870334661230632) (lf 31338296188937) (lf 31338296188937)) (node (lf 7084382990303170461848) (lf 1008900880973791262) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 614427) (lf 1130534361642156102) (lf 614427) (lf 614427)) (node (lf 3383707) (lf 129753378816036) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3490121) (lf 129757942218856) (lf 1597587)) (node (lf 8486322024707362447522) (lf 11677319198) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630403) (lf 7527136368864564609070) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 8560181037701221892104) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 123158724870216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 630859) (lf 1130494775330652172) (lf 630859) (lf 630859)) (node (lf 909419) (lf 6789140487533087719438) (lf 909419) (lf 909419))) (node (node (lf 99516339658901) (lf 734172511369134104) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 819740897712521244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 16845668388) (lf 14295916691) (lf 14295916691)) (node (lf 135805928128694) (lf 11140382752) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1286299) (lf 954870335466537012) (lf 1286299) (lf 1286299)) (node (lf 2056381) (lf 963870381587218462) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 15838961772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408153) (lf 8560226090190170095654) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 11342766245) (lf 112161460944936) (lf 11342766245) (lf 11342766245)) (node (lf 117111478853765) (lf 7896125296833490157620) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798663) (lf 8781713103371979554824) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093893) (lf 10469531676) (lf 112710479093893) (lf 112710479093893)) (node (lf 1581231) (lf 7822122132363240767512) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114947084) (lf 1130511268139532302) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941737) (lf 135249460641806) (lf 1941737) (lf 1941737))) (node (node (lf 30238650343447) (lf 774704902311346204) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 9297933718055750565916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 1044926383417786406) (lf 134705007206597) (lf 134705007206597)) (node (lf 1711436585662906428) (lf 1044943972181000224) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 18144022421519) (lf 1008911876090257472) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094074925) (lf 7379472340983537303592) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 1130537662727225452) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 8781587028970692018232) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 100067235512366) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 963880284776317062) (lf 9298113881832055013440) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282128667113555558440) (lf 7674593209172499939340) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95667109314694) (lf 12080144436) (lf 95667109314694) (lf 95667109314694)) (node (lf 64324987412517) (lf 7084306412609045069848) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 10403086356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 114359142055956) (lf 2007157) (lf 2007157))) (node (node (lf 819738705199775878) (lf 98966985670686) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362543157) (lf 8265006121918684200988) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 13153894427) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224555201) (lf 140753863868448) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 319523) (lf 1135024764781297750) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 7822320299542938452008) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095056) (lf 738665108095631368) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506479) (lf 127556503011396) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 8707908146763358076998) (lf 1138821)) (node (lf 1368103) (lf 95667980976156) (lf 1368103) (lf 1368103)) (node (lf 1441187618913452064) (lf 8265006130714777223212) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 8929278100447367282850) (lf 7231952413996934955016) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111943) (lf 3252619) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611234445) (lf 117659958689846) (lf 11611234445) (lf 11611234445)) (node (lf 110514274869385) (lf 1130517864806744072) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 1153051256375050252) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004465157) (lf 14362001443) (lf 29139004465157) (lf 29139004465157)) (node (lf 6936804533563976614036) (lf 8265006119719660945432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 127553751547936) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 130851950936086) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 900827139401121836) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845361676440) (lf 918829986595848222) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810635) (lf 13959913552) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 8707908128071660404772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 130857722298476) (lf 1409359877)) (node (lf 1384489) (lf 13422362654) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 9298023799943902789678) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 8560226073697495678984) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 123158993305676) (lf 11745419407) (lf 11745419407)) (node (lf 1053954476615417994) (lf 1130517865075179532) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911023) (lf 7674674275065304383502) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136316053) (lf 810737553325326360) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957927) (lf 1008892084880654364) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1130537657895387172) (lf 1744981) (lf 1744981)) (node (lf 7986913337) (lf 936849882931986464) (lf 7986913337) (lf 7986913337))) (node (node (lf 18143888187405) (lf 1135006073083625524) (lf 18143888187405) (lf 18143888187405)) (node (lf 2056383) (lf 954868679756480542) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 16846323828) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 135251071254566) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 138549740404776) (lf 101716168335497) (lf 101716168335497)) (node (lf 7822338331541218279556) (lf 7822284278442500816950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 9002650696090946486284) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095354028164) (lf 548894) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105564794618024) (lf 774702701744472088) (lf 105564794618024) (lf 105564794618024)) (node (lf 114912724082829) (lf 1130517865209397262) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248886993) (lf 9076897040647423164430) (lf 17248886993) (lf 17248886993))) (node (node (lf 47832447049751) (lf 878301993364799516) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 7822203199355556839452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990909030104334484) (lf 140754334040102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224719037) (lf 1044949469739221024) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18144022470681) (lf 1135017070347386952) (lf 18144022470681) (lf 18144022470681)) (node (lf 8389107757) (lf 7084360464600666636328) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 140754334629998) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 135252279214136) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 116559910174766) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 9298122893429356281928) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 7674674273965792755724) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 7895981166252251250712) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747527) (lf 1130537656821645332) (lf 7449747527) (lf 7449747527)) (node (lf 8389566565) (lf 135249863294996) (lf 8389566565) (lf 8389566565))) (node (node (lf 963870386017198214) (lf 107214597963806) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 35737953443865) (lf 9298077833243826683932) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116066455) (lf 1130533261996294212) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 8707610890496253411364) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 10200793112) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 7896125290236420390952) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652176) (lf 1044909887320227848) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375413) (lf 135253084520516) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 134154378182736) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 109961632350236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197728441) (lf 7822338316140471222316) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 7674728314962298044424) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218149) (lf 112163071557696) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 1130531058946473992) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 738668406630514702) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840614172431630340) (lf 15033172003) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 9298077831044803428376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 17181925408) (lf 123159329734856) (lf 123159329734856)) (node (lf 974935) (lf 747687700647411744) (lf 974935) (lf 974935))) (node (node (lf 84122707067016) (lf 819750793317302307) (lf 84122707067016) (lf 84122707067016)) (node (lf 516147) (lf 864790088797028382) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1130533262801600592) (lf 1827019) (lf 1827019)) (node (lf 3244303) (lf 1153055656032239652) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 135256305746036) (lf 4630618117)) (node (lf 31338833174537) (lf 15033171998) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943860034904130) (lf 8264961099116549947444) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 129751499767816) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932939) (lf 3473791) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040452239) (lf 138552693194836) (lf 16040452239) (lf 16040452239)) (node (lf 59928551710789) (lf 1130533258238197772) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958125) (lf 8781532962685419290638) (lf 1958125) (lf 1958125))) (node (node (lf 6641530511650192507012) (lf 954852741401444376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505339063) (lf 7527028272577902870556) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308438262509879364) (lf 1130504672680280102) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716105719864) (lf 140749836845088) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 85837127663780156267462668) (lf 954870335600754742) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 1008916274136809502) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 1130533264412213352) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 7674728341350577111096) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1543577607) (lf 1543577607)) (node (lf 15637749925) (lf 105564659515436) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 8265042165009354391606) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 9395503116) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 11543085091) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 918817891967811608) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 1071941932995690510) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153052362330144976) (lf 9932374036) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 84023517546408279848181766) (lf 918841536836894748) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772813337) (lf 9297969746852769595420) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653250196) (lf 12349300792) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445872513899808129212) (lf 15570108448) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53328528793625) (lf 963882481382768716) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980123837) (lf 8264952085320225423400) (lf 16980123837) (lf 16980123837)) (node (lf 53332555735073) (lf 76974940848136) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309863) (lf 7674737355146901635140) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 100067638165556) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874311) (lf 9298167936022699835476) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 1153022669072302092) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 7527055291976643887128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7449698319) (lf 16845553686) (lf 7449698319) (lf 7449698319)) (node (lf 68727329300533) (lf 828744798566613014) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13745439023113) (lf 116559171977246) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 864783491727163422) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 140754334285892) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293443) (lf 8560118002699601379364) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 98966247473176) (lf 29140078370853) (lf 29140078370853)) (node (lf 516143) (lf 6715398563727063498796) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 90169080578056) (lf 1990885) (lf 1990885)) (node (lf 3506485) (lf 1153049061109858372) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 8781695128555888640080) (lf 1204363)) (node (lf 127005875314855) (lf 123155772080156) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 9298167914032467279916) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 9002893888271801679880) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709974640019669132) (lf 138551351017536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 140754333794312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590605) (lf 9529720846) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339626131) (lf 16912449571) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 756690501989810204) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704933395) (lf 1130504672546062372) (lf 5704933395) (lf 5704933395)) (node (lf 135805995245751) (lf 1098968476816801824) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101165338624136) (lf 1008901980485607470) (lf 101165338624136) (lf 101165338624136)) (node (lf 11584834534455200006170) (lf 1135006070465789982) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056403) (lf 1130538760359821392) (lf 2056403) (lf 2056403)) (node (lf 3293461) (lf 1153022670817132582) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 1153055660595642472) (lf 9463472261)) (node (lf 57728185999397) (lf 98967321215016) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 9298023803242437673012) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 17180983304) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 10939990040) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953444525) (lf 702645106767003672) (lf 12953444525) (lf 12953444525)) (node (lf 59928551661581) (lf 738675560569667598) (lf 59928551661581) (lf 59928551661581)) (node (lf 2105583) (lf 127552879132686) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 1134996726496591896) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 7084324429206577840156) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262509764628) (lf 936839992360697894) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056427) (lf 1044942872669356064) (lf 2056427) (lf 2056427))) (node (node (lf 990878240020267148) (lf 918839888039215168) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 1135023662652096542) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1130538761970434152) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 108863999754296) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 2617434119) (lf 2617434119)) (node (lf 12416524425) (lf 117659287601196) (lf 12416524425) (lf 12416524425)) (node (lf 118210990497927) (lf 7896125303430559924288) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 90169349013516) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154370575) (lf 11678277678) (lf 3154370575) (lf 3154370575)) (node (lf 16308953267) (lf 1134990677302820888) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 1130494775867523092) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 101165002326036) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879239) (lf 963856087936163868) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655849) (lf 7379562406379015110684) (lf 3825655849) (lf 3825655849)) (node (lf 1540295949585891398) (lf 1130537659237564472) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 25636487230) (lf 16509747232) (lf 25636487230) (lf 25636487230))) (node (node (lf 53330676293661) (lf 963886874261880899) (lf 53330676293661) (lf 53330676293661)) (node (lf 12684992669) (lf 7527136365566029725736) (lf 12684992669) (lf 12684992669)) (node (lf 193520556703776) (lf 6789068426640514777096) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440941) (lf 114362363281476) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740061028098481635332) (lf 3178857) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403964941) (lf 116560312827956) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 738675560167014408) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930564993069) (lf 114358605185036) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 29139004465171) (lf 13423370312) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447589) (lf 7084369463003828371480) (lf 103916265447589) (lf 103916265447589)) (node (lf 1504262754050588686) (lf 90170355646496) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 139104664461525) (lf 101165136543766) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759301641) (lf 138549404860446) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719513) (lf 810742494416699422) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 1044943975603830854) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 107763145932836) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 112160387203096) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 8264952087519248678956) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1153011673687425032) (lf 1990887) (lf 1990887)) (node (lf 3522871) (lf 8707800060372300988486) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 134153707094086) (lf 155655)) (node (lf 8412490009117514285188) (lf 10469228572) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779568160) (lf 9297978762848117375020) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 8707610875103090622472) (lf 1925283) (lf 1925283))) (node (node (lf 9740205152083657170948) (lf 3309933) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 90673421238057828838834188) (lf 109963377180726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12101532530700077006856) (lf 1130504670667014152) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13429720636300764741676) (lf 134149814779916) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190542357) (lf 14228414548) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 7527136356769936703512) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223433) (lf 114359611818016) (lf 6510223433) (lf 6510223433)) (node (lf 1135041812513849524) (lf 114359276273686) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10330428900450345598996) (lf 963862690173468712) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 864792845495992488) (lf 1135001672419213342) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1558296054108602394) (lf 1130537660177088582) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3178761) (lf 130852890460196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 134155988795496) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 12080021534) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 7822284274044454305838) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 11745452199) (lf 138551887888456) (lf 11745452199) (lf 11745452199)) (node (lf 15772262603) (lf 1130504670935449612) (lf 15772262603) (lf 15772262603)) (node (lf 909415) (lf 90169483231246) (lf 909415) (lf 909415))) (node (node (lf 117108525703317) (lf 89620398456856) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 864776894657314844) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 1044925283906158628) (lf 16309215443) (lf 16309215443)) (node (lf 1112522164304265398) (lf 1044926379994693664) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269907) (lf 963869287243235380) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 1008906378532012062) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 16846258284) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 1153035864956862502) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 116559507521576) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377247941) (lf 9298077846437966217268) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 1153051256106614792) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 13087506460) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417385) (lf 7895909108658213191704) (lf 1417385) (lf 1417385)) (node (lf 100344827939107644646129676) (lf 891797947900542990) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248919761) (lf 8781695092272004923406) (lf 17248919761) (lf 17248919761))) (node (node (lf 47830836387863) (lf 878296495806578716) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 6715398554930970476572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 1130531060959739942) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711436585126035516) (lf 1071965570347876384) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10551816850933027127318) (lf 1135012667535679552) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4094074909) (lf 9297933724652820332584) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 1130537662861443182) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 127555697705016) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 105564793733166) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 9298167925027583557696) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257865) (lf 91268860657676) (lf 15638257865) (lf 15638257865))) (node (node (lf 11678113930) (lf 13087703092) (lf 11678113930) (lf 11678113930)) (node (lf 31339638464533) (lf 6641602569237720039448) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 16845537300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566579) (lf 127553281785876) (lf 8389566579) (lf 8389566579))) (node (node (lf 963853893275631750) (lf 98960543219742) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339638497305) (lf 9298023790048298139676) (lf 31339638497305) (lf 31339638497305)) (node (lf 118211661586583) (lf 13154607172) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248821441) (lf 6789149506826970382372) (lf 17248821441) (lf 17248821441))) (node (node (lf 352291) (lf 1135024762163740739) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 8265042157312772997160) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 747672307484590088) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522863) (lf 129755526299716) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1153049061244076102) (lf 1204357)) (node (lf 30239724216359) (lf 98966515908636) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575609) (lf 9298023798844391161900) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 101164197019656) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325701) (lf 3375481) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739125901) (lf 123157516910646) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 10402988040) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639757) (lf 9003083041655174840332) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190509573) (lf 14362632278) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759972) (lf 9298023787849274884120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 138004279394336) (lf 14027432137) (lf 14027432137)) (node (lf 974963) (lf 134150485868566) (lf 974963) (lf 974963))) (node (node (lf 101715094462601) (lf 963864889196724268) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 954858784151683102) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 16846028880) (lf 2056413) (lf 2056413)) (node (lf 3178765) (lf 9003056033251550101540) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 134156257230956) (lf 2483101701)) (node (lf 31338833174565) (lf 13690830878) (lf 31338833174565) (lf 31338833174565)) (node (lf 55531042086981) (lf 8265042160611307880494) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 8707800026287440527368) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 138552156323916) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 10403020812) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 101164599672846) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626117) (lf 864774695835664408) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669491) (lf 1134992876326076444) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 140748495478820) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986815033) (lf 12348489760) (lf 7986815033) (lf 7986815033))) (node (node (lf 85837127537679366701088780) (lf 1135014320561684532) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1466539) (lf 1008911876090232862) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 16846340214) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 8707908129171172032550) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160359) (lf 95669054717996) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412634141899923931268) (lf 8265006136212335362102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 9076437672385918910476) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 1597470) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 783709901133430808) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 10403037198) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105577) (lf 6789077440436839301140) (lf 2105577) (lf 2105577))) (node (node (lf 84023517438318590189256710) (lf 864776894858919964) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 7895990175650529263644) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364884) (lf 1130511270958104632) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445872513900345131228) (lf 1071971067906097184) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 35736342749213) (lf 954875276826345507) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389107741) (lf 7379508369780556333096) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 1130538762775740532) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 1153049060304551992) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 117659421818926) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 9298167929425630068808) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 101164465455116) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 12885426211) (lf 3422724115) (lf 3422724115)) (node (lf 93089501971846011145191444) (lf 9297933715856727310360) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436399631) (lf 747682760361295894) (lf 5436399631) (lf 5436399631)) (node (lf 8389566549) (lf 9076843000750429503508) (lf 8389566549) (lf 8389566549))) (node (node (lf 963870385950048390) (lf 109955995164702) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543145) (lf 9298113862040845713436) (lf 4362543145) (lf 4362543145)) (node (lf 1108007568553951430) (lf 1130534361507938372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 9002758795676143108132) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 92369177608216) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 9298077839840896450600) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 140746615422984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 17181474884) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 135253889826896) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 112160655638556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17248559289) (lf 7896161321232462676012) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 107761266884616) (lf 7315693637) (lf 7315693637))) (node (node (lf 756688309476966532) (lf 3506553) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12684992653) (lf 116561118134336) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035209) (lf 1130533257969762312) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980484301) (lf 747675606019473422) (lf 16980484301) (lf 16980484301))) (node (node (lf 86321931657363) (lf 15033720928) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 7896161310237346398232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 747687708499165220) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 828752495148040224) (lf 974903) (lf 974903))) (node (node (lf 101165338640532) (lf 864786790262095907) (lf 101165338640532) (lf 101165338640532)) (node (lf 516139) (lf 918833285130780702) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1071971070926241872) (lf 2056415) (lf 2056415)) (node (lf 3178773) (lf 101166210285606) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3539279) (lf 17181868148) (lf 2483200005)) (node (lf 57728185999399) (lf 16912449566) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 7527136372163099492404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 130851011411976) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888517) (lf 3506559) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384938639) (lf 123159664394326) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 1130537656284774412) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248936169) (lf 108861181181966) (lf 17248936169) (lf 17248936169))) (node (node (lf 7822122132367603810436) (lf 954846689523949592) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 7822176177757792567324) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200348022960848916) (lf 1130511269750145062) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206715971502136) (lf 891820483057057824) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 103914386137229) (lf 963870386754863158) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056363) (lf 954875276826345502) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 1071984265065775208) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 107764488110136) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 109962706092076) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839069255) (lf 7896125297933001785398) (lf 5839069255) (lf 5839069255)) (node (lf 16040911015) (lf 1098955282677235724) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080497675) (lf 11544059948) (lf 2080497675) (lf 2080497675)) (node (lf 12148170899) (lf 954846689523646488) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 1130534357884059662) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986913395) (lf 90169885884436) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834835) (lf 954852741669879836) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 7084369465202851627036) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 16845832248) (lf 1761367) (lf 1761367)) (node (lf 9335178535360133824700) (lf 15838576672) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53330676293663) (lf 963882476215304259) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685058221) (lf 9297969753449839362088) (lf 12685058221) (lf 12685058221)) (node (lf 193520556802128) (lf 8559919828922833928200) (lf 193520556802128) (lf 193520556802128)) (node (lf 3457321) (lf 108864805060676) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40133852209159) (lf 3260771) (lf 40133852209159) (lf 40133852209159)) (node (lf 8633859947400709554314) (lf 105565196386356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 1130480481410842632) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 107761535320076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 13422362659) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 7822203197156533583896) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449665551) (lf 1044920335768289302) (lf 7449665551) (lf 7449665551)) (node (lf 68727329169461) (lf 10066591766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301653) (lf 116553870237726) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974313) (lf 1008898681950502942) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553853078) (lf 1130517868967493702) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3318163) (lf 9002839860469435924516) (lf 3318163) (lf 3318163))) (node (node (lf 29140078338053) (lf 100065759117336) (lf 29140078338053) (lf 29140078338053)) (node (lf 516127) (lf 7084333445201925619756) (lf 516127) (lf 516127)) (node (lf 1876163) (lf 8560027915313891016712) (lf 1876163) (lf 1876163)) (node (lf 3522869) (lf 1153051260133146692) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 1153049061915164752) (lf 1335435)) (node (lf 100617059360903) (lf 138548935098396) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 7084360467899201519662) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1153029265873731592) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812294652502150) (lf 3375485) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433647) (lf 112163608428616) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 1130481581190922252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127393965) (lf 1044913185855111182) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525670547) (lf 16912769148) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 774704900767727644) (lf 65424767508503) (lf 65424767508503)) (node (lf 102158438002440724053245970) (lf 891802896575283236) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805189939383) (lf 140748494503968) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 237595) (lf 878301994975412276) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 864791188308672542) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 140754334384208) (lf 1728667) (lf 1728667)) (node (lf 3162391) (lf 107763280150566) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 9003083094431732973676) (lf 10000343173)) (node (lf 57727112224777) (lf 100066832859176) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 8265042163909842763828) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 8707908112678497615880) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093899) (lf 10201096216) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433773) (lf 6420169582758764707864) (lf 1433773) (lf 1433773)) (node (lf 100344827939109294114947140) (lf 747682759824424974) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958097) (lf 129751902421006) (lf 1958097) (lf 1958097))) (node (node (lf 17044108140563) (lf 1134990677303123992) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802505322663) (lf 7527046286976412385308) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 1130517866820010022) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 140750642249760) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873428) (lf 918839882200670272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575917) (lf 6641602578033813061672) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 140754334580840) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 8781541992974418231352) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 4765048839) (lf 4765048839)) (node (lf 15637881001) (lf 123156845821996) (lf 15637881001) (lf 15637881001)) (node (lf 127007083520135) (lf 9298077853035035983936) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870068535266164902) (lf 8560027917512914272268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448981879698046982) (lf 11677491246) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8929043885775664726162) (lf 6346436649659320827928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 1130504671472320532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 107762072190996) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782161559) (lf 1134992876326379548) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 7527136358968959959068) (lf 3825655833) (lf 3825655833)) (node (lf 1540278906820018198) (lf 140754334187576) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 210014640652350) (lf 2097184) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 53330676293657) (lf 1008922871206674499) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980091053) (lf 7822284270745919422504) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490641) (lf 81372987424776) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 8560226106682844512324) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205143286557491204) (lf 3211625) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 117659824472116) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 1130493675550572552) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 8560226075896518934540) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46731190509587) (lf 13690830883) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447573) (lf 7527091320773662916632) (lf 103916265447573) (lf 103916265447573)) (node (lf 1504262753647902734) (lf 91269867290656) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 139104664461493) (lf 9002839852772854530070) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143619751945) (lf 138546787147806) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107875993) (lf 819749693805658142) (lf 101717107875993) (lf 101717107875993)) (node (lf 761883) (lf 1130531063107223622) (lf 761883) (lf 761883)) (node (lf 3482023) (lf 108862657576996) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063557) (lf 116558433779736) (lf 99517145063557) (lf 99517145063557)) (node (lf 105565935550638) (lf 9297969755648862617644) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892547) (lf 6789149491433807593480) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 1153035867104346182) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 135253218738246) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 92369446043676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702560) (lf 7527136367765052981292) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990851) (lf 9002758780282980319240) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532865973856010252) (lf 112162400469046) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 1130511267736879112) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980484331) (lf 135249326424076) (lf 16980484331) (lf 16980484331))) (node (node (lf 29138736029701) (lf 14227767363) (lf 29138736029701) (lf 29138736029701)) (node (lf 134702859460757) (lf 7822284261949826400280) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395977) (lf 1269792) (lf 53331750395977) (lf 53331750395977)) (node (lf 1103514964915290292) (lf 127553416003606) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330428900450345582600) (lf 963862685005930536) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 864792845495992472) (lf 819750793317302302) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 1130538759688732742) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 135250937036836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3391821) (lf 135255500439656) (lf 1089541)) (node (lf 8486322021408760414342) (lf 12214255646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728707) (lf 7896071250339426730030) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1153030365385375752) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 11745452175) (lf 116561923440716) (lf 11745452175) (lf 11745452175)) (node (lf 13758980235) (lf 1130511268005314572) (lf 13758980235) (lf 13758980235)) (node (lf 909359) (lf 1153012773601722382) (lf 909359) (lf 909359))) (node (node (lf 99516071190661) (lf 83567380250648) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104703966975552176150) (lf 918820090991067164) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 1130531060825522212) (lf 14430134419) (lf 14430134419)) (node (lf 135805122822326) (lf 140748628738080) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1269899) (lf 963869282075697204) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 1135007169977434142) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 16846274670) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 127554489745446) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 12416524455) (lf 117659019165736) (lf 12416524455) (lf 12416524455)) (node (lf 117111747289221) (lf 8265096207105371308084) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 1153055654153191432) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552966797) (lf 286750) (lf 112711552966797) (lf 112711552966797)) (node (lf 1581229) (lf 8264843990133075312664) (lf 1581229) (lf 1581229)) (node (lf 100344827939109294114897932) (lf 1130512367651176462) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2105581) (lf 9003074035555431710734) (lf 2105581) (lf 2105581))) (node (node (lf 47832447000599) (lf 878297595318222876) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 7084333436405832597532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 1071947981182058534) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088509751603462204) (lf 140750776483872) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10551816850933027127310) (lf 918844288233209928) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8389107765) (lf 7084333443002902364200) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 1108016360619688046) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 129754720993336) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 109962840309806) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 7822338331533634011208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 8560036924712169029644) (lf 15638241481) (lf 15638241481))) (node (node (lf 11678113926) (lf 12214255651) (lf 11678113926) (lf 11678113926)) (node (lf 64325255864357) (lf 6715389545532692463640) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 1130533258775068692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679253) (lf 129752305074196) (lf 7852679253) (lf 7852679253))) (node (node (lf 963870386017198226) (lf 100066497314846) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825639465) (lf 7822338307344378200092) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068487) (lf 16845930564) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304157438144) (lf 91270471270436) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 417827) (lf 1135030259721961539) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 9298059825442386935848) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 828737101985218568) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309875) (lf 130855037943876) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 127557308317776) (lf 1335429)) (node (lf 30239321546759) (lf 100066027552796) (lf 30239321546759) (lf 30239321546759)) (node (lf 17248559295) (lf 8265042159511796252716) (lf 17248559295) (lf 17248559295)) (node (lf 7047258181) (lf 8560117987306438590472) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370117) (lf 3408249) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992677) (lf 138550679928886) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147913) (lf 16845438984) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484325) (lf 1153056753933271052) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 7822338305145354944536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 130852286480416) (lf 15101206733) (lf 15101206733)) (node (lf 7986896983) (lf 135249997512726) (lf 7986896983) (lf 7986896983))) (node (node (lf 101715094446217) (lf 963864884029186092) (lf 101715094446217) (lf 101715094446217)) (node (lf 499763) (lf 963865983540641822) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 1044949473161969744) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 1153049058962374692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 135255768875116) (lf 4630585349)) (node (lf 22542605918217) (lf 14227767326) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412128261) (lf 9298077843139431333934) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 1153035862943596552) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 117661971955796) (lf 12819226767) (lf 12819226767)) (node (lf 44535388921925) (lf 16845471756) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960233) (lf 8781478919489890746382) (lf 16040960233) (lf 16040960233))) (node (node (lf 117108525670533) (lf 918823944382414872) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 6346436651858344083484) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327672045589) (lf 140754334023716) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852597305) (lf 1044936275599491104) (lf 7852597305) (lf 7852597305))) (node (node (lf 85837127663781805736280084) (lf 900827140072210486) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1466523) (lf 1135012667535654942) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 2097179) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 9003056034351061729318) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 98967589650476) (lf 12416524453) (lf 12416524453)) (node (lf 8412670170696942895236) (lf 9298023804341949300790) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 81373255860236) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828892453707914) (lf 11275624488) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3691421747) (lf 819738698689265688) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 1044920335231418382) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908945) (lf 82473304375316) (lf 1908945) (lf 1908945))) (node (node (lf 84023517546408279848181778) (lf 900827138327379996) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 35737953558581) (lf 9297942725255005323292) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098995421161226388) (lf 1130512370469748792) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445872513900345131196) (lf 1098992666072973344) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53328528793629) (lf 954875276826345539) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953559221) (lf 7527082322370501181480) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 140753863868443) (lf 15101321431) (lf 15101321431)) (node (lf 3227943) (lf 1153055657374416952) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 9298113888429124780108) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 8707691942095406694412) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 12886237248) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337380) (lf 6641611576436974796824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449747471) (lf 891797948437413910) (lf 7449747471) (lf 7449747471)) (node (lf 8389566517) (lf 9003074038853966594068) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 109964249595934) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 783718697226534942) (lf 4362543129) (lf 4362543129)) (node (lf 999917328870719638) (lf 1130537660042870852) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3219847) (lf 1153012775078117412) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 94568200896536) (lf 1466531) (lf 1466531)) (node (lf 516151) (lf 9298113868637915480104) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 8707908145663846449220) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 17181573200) (lf 1335431)) (node (lf 100617059377319) (lf 116558702215196) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 8265096202707324796972) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 8560172030501967134728) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803497552822404) (lf 3539321) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906218125) (lf 117660629778496) (lf 15906218125) (lf 15906218125)) (node (lf 1044949476249747652) (lf 1130534357481406472) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16980484269) (lf 891790796242812942) (lf 16980484269) (lf 16980484269))) (node (node (lf 99516071190675) (lf 15033172035) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 9298113859841822457880) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1130494776941264932) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 11006148640) (lf 7986667575) (lf 7986667575))) (node (node (lf 828746454143238280) (lf 918829986596020270) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516123) (lf 954862082686615582) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 1130534362313244752) (lf 1826971) (lf 1826971)) (node (lf 3195157) (lf 8560118003799113007142) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 17181884534) (lf 4630683653)) (node (lf 57727112241161) (lf 94569274638376) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 7822284277342989189172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 134149546344456) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 138552827412566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 1130538755796418572) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927441) (lf 114358739402766) (lf 16040927441) (lf 16040927441))) (node (node (lf 7822230218758660702340) (lf 963853888912908312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 6420241642551826022428) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879316) (lf 891803996086911014) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072827) (lf 936856480001851424) (lf 2072827) (lf 2072827))) (node (node (lf 121506572181645) (lf 963870381587324982) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056347) (lf 963882476215304222) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 1130534363923857512) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 8707746009480191049784) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160357) (lf 112161729380396) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 9298059838636526469184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 140746883858444) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603750407) (lf 11543273516) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308936883) (lf 963853888912605208) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 140754333843470) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679219) (lf 91269397528596) (lf 7852679219) (lf 7852679219))) (node (node (lf 118207768879251) (lf 954848888547205148) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 7822239228152575868956) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426781003799) (lf 1130531062167699512) (lf 65426781003799) (lf 65426781003799)) (node (lf 25636552814) (lf 15972810784) (lf 25636552814) (lf 25636552814))) (node (node (lf 35736342732825) (lf 1135019264605519939) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685058205) (lf 7084369471799921393704) (lf 12685058205) (lf 12685058205)) (node (lf 193520556802080) (lf 8707502788712033533960) (lf 193520556802080) (lf 193520556802080)) (node (lf 3375405) (lf 8560181070686570725444) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133852209157) (lf 3309923) (lf 40133852209157) (lf 40133852209157)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 1130481580922486792) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 8560172032700990390284) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 13423108168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 9297942723055982067736) (lf 101716973740181) (lf 101716973740181)) (node (lf 1504262754050588742) (lf 1130531059885998102) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 139104664576213) (lf 6789140491931134230550) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 18143619768329) (lf 117658683621406) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107974297) (lf 1134999473395925022) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 13288824902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 9076626836764408348708) (lf 3326211) (lf 3326211))) (node (node (lf 55528894341157) (lf 105563317338136) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 9297942734051098345516) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 8707601867903835865096) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 114362497499206) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3408201) (lf 9003074071839315427408) (lf 1597579)) (node (lf 127005875364007) (lf 11274616862) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 7822239238048180518958) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 7674737322161552801800) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812294652502148) (lf 3391869) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049777679) (lf 116561655005256) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747592) (lf 1130484879725854732) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9298226494919463764140) (lf 1071934784021987342) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136283283) (lf 16912449603) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633258007) (lf 783712100156686364) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430150867) (lf 1130512369127571492) (lf 14430150867) (lf 14430150867)) (node (lf 135805928259798) (lf 828753594659684384) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 253979) (lf 918833285130903604) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 918834384642424862) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 15570526312) (lf 2056395) (lf 2056395)) (node (lf 3211543) (lf 8560172046994641551398) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 105564391079976) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 9298059832039456702516) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 9003056017858387312648) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835723) (lf 13087473688) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953444521) (lf 7084252369413516525592) (lf 12953444521) (lf 12953444521)) (node (lf 100344237589254090412032012) (lf 1130494775464869902) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248919785) (lf 130851414065166) (lf 17248919785) (lf 17248919785))) (node (node (lf 30238247673875) (lf 1135014318682636312) (lf 30238247673875) (lf 30238247673875)) (node (lf 135801968320663) (lf 7822194192156302082076) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 11141341222) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711436585663037532) (lf 936857579513495584) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 990895282651873420) (lf 954868679756505152) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575901) (lf 6715389554328785485864) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 1130534364192292972) (lf 16980386013) (lf 16980386013)) (node (lf 3522847) (lf 114361557975096) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9597689991) (lf 9597689991)) (node (lf 15637749897) (lf 138550008840236) (lf 15637749897) (lf 15637749897)) (node (lf 127008023044231) (lf 7896161332227578953792) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 1153011673955860492) (lf 1908841) (lf 1908841))) (node (node (lf 95667109314694) (lf 13087653934) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 6641584554839210524696) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 1130512368053829652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 8560172037099036901396) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 1135014318951071772) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542185) (lf 7822284264148849655836) (lf 35737953542185) (lf 35737953542185)) (node (lf 1540295949585891350) (lf 1130512371275055172) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 17249050849) (lf 1099008059235991584) (lf 17249050849) (lf 17249050849))) (node (node (lf 10625612834976808796184) (lf 1135023665269669972) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16980091037) (lf 8265006128515753967656) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474257) (lf 6789077433839769534472) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506477) (lf 8707800059272789360708) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068316684945203691532) (lf 123157382692916) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874249) (lf 747682759421771784) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930162339885) (lf 9002947933666353479692) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 46732801122323) (lf 13691543628) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702859493557) (lf 7822239225953552613400) (lf 134702859493557) (lf 134702859493557)) (node (lf 1712209) (lf 137999849668640) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 9076626829067826954262) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31338296188949) (lf 900827139132686376) (lf 31338296188949) (lf 31338296188949)) (node (lf 106115288703129) (lf 864785690750451742) (lf 106115288703129) (lf 106115288703129)) (node (lf 680011) (lf 1130533262130511942) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 114360215797796) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 117657945423896) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 7674593206973476683784) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 127556637229126) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 17181491270) (lf 1106053)) (node (lf 8412526040113556504708) (lf 94568469331996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047669792) (lf 7822284272944942678060) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990819) (lf 1153012773199069192) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234469) (lf 116560447045686) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 1130512367248523272) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726093) (lf 17181016076) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801155093) (lf 14228676692) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 7896071238244798824472) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513262256791060552) (lf 2056224) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135041811574325428) (lf 129752439291926) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84122774184073) (lf 900814488306475052) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495894168) (lf 864786790262095902) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810643) (lf 140754334302278) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 17181212708) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3440973) (lf 17181769832) (lf 872488965)) (node (lf 8486322024707295297670) (lf 12885426206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 8265006131814288850990) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 114358336749576) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 12819226791) (lf 117661435084876) (lf 12819226791) (lf 12819226791)) (node (lf 15772246155) (lf 1130512367516958732) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 7305739393590442262542) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108257235077) (lf 783709901133471768) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 954848888546902044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929188018558074372242) (lf 1071946881670430756) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913385) (lf 891813885987192864) (lf 7986913385) (lf 7986913385))) (node (node (lf 1286173) (lf 1008905279020490804) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 918839882200645662) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 16375832692) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 129753513033766) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (node (lf 11342766217) (lf 123156577386536) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172896167502018) (lf 9298167918430513791028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 8781289767206029213708) (lf 16040927463) (lf 16040927463))) (node (node (lf 774704907278172292) (lf 1335326) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1581225) (lf 9297861658262689251352) (lf 1581225) (lf 1581225)) (node (lf 114912724082885) (lf 936833944174329870) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941713) (lf 1153052356020912142) (lf 1941713) (lf 1941713))) (node (node (lf 30238650327059) (lf 810737553593761820) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 7527055294175667142684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364932) (lf 1130537658029604902) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304224719085) (lf 13959299104) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551816850382935736334) (lf 963880277192015939) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 6715425583125804515368) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 140753461534830) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 134152767569976) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 11745468587) (lf 112161863598126) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 8265060189303468556360) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638012073) (lf 7231952416195958210572) (lf 15638012073) (lf 15638012073))) (node (node (lf 95667109314694) (lf 12215148598) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864341) (lf 7084324427007554584600) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436432455) (lf 1130534358286712852) (lf 5436432455) (lf 5436432455)) (node (lf 68727329415221) (lf 134150351650836) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026202252887867526) (lf 100060054863902) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 7896125283639350624284) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 1130531062973005892) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 85772107743256) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 7822338313941447966760) (lf 532543) (lf 532543)) (node (lf 140752589668560) (lf 9127067656) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326259) (lf 134153572876356) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 129756331606096) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 105563585773596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559225) (lf 9298059827641410191404) (lf 12953559225) (lf 12953559225)) (node (lf 7047258149) (lf 7305793433487435923464) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111941) (lf 3424633) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611185293) (lf 109964048269376) (lf 11611185293) (lf 11611185293)) (node (lf 114912455598217) (lf 1044920334828765192) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676941) (lf 81373390077966) (lf 15906676941) (lf 15906676941))) (node (node (lf 83417800140907063963435012) (lf 14362894422) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 7896125281440327368728) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 17181138976) (lf 15101206729) (lf 15101206729)) (node (lf 974951) (lf 17181098006) (lf 974951) (lf 974951))) (node (node (lf 828746454143238280) (lf 1135014320024813612) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499739) (lf 1135002771930857502) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 1130531063778312272) (lf 1827027) (lf 1827027)) (node (lf 3211535) (lf 9003083054849314373668) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 135255903092846) (lf 1409392645)) (node (lf 57727112241189) (lf 14362001438) (lf 57727112241189) (lf 57727112241189)) (node (lf 55530505150469) (lf 9298122879135705120814) (lf 55530505150469) (lf 55530505150469)) (node (lf 9003074085041038983332) (lf 127552476479496) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957888523) (lf 3441023) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040583343) (lf 123159530176596) (lf 16040583343) (lf 16040583343)) (node (lf 59928820162635) (lf 1130531059214909452) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960209) (lf 107761669537806) (lf 16040960209) (lf 16040960209))) (node (node (lf 117110136348821) (lf 918817891968114712) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091735) (lf 6715371533333206204444) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 828753601303609382) (lf 64327135043605) (lf 64327135043605)) (node (lf 206716105818168) (lf 1098979471933243424) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 85837127663781805736280076) (lf 954863187500105782) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2056371) (lf 918844280247222302) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 2097403) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 1153049059096592422) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 11342749833) (lf 100067101294636) (lf 11342749833) (lf 11342749833)) (node (lf 8412670172895966150788) (lf 7896107283534492270646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 82472767504396) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 92487031301390908245950482) (lf 864774695634059288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323589) (lf 1130531059349127182) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105553) (lf 828743699054985236) (lf 2105553) (lf 2105553))) (node (node (lf 84023517546404981246148614) (lf 918820090991370268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 7527082315773431414812) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 1130517868027969592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513900345000124) (lf 140751447654432) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 35736342749209) (lf 954875284275494988) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559197) (lf 7822230227550390878248) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 140754334695542) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 1153056756886061112) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 138550143057966) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 9298122895628379537484) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 9076626823570268815372) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570224147) (lf 12885450816) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025198314593337364) (lf 7084333434206809341976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5033746447) (lf 10403102742) (lf 5033746447) (lf 5033746447)) (node (lf 7852433461) (lf 1153055654958497812) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143619768341) (lf 112155286855710) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825541145) (lf 819747494782369822) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568553951382) (lf 1130538759554515012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260675) (lf 101166076067876) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 95667712540696) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 9298167911833444024360) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 6789140484234552836104) (lf 1925349) (lf 1925349)) (node (lf 3473717) (lf 9076843027138708570180) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 8707908152260916215888) (lf 1597575)) (node (lf 100616656707719) (lf 117658213859356) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 9298113870836938735660) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 8707745983091911983112) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812293645844612) (lf 3187075) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130303739076749) (lf 123158187999296) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 1130537656016338952) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906480301) (lf 936826793187606542) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108257235091) (lf 15033983072) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 9298122867041077215256) (lf 31339772698647) (lf 31339772698647)) (node (lf 7718215763) (lf 828752501791981604) (lf 7718215763) (lf 7718215763)) (node (lf 7986667575) (lf 1044925280483049504) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165338640520) (lf 963865983540813870) (lf 101165338640520) (lf 101165338640520)) (node (lf 417835) (lf 1008905279020367902) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1130537660848177232) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 9076626837863919976486) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 1153051262549065832) (lf 4630814725)) (node (lf 31338833158153) (lf 95668786282536) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 8265006135112823734324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 135249057988616) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121270128132100) (lf 10200834072) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11745468585) (lf 138553498501216) (lf 11745468585) (lf 11745468585)) (node (lf 59928820162573) (lf 698140415144149006) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958121) (lf 8781587005880947834894) (lf 1958121) (lf 1958121))) (node (node (lf 7822230220957683957892) (lf 1008889885857701912) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 6641602571436743295004) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308434414017740820) (lf 1130512369261789222) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056435) (lf 13153894432) (lf 2056435) (lf 2056435))) (node (node (lf 846763051944411276) (lf 1135007172595253302) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 1135019264605519902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 1130537662458789992) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 7674737348549831868472) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 1543626759) (lf 1543626759)) (node (lf 128104447385737) (lf 116559775957036) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023060679) (lf 7822338327135587500096) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 6789140486433576091660) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080497671) (lf 13087637548) (lf 2080497671) (lf 2080497671)) (node (lf 12282388627) (lf 1008889885857398808) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 1130493676355878932) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 8560036929110215540756) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834823) (lf 954870333855924252) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543159) (lf 9297978754052024352796) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 1130533261190987832) (lf 65426780905495) (lf 65426780905495)) (node (lf 25636552766) (lf 16375513120) (lf 25636552766) (lf 25636552766))) (node (node (lf 53328528777241) (lf 963886879429279828) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980091061) (lf 7527091329569755938856) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401323032608) (lf 8781289765007005958152) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3391789) (lf 1153030369411907652) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926082057) (lf 3342691) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964965) (lf 112162266251316) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 1130484879457419272) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478765) (lf 108861046964236) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 7084360455804573614104) (lf 134702322573461) (lf 134702322573461)) (node (lf 1504246260973486094) (lf 1071941933532561430) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 139104664576181) (lf 1153012774138593302) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31338296188951) (lf 117653516083230) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115288719529) (lf 783720896249823262) (lf 106115288719529) (lf 106115288719529)) (node (lf 761939) (lf 16845946950) (lf 761939) (lf 761939)) (node (lf 3416479) (lf 1153022670682914852) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414891845003001860) (lf 109961363914776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 7527082324569524437036) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 9002749773083725561864) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 8560226107782356140102) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 1153051260938453072) (lf 1335443)) (node (lf 6715398561535624495238) (lf 11543085086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 108860778528776) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 11142112669538808283150) (lf 117661166649416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044949476249731208) (lf 747682759690207244) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 140747018076174) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 16913031292) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 810733698323562524) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 11007123492) (lf 16309199059) (lf 16309199059)) (node (lf 135805928259766) (lf 936839987327189024) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 221203) (lf 954862087988478004) (lf 221203) (lf 221203)) (node (lf 1548459) (lf 954863182198259742) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 16846225512) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 108862791794726) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 10920940896786378440740) (lf 109962437656616) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 125908377215173) (lf 7822338320538517733428) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 1153049057083326472) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049477) (lf 10940022812) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433769) (lf 7526974227183351070744) (lf 1433769) (lf 1433769)) (node (lf 100344827885064449117683724) (lf 1130504671069667342) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906709713) (lf 134149948997646) (lf 15906709713) (lf 15906709713))) (node (node (lf 17044108140551) (lf 85766403506204) (lf 17044108140551) (lf 17044108140551)) (node (lf 7010591510958326464662) (lf 8264916049926136627228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319253) (lf 16845684774) (lf 134704470319253) (lf 134704470319253)) (node (lf 1711436585663037500) (lf 13288128544) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 8117414155484147122316) (lf 963875879145463872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 7084324435803647606824) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 1099008059235991579) (lf 15101304989) (lf 15101304989)) (node (lf 3178785) (lf 8707800052675719594040) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 98967723868206) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575462789314) (lf 8265096213702441074752) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047028777) (lf 6789149493632830849036) (lf 7047028777) (lf 7047028777))) (node (node (lf 9597698182) (lf 12080930868) (lf 9597698182) (lf 9597698182)) (node (lf 31339638579237) (lf 6715371531134182948888) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707800064226900869260) (lf 1130517865612050452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056519836713138) (lf 108861583835156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145159) (lf 94562496643102) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542169) (lf 7896071240443822080028) (lf 35737953542169) (lf 35737953542169)) (node (lf 1540295949585793046) (lf 1130517868833275972) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 17249050817) (lf 140753461166112) (lf 17249050817) (lf 17249050817))) (node (node (lf 303139) (lf 1135023667417153620) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 7527172394363048755240) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 82472499068936) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457327) (lf 1153035866970128452) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869319544422404) (lf 3342697) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532865973856059428) (lf 138550545711156) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12101532530700077023300) (lf 1130494775062216712) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 68726792233005) (lf 127552744914956) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 15944596496389) (lf 13690830915) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973625493) (lf 7896026202248525037592) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 101165472088096) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513980628) (lf 107762206408726) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31337759285257) (lf 918841537642201128) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973658265) (lf 954857684640038942) (lf 101716973658265) (lf 101716973658265)) (node (lf 679963) (lf 1071965573368102982) (lf 679963) (lf 679963)) (node (lf 3547567) (lf 127554355527716) (lf 3547567) (lf 3547567))) (node (node (lf 6641602578041397330052) (lf 123155503644696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238779568160) (lf 7527091331768779194412) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 91268592222216) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 129755660517446) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p31325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46662a98720a32f0a4c14483b68ae7164426d45718ae2163c2b9519580de1eca444c51d0add1f2620f87c88f0f217c3c343478caa018c2324345868a0e8c1a347cd8dfe0b54381479181b61f344448790a327002c0038160a323001c0b1445f8842117a3cfc8850f3d0c4e0348462861f0c4c1ce830ea31f16e48c6c5cd0bc1431603790c4a317048c2e2854aa31314243835187877e0ee41dd8bfaa30b00e404980110195460e795816982fe3b420b2c169002605928c0d18123063c5c11b8f2ca30708ec11e8f12a30337a46f282391bc145fe0f3804303fd45f61f2911295ef0dbc1b58af6a2f73b4479581731de51c1e2dc85e08e071c1c2f88702a2f3006405d906aa2ef16f428791758eba17928b9c8a30fb7221c3ed51718dda1bbc630516f8c5a081a29ec53d0b4145b605180c6a2d71b5c38051698dae18a4380516786620cac1db516387f20cfa755d1631d5545960788162a2bf457c73551639d721cb475f51618d4a13e4412889f105d21fe400887ea2bf3a0c3968e7ea2bb4034808872d1f79456e0788134a2b304bc1865157814603828aac0a301951c9639a87648e431c842fc8724844f195c11345e9883e16e42dd844e8bcf17a42c285e6a2a722d43ffc399101e1ffa8a8c8af0fef22443fb514f883e18a422785c50a8a10228a6c71f0e3a0cf42b6514b866e15b20dec1a10379452605180dea28f07ac1348022a28b27a44f381cd13fd450e18c8210a28300543045031a0621cb47e4513f8832016c22a513d85a20eda89dc7291f8544e60248132a26f03943c15135a26a29fc3758a78a26b1bb43778ab0a26722643c2513181ca21e241ac85f106922a645488ab107944be50281cd143944b6009801901bd35666ac82e319d144ae3758ce8a25314c4893c8a11083224442046db8c121cdc36d85a0a24b281451e81cb143922761f184008eef22743bb912390c61752447c8a10e5e1de63bc888ea24316a439e4433882e10ca40dc8971035447e0d48a049d9705ec0ba81811d9544764f481cb13e9446e4fe89f3029227a288cc3c50e7d445e20b860d08ee10ca88ac6fd0e9d033e25085a7097903360668009019d444e2bc85d4a223170421c84dca21f06741f58141038544360ce83ef01b2071287ac3e321e9442e37c86f50c1144261e4867f0e85441e2eb8579880a1316434886b101512fe25f8579098944162d285d2a207157485c87b68ea3171c3a842538e6a1d3c3a886d70c46182204ec1e7007a18ac18082530409026e04e800701351db602484488ed700143b6876aa203029c26480ca88cf01b423350ff8bae43f63ac87a3a09621823ccc8910f45119e21085690caa119a3b9c61f088d092e0f48333049608922a0c7730f3114ee29d85410b4143ee16c83b6a1f317042704fa99f4a1cac7d450f785a20d0287ac3bf080943ce7de900d0e56404a870c1a121c143c67608eb90e563aaa877c48520bd43b620f81e70096008a875c51d0b41334e31284d5088d1e5644c879499a3334c66885a0a1d318b4025844a902f217c40b47c591321f12873c6d70e454396325905e8157069405542a7854e0a8c1db50e38152037a870c5a1074206fa230c42108c1417e21084628f671084870412d825a1eca3bdc77b0f7120c682f8830a1c3196423150df8cae089286ec1e9044d436e28485e08f5f16fc3d750d987b206ea096c8ab10c1046e096811b0045049e08b8127004506ee2e281baa1af17042a450d58caa434e2108466a1a3108432c8466a16f068485b50c18d2e4302867c5bb0a1213723c6c8890f1942d60d090b4905b22ac4164797910a1e5a440c8891101433636b86fe8fe716ec26e477f8efe1fca865c5bd07ae432639a8750a18f226440950c58cb20892861c88111122052424c8ab1091430628584dea17f1ea4431477b8ef620c23ebc89f0fad42f68298862a1772124455889a909f21ac42750b98ef22132856c1a1215942de2e490b5879e06f2821c5c9208542ce3f688910f5542b62e590aca163204c44c887aa15f069406f50ad87ba06f2855c6ed078a1d02854d04b0ead429e2f6871ea14b3d443968f2aa1471df445250a18eae427e825889aa13b22b484dd05321130f0c84450998692425e1d582b4a12b03040de509383d607b41db5091880641143ac508f8e6a0f6c34d8752a11b1c9c7a8508b80ba025c00480de8f031e043fa8322a11316dc3768740a10f0f848345085a0e2100a841c8050f53227c3d45081a0e21002607c3bf0776303a3f5c89f0fd541fe21184250b4141f647c88f5004541ee28a8534a0f314542ae507785a2099c1e983b6a0eb066c2db81aca0e70d8437684010e7e41c68298804a0df0f54836c121081141ae0de81b907aa04d2834c2cd0645419e1bd8196a0cb16dc3a05063825206623e4c6290899039644b87c881c7038c00880e4a0c322d4437c401101b1dfc40647e38efe1f8a3b4c76910de17aa82fc88711614176042905b82ae065a82cc75920af0a8445887df910e1f7a82ac51d0a95414e44f889ca0a3200c827c8ab0f65413645987bb90d61eea825c8ab115141262f58879112e21ba823c405208b22a44558802a087068406287af87b206f23bec77d0f5d06ee0d08123037510260d081ba880f10241c58406a083066c2d583bd03b206b281fc19d07ca070a81ec4a309b5) (ReplayFast.packedGroup 6 0x11c12a42db8db20b6a930c0470c560c1c102525f808a112292ec62d0096113a92dc80508054966016807e8bff17fc2f787048487090c8625257849a0c0410252558096113243fc87f00f9494e14e84e4a2fb01248be4869808a21a212ac2550c42494617f8204a49b0b94926524f80da4392926c61703ed492e2518672a4930b441a142238cb2088a923c3d5036d491621990b10cc1490e4208852a48318ac102523f85a20fe41a1523d8b0a15ba91dc5ed20bd48e62f68202a46f04a482a523582aa03d204cc05f03160262919c621040548c62c785e0a34b158c8d2522f8c5a0812916ca9f13ee050c514522b838228aa914c03f091e025a913c62d040548961478202a447017c0c58092a44300f40ff521f8f8a0d4c0fb51b780c646da908c121210f0f542e4840889cb18e411a820e89bf137c2c484e485670acc32990dc8ce3421c56b428b851619c4908521d8baa1ff4431521b85a20c2290cc6570445485e1378608a42b1d2438152138a8a113a208c2fd08220e22908c0a504e53e0e1b58a269d473e0c751520f8b9247ea7c1cf7d09d63e0a88bc4b3222d3e0e7be8f7b00c63e0a906c7a9208146c602c91b09f0713b486986511f05482e01c8092a41320e43d352078ca2434a902c5b90a91480e2dd84da823b047407a4ad780622b5a30ac615086948061cd8348a3ff187c22551fd8c9219a28f4c06123d147ee1e78408a3f319248cf51f785ae03d28fac5c9037147ce2a4859709b9227e2c885e0848f091c030889ea3c302843b5517d8a8a1f228a6c06308c144ee0318886a22b140c52350a58a06244a84cc4a50155347668d8d1d0b4142561fc90989deb3bd40e08f12a10f42c4584506b9612183401a887b218e10d241ac83510f92c26306866095af12d488b4ac58c4a112a455c5bf0371227e155865304451e5e3cb8004912f2c2456b81cb1589224632c8464910f192c23248858b56175243bc657229921d60e9917c90e70684835486ba14a3d5a434c41f23e5217e02e91e090bb1c9c89d4169830205a242dc7352229033e28080ce835b066c0d641c5833a071242cc5c9212907de0ef81f6835f066c0d741b1833606c20d5c19b035510c620b8430886f105c21b480f869a421a0e3c19d038d070e0ce81c284270784109445588321152107c1e1041d1fe640787f88f7b203c3de47b1901e1ec241bc86b106d21164358868905721ac422482190d620aa400c86b10411e9643587a48edf20043b7477590021dd23c4c8010f111f9e42f87e68ee3217c3b84829910e20a240fc887103d1f4e44387d28fdb22443f647fd913e1ff21ccc89f0731209644f8824907322ac41c47f591561fd23f2c8850fc91d9e44b87668bd721dc2f5485790ea17aa42ac8730bd5160e42e858290a7215c2c1483b90b2160a41cc8530b0520de42d85828ffb21542c1451b9076146a3f3c8390a351f9641b851a87331ff41cc42cf8fca0b3a3b7c7e7059d00163b780048ecf1d9c00247718ee200123bac775000946ce0d091b2a33b194422f405b80b646721a3c421068d0c4e2108312a2df079c8b747518e6a1d423b6c41f0ed9334e20f8cd28ee7107c3b947af83421eba07ac1a301e91b7e39b86de84e707ac139422383d2088a110c1e9044112a621184a8a07f074c81f41b7834206da0dcc1a1037106fe0d081be840f079c103420583ce0812100c1e70401080e0f38202843f07a410f4449883e1122227c41f089d19ce39c86728e9f1cd43a7474d8e6a1d323a5c7350e951196210846485b707b416d4527884a149a0ffc1e703fd1d4e39a8752a0cb0f2c832444b883e112a223c41f088d0cf6035833ca38b19548e2424b80d6092a874c41f21d1423e2e3908ea3e7134422551f18e2628328f7c0230bf6088a8f6c713147547ae28e856aa3d3091c04b51e7849243128f2c2f7076d478e03081e9048e0aa411151e184b2024a8efc06321a5477603187b2a3b701841238092a3b3024c01f84949133189444c507787f241da8d8c2332361475e2c3856aa3ab129427051d386520eda86fc05d21bd4746327871ca3330c548cc5131a262198286fc0930012038219ec1e9067a437a8bcc5c922f1469e0f491a6a39f218c41fc89f107d473612290c4a397420c1ff454380de434229ec5430a7910d620b84348423078410851b183c218e48d851c987ae0eda113c06b03d20cf411350c583d24312426c583109a224442b50c5866643128e3c06921a5469e32b91a690ff1e2443f866090e3159443851c5884201b42b48464a38717042a551c18c96118e210806308c51fee45587fb073146fe32486690be21c7a8dec25d013546ee1eb8308a3731b5c38f51b78842192c2468462a36b07a486245518076024a2a6c54d0b0e1542226c41f089946ce2e281b88f37225c3cd51b1862e084244cc41f008a22628d7c2fb05ea0eda8d6c66b0d0546ae1958331232d46a6074814ea28717ec2fe80229133136422544d789ae13342d048718ac21682409c15b032d0cee36c83b686730ce419d83b68c87226443885ea844b07a411240838c96121c30f866880f7204c03d408183c2014c3219142800302040008082a34f0cd411251a58ace16828d1c7a90f6944ce13783b6902744cc40951a183c2190c18f8210a33f1b5c38e519d83c21914108424b8c9a092a8cdc2590135)) (q (ReplayFast.packedGroup 6 0x16fc5298a9d0376048c1ee8199032606e4551803900be09dc83e80bb245909de529852102aa054c2a48a9f0e422a0c44c916f0e223dd49a4827720594de69b98a74a5b30d8496c53778e2241e28c3ca290fc2461c76393738b7e41ba9b7c12126d9461e3f08a29101e461c9b78a8f07ca16f48c6834b14a64dcc54f53758dde16b4987537387764c9a9b8c7110a2a12842d6929f0ead4dbe2de819d09fa1d742868ec715360f7485681bb094243240568a9d0cea16b42f184c10b9a20a454f851510754db61ee84088543036435282a0a30f461c996c7e1151d461e1a5880f230e4cb4551536b88024cde8228756a65b203c5298a2907ca100453a880520a64ac4401904b14520f94376933715362a74286918f25d22a7a970c5b7106548b69968a9a9d8f28440e58a8e8fc328a4407922d0fc24b8416087631d8d4d462de93509d8f28a42f386bb01c6036476350578d4a415c3ad53578a1a179a970c2c114c91f861638a5325c20f3c0dd819d05822a745328a3f07de09949b58aa307921bac958889b1142228c3fd87ed0fb60b2c3f08a7506fa04840db935706111f860f893590fc209f29b5c3cf0b9642b43af8409015a49ac9b080f702422a0c33a828514e9088632b8220a6d302b40db53678b5242aa07ac52501e94d9601d8096a6c70f443b0926aa6c30f44864534187e61c5c9a0535f816a0a029aec6ed0e5d4c8699088a0a6b70fcc3ac5359878207c41b282f0a6af07bc056827ca6ab04840db47e38c4e080a27cc2a10fc613e296bc0f725ad4d4e1e3928b0de61ec44539336a6a31d8486453498e260b348a98756a45b28a49169348a69f1c444479064a69b1cbc9528756a68305243ad904d038d48b651493410b7e1d8c1608a6501b20fbc352875911661eec0e3928d24594d0655081d113ed1f8605693408fb31f84150428587820b341a781f105d61f64142534b8c4e08029a4c9f7039228423f0c7bb0fc14d1e99b90a303614d162dc928ca6870e5c176534181ee06da99fc2cd06a60bb299ec201267718ac3138752a673099414053378cfe16cc3a2533587ba4322999c5b322114cc61ee81baa6530eec994880508020e4c1c8828105de1f663f687d8a6531f5c3f59328a65f10041c882eea65b19fc839532b8b9a1792994c281072e0bba993c401264b200c991d04b25d11dfe3bf8894a643210429a531f8436458a348c77110ad1a2634886890c114c76829854b26371b8483253198e224c5e1f387569d8f1a947635315914e4ab2407c80f14514c4e427855ca6231c4c397480f858a203c547530f8a2a1c4429a88a90ead4c36825930b87e64ba2984c3f30e22428685092aca5db0f6c976480f8396203c508530783f20c22982c2d106194be62c884e0a5e720e44209081895a14c2836c6250899203e1f2906d07b24bdc2df92bf11ea23e420490d925e64be407b8a9d07721bbc8408a83059a0d3498282ef027205643f48a9f0fea1c544075081a0da4bdc95f92f307b216fc86c8a9d0dde410c47a88f925f20f9495f8157153616b41dc8197010a28fc1ae92ed21022a8a982c6ef032e4c140428a3ea60b0d741dc82ef0fd64c0e4028400a5ef074c55052f1877e42068408740a0db4bdc0e98aa125ee4afc97b92f120da0d2c1c683eb25fd4a1e2d7872f250e1d02979c3d90b7e10240908a74a0db4bdc97983d3260616fc836530383962842980d0710e854bfe8309290a5e74bc497b81cb07d60d2c5088a7507b243642df840907722a7407b86ef25e60bba97ec717064645443ab52fb894212ea97cc7af0812010405c811300454bde1628a8ea5db16f497652f58c52112a979c7e920964a3a978c2c5151e0d2c0e592bf07ca074c50890d915422a0c1ec85bf153a0dd453a83b925da4bac55152ef8a4203d2423c7b1108d4bb63ae92cea5d7420496152e98e221d5a973c0d9038d4b963138204a5c722843a052e19542073450852dfa15a172c14a90c8a5bb07e418552db8a3a15b296cc6ef0e5d4b5e370830c8643082c19052d5859a1c4c10583210fee22bc9484c4f8e221c4c62752d3913e1382968c12906194b3e34a90c8a59b2294965c8450ba54b2638992a725214b1e94886eb115a414c89052c586b61c4c94886eb254d4b0e2d790aaa5830c0c381477b8ef613e295fca29039e27da95ec3f30eae41340e252bb8caa117a95cc4a110614ade3528758a56b1c4485052b3820206b2418c759106213e2958c5af0dd61d02957c4a109814ab63759064a55704bc20452a9a13e1d02953c72f254b1de445752a3a13e4a42950c8ad0a261ff294fc83711654a764208530a5371a943ad529988a6157a94bc5bf23f54a5638b8756a527412c948c3ed251f1c4c3ab528d8b9a178a945c3c10b5a02d4944c10d036120ce1f68713214242aa3f1c7e310654a1e3bc88a0a50b20a43d6484f909e22ca941c65508c54a0641088a4a4ff18ac100527d9d723d440e08f048f431ea43d0527b9e6e06a476d5279808e07fa93bc3f3038e1d5c93ac1390e120d0a744c67f1d1149ce3108200a4e316fc85a526f8b7e06f2936c06d08c149ae1fa8379082949a61fc91d30569499e4f780d913d14996310803d040544ee246913a836b010409b81a1036a16828e4c2d123910ace03382b28c2b14bc30a52638086080a206c40d076d4956316925484ab) (ReplayFast.packedGroup 6 0x12448e04c798392074450c47b385d207da2cdc00720bd083e898820e852f005c8a042478c1a10ca03dc043052d00966d086c10049019e02587e2804b368412380251916367411a8d3c804b368463c862704520a443d982010fc6012c0238025048e166c0338c8b19de332c0278d9d1ac633846d393ab02e201ec9c94c79848e322c63c8d9c8b37068c2ca859b00d60cf419990c50ad605aa63cc23b1a3d1ece1238c8b1b3a08f46a844cf8f6631e463e822b1901124e2678493191d1ece3d982370462344a3d9cd2f045a345a267c4cf1a8208b469144cf846a08ec689449398fa08bc63c4247899e091c13b84930d8207a4030939d0f664e7a5d0c15b0325124e66882291afe124c5d086c11975091e66882291afe091c69e822b1a3d091e66884cf0b2a1634123842109164efc2f0803b011a331c0be8ce0848f08a46bf8cd1048e018466686c1197133360d282a901b932e665c8239199a35e42798db29973167c2ca858d0b36347465c84f31a4d33462498d509987061c04942978c4e0a5c10144cf8d82133a65dcd23045635025d0cba1047208cc6894ba19a2e08bc69744cf892608a467f8d09047232ea249c2290b2a166c249818b1742133c0f491a7273a15bc3608cc311224e7c13b8d04998707a40d181a5011a450c011822506f24e8c68244cf8926062c11485950b36133c661861b091a4e5c89d4cc39742133c2109399198532de2448096899f2e8485786c1092608a4267808d278d133e2498cd1031616542cd856d1742068c0d28277273e133c87693cd1d452e86249818b0452021c02e806100c62e846688cb704ed33461148d8d197735fc67c4cb78452124c0c5808700ba01840318ba1000e06342c6859b275a4e7c68d906d013a152a5d0c5950b3615b41d383ad0c361ab48fe8349196e2e8465d8d3509e635125d0cd750b2a167c2c6859b19d637146868cd1063e155c0e08ba099d713cc6654cb7996e33dc6764493845235fc68f84930452069467586c70d8a1ac4360919921a20b0488e919301ba34e46e393d099d7124c02e806100c6017c65b8ceb19da08bc67986ad19ef13cc67b511d845216542cd8cf3045e4e9c67550d18452068c0b18cf3045e33ac1238cf721a233b48a2821f055244728a2c24719ee33b48a291e3223945166768cf7034a087406e911d89e632da6bfc03d0fc5124e2498d05007606842ca858d223a178c6bf84131b25447601d8d7f198d364e88e89e69aff05bc6704cc783424512661d3c51a79124e11480930b2a217c249806300c24f2c09c83b1074e166c68d86ad056a15b469e8cc3198e4f246c94cc387620e9c03082b500c6330c27593a49987330c6bf93c9853a4f2268dd3cf1a724f442758d1b1a694f46666822f19754f3e2ca859f0b1a166c7be8d1d09d632e29e6cd9d045e34f26c6ccfb045e342269ccd39045e36329e5c2290fc54f269338a21028629aa249c2290136024c2498061278f34f43f193c59a3e08bc6ce4d1b9af208bc68d47e385221f8a8c9c18b2326488a9e1c041018d4f0601c8096a77f068c0d281e900de008a9dec03901914eee2cf81a10b1a069406680c7008a136a033c2a900cd4e660d181a52731495e92b820527730bfc2a553b7839a2e9a073c60b046a1982033c1a500ce039a8ccc6c70d8a46629d0c22f1ef946662c685950bca343c0d0919903424e829daca31039228629d9c5b707961d0a9d8d10d275f414420153ad899e018c9cf53ab88f6358a111c06f04454ea63ed8808a70f16dc9c353a7a34e15ba6e3c4ed1b8d4e962cf85950b1a166c6638cd109d2330a8ccd1991406074c50c519983b2072c5184455a5224134887405b81ca206c02d919908a91e5e3cb8110a747068446188cb039623c29d0d2bf152d4e7e6b18d9d08da35d2267c625007e123c267539d8346069420f803f00454e6e54d8a11016a294a9ccc1e7007a008a9cbd1fd0add4e566048b39039a2df29c9c61519c1477602391dca72302d4525538f8ade434a8d4c3350e3d133e267844aa287068c0d29142978f0c645e351938666464a028c05102e246a29c6c3e50805216e2e183d710b508061808200a71702d40d753898d0e1a3c30452858a02169c05a81af250a4aba9c3d0850e854e162d592b2a70742b402092d8a70307640ed89e6a6ff142c34985c70a3a10e49b78547207a442a9bec51d0a91477618391dca55f169c95746858d1a1a1430450498dee1bec304467da5221e8c2ea46798cfa19e4824537b8bf217b43825379a17e17529b7c66308ae12529b6c62922fa11349aac0c1037d4cb60e292f7825a175295fca0f039a289a7edcfdb1c5211bc7fb4277a65a09dc95f5049a09219823f0c3dd0e9d09de3f08a2904ee4bdc54753358b964cd296cc5cb26d91f363e68308a54b04841874f8987764ce27b4c5cb07ba1d3c36287529beb37d47c482351ed148b63f69358a3bb18ac10351878b964dba884c123236541f61ea93549eeb169c96691089d8f1a4c26d42778fc209dc5474a9f842a0d1213bca290fc209dc763486f8246152213bca2907ca4de413b886f0e22203a437ca2907ca2a7c3ab886f11693bd60ac819690df4de41dc836110dd2a7e8c387090e262a7c541815b0ae2065c8ee83449d433bd4750480f8eae4a9496c4277901e28a40ce918707ca4de41dc836126e6))) (q (q (ReplayFast.packedGroup 6 0xffaa2dc0cb037d516605680f7037d45ce28e88958872435a3fcc7f911291cfe8b9873ea8af0f548a2812f28815156184943b0405514e8b98282a8a301748a451e38e2e1d6a899c739226543ae28e85c10872151a18ec3ed1a0a0c740e14de98e6e478a6f1c5c121d537866f48de3045e3782a27c00901255066a0c87e0a89b1b8c3b453558b920f549aa544b8dae429c37f5449909e1562a23c5250b414f561ea812b27a951161dd8404a4cb1bf48ac47b78f6e1e640c148599a7a0f540d085c92422216467692651d45510e37080f720f54c4e38b8d410a2a05149895441a876498c18453c787e64f1aa1fc89b256150f63899286a78f413c82593c6a8770c24315830c8edf1dbc2f55439904a20fc25e857d0a611d161e4828122e61d12a1bc3c9256150d601d8132a867171c3498752a86322cc3dd8ccca85f412c68247ad8f5a0a02a16c7a9100a50ae1f38404a853412c95bc3f1256d509e02e8092a2db01148b65425a0e24192a11c3cd0ebe1052a10c5c109b54c5608193149c03195438f4dfb8e2a14540a4855c8f271e4c0884ded9bf637b411c8e00a83f16142a4541d8b32162c2a4541b8fb609f29fcd3f91bca3c7411a8f2ca8330c0c96c47a18f420612a08c5b12821505e2e592d906061d4aa0ac5cb215a0a543a954138b620ef4a08c1030359503e1178f1ca81b055c98f53cb8e1204e49e5540b8e224af283ac3cb20e950261058f24a80f162c7514e1d88da3872a02c2d1067d4efe1e585b7277d4fc605693f0a807024c905803b036d500637f830aa7ff1d947ad53e180720252703d3e11c0d42be2e290aea62b0f2c83a87b126294ff629385a0a7930fcc6a0814927914fee9fd823704623c429fdcde3045637829fcd3f9046608c46f453f99e4608f46f153f787e24ba294dc7bb11664a6a9facf991c0e08dc7b653f384723c429f8c77d191d4fbe02f8166a433018490c53ed80c2089288ed11d114d0c8e0a08322a28b17148a253eb877e0f9c9f353e982720d229f3c40527cb200c82592b6a7c716cc25b8742a7c337e41178e3ea52b03dc94a53df877e1d029eec7251a214f6e4018406a51f101c401904b07ce4a3a949c3e706ae4a4a9ecd33708054f5e3138310a0ff41fc12953d583f60c229e9c3a505314f4609c818ea79f049418447518d261d42949c4032526200a9e6c15908b215c29e5cd05279341340e153c79a0a49d40e153c586d6101a959c1ed256533ae1f38cea9f6312e47d853bf8e86428c64753bb8b0a4be29d1c265274545062d1906e99d7226c4538ceb22814eb64018404a44b0efc9128404a757017404b52af818a4aba9d3c199274b064c02f8096a31714748c553a385961fea9cec5b707964e740d652878dd64a1a9aac12b26a94e7e0f78308a73b428c83247ad8fb61eb29ccc22704c10a7e1cb829ea72f10e49be50c38dfe0c32341d0c30d054e4e08c812b00454e2e8418404a70b0f941b693af19994db621c84dea6a30c3c693854ca2b30f548ac52dfa0a2071296ec52f20d50ec61d5839f0762485a16ac2d50dbd4b5e02382028f4b1e9440552b385a6008a862c5c1087243142a347d9a21a0fbc3ec52af8b9206fa955c07b06214a563708310a50b04a48b752658232008a78fd199000e00fc869849c9d3709b415a459f8b1a167c9dd84e09d273d247be822f1e3d3a467498e91045e3a6a929c045093d484e20492130379485e8499217076d2e8e1f283e11745489e0219232a44b20148298cb8a427010406551e385aa0eda8efc41f08421252391c5f10bda1c8a818d031062147069d7910ea34f01142275199893e477c24a519380c2087a8bcc43909b545be21c854c85e70bcc1db5145825e06fa8a1c091093d45064068402a263419407b86e10a99447640684049f131f6c7c4426b84d619ca881c043244934f61ea8d3ca1db05240e150d1901a32b2862c59709b542be1e9812f018a06fa839c369080d40c61d5829890430a0426087dd90421f727e3c12107aa06fa751c3d50811371e35386a90c11039e31c80e69b8b0f1c9424db38b4a14d2338c4770ce133b600491788f6718a467646178c2e1eca6d3c51d10dd363628092ae9aff075c9c24d7987b64b7a6bac3c3256535461e992dc9a8b014c92947e7883a1f9a3f2c41d0fc9146e20e851a859f0794167476f83ca1dba68dc3c71a3535061f69294991f0f2c64742018c56080230ac0350c2934f62e292aa9a730efc8394d35a0621c9c3958fc690b3068442c4d2f879e06ea16dc2f705b532063148c809a4f012c9134d2387a24d423f0c5cb0fc1095e12b9264912301bc4484d1f809645ba2b7c3f3209e412c68281c30e1204e42b74d1da68609f268dc5b52715345e2da840321064e2a689c5ab0786075c2ea90bf270934360de938301953426453880d21e934161f9875699ff0f2c2db87a920a606b496b906499f30f5c09486fd061933de10a916299e70f9c3889337195933be2dd850d0bbd33b622385c926d933ae827904b03860c6c3ab4cad86da101a655ccad19561682670d103038533461ea81ba8f2f02840178796999b050c0e14ccb8baa331e3d18756997715dc1f3871126261d5a65cc3bf2561323e2db81ae8d371a6c3a844d5807a093c3f14327899613542d04325864e0e4419242db81e60b6a272c05309c93206024921298fb) (ReplayFast.packedGroup 6 0x54d20e3c3eb038d185e1bd948c806700cc30b4d7f878635fa68ec3c11a394d261f69348901f0f9c40742f383420bfca0382f2a5670f549c992b3062154e61de9538a1fb43f42ea55459c2611dc717554387921d02aa0c3c7035d54fe1cd8342aa7b4ccc59c51ef83d247baa9dcd1b17f954e68e581ae8a4b045429255378c52113a851d0a3266554d61f28cccaa674ccc52855318022001c063552f8cb21822a96d46d0379469e26c91a6867b0cf42b54fa1847608b47d0427184e219ca818d031089154aea84950b9c26542c71754e5a9ca22ca663ccc70bad54a61f39106aa4f1764a92c4c5080d548e00c800b019554862e58752aa3f0f9c87f551d8b5216ac50d514587aa4512a8dc67d144931e62e78c78823b148408e55198b56169c509551783ae230aa8ac47b1fb1544e34a9468aa23240428288f8aa1f4e4c204550d877a06baa84d5091fc211bc7fe550b88da387aa84c47508f63f4aa15c5a70b4a315a91ac3bf285514962929234aa0f169c2d28aa4aa0b056ca0250f5a1ea287aa81d0e9088e1db4314830eaa03172c85680a31a1953c6a788448a9ff187c22654fd87ae505aa7dc5a90b4a3182a7cc7151e1920ae415880a96cb16ac2d385a516c940c6025903098f331e44f481d7140531e663c81cd13cd53de2d385a5139d345e1e38d16a9eb0f5c8248752a9e727ac0e88a1ca9e30f540958045036d53be2e384daa9db172426d42d3943e280c68d8a2a823b0b4c08e523585a648d25b4c5a90b56169c5b454d78b52169c5554f2d9e5a3c4a06ec009000e03725b5c5a90b5616945b54fb19f623efa9dbcff5201a11d471352f7a5ee4edc5ad52f783a6076459252df8c4a111a8d3c625234d3e56a6b836b06ae2dba7b8c3bd07760efc5a04f6795261bac54c4e0d80c600f404b4df3a5ee070a6f7c3e525bd0be651580b514050bce17c82f295bf2b7c1ab8ae09bdb37cc6ff8def045e08ec6f64dff9be608f41198dec9bdf37bc11a8f629be737cc6ff822b046e37b26ffcf95045a38326f9cf711ece08c46f94df1a9da37c4117823b1bfd37c66f882351ec953b67bf8e2f045a3e929c0d381141e075c4fa503187a60114024903087570eac1cf8310a7b7413c9ed52bfa57e07640e98a02a9d716a42d38bb6a9d343b454054e78b52169c62d54e5908a175aa71c5f90bda1bfaa00c1e703da500288ec3bf223a4f7aa70c65f0e65500630385f528011d1613286eb0cfe1d12842ccb9077e4212a6fd053266553761f2812d8bae04b40e254db947a074c50e54d9a75e0712a6bcb7106b22e6a87ad33314650fa61f190f5288a2e0a190c3e9064153562d485a70b4a31b2a69d4d303a2076c51354d393d2074c4fa54d187ca4cb2861c30d0dae50ec86154cf87760efc52e54cd877e4a1aa65c013000e04da0e3c149038d420e68d908328894c9e1f39326a99318142f98704a383073c8e05463a8c642aa9a5cd27269645fc26f54c78a2615d2a4cc58d29320092a62c1f114b542ce37790b2a973050c3db8ccca94b45fc93c81b6989718ac3804c47a94a312c62354a58dda52e26d3c5c51b4d478ea5291e30c1101960328162a8b70064005945aa89f0174a2780dea987002400380dea98300f404954bf8032004c06e51e3852e007406e515187da1c5c8f191510641464e1e19192a51307c45ee51938b624a220c7c21f232601ac0c753e5a7ca10020dcc5c9023e06e2a46c153291952f6838889ca5fb052497e54bb82b201740cb52d5869e0fc496a52af87b24aba714c22f1c5152e63758c44a96f07c478d54b59e3649fe93f934b0e9952ce05690aca9630ee417754af900651120dcc0c1037152b61dc83bb17f152ae1dc8404a9530efc3a146db8caa1b6aa53c26507820e621a8c5b321550c8e1668351064550c61f9943125d1527696c938302694f2e068949c99ef0fe410a83f319ee4f2c1a0437787ea0ddc20a42e18fae0e64170827e8d370f6c34d509b8786426a859c3c321665202a52c01b002a037286bc7150e5d31c686b91690a95312e3778c708db31b643804c31989630c461b4c4b86c20d4c62551c187e64702848c3e72121528e00c800b019142a61dc948e82a30ef4202414da152200a001c15100060532a50d48121464b0a6bac35f239635d2859c10d216551e62db9478a93f5214401548f87ce523aa4dd04f2096519c9ad80d12935527609c87090d3e4252a4dc69f0569526633a9360a92f192c30454958a2a14ca618c3571861524e36b937b0e3d524610a9094a51f0d34947509ba1362014a47c3610805523616b8cf6a9170e5c16f827ca5fb0fb497e548981f204243ba54878c420812a42d04f28cd520e95a9088a6db142c9b65479a8f24222a40c3c30b6204340d650ed87d643b2a3fc5ed0e0151f63849316a8f71ea40d6522f809648ba3d5c7ab0fda0baa859d0b305dd51e6452877d1ae951de0058013012551d60219240a81f122c2b64f2da81e3cb272ac0cd1ca951ce1eb9419082951c6a178802a8df0eec13f546d8022001c06553cf803a003c06341fb83f64f3aa35c3f3038551a61eb86fd0b861d4aa33c3f3038951962e084e30b2e153a854c3e7215151061ea9440a8ab515401e8308a8830484a20907ca50312fc94093329d3717ec3278e9b0045518e2bb855ca8c3115c24e545f84da02ec84c545d87c2)) (q (ReplayFast.packedGroup 6 0x355cab58db097d3328c659872d195d2f5e02a9261289a1144271873524a20bfc3138dc117ae55d212ad44d276a015412a8be697af55c424c4255979a0154a2693b50e6a2fac2d7897f09c62f7c22887390e6e164c1d483af0b32079c24a862104aa18243268649068215ac5eb86eb17d20fb49874bcda89a4ed402a8cdf193a50745e68be700aa1cd45f582512255327602a84b3096a339403d8c9c979b51349da8cdf179a1cdc39a86ff289a337c22884e300aa1ce439b83a10e6a0ebc0f38ce9061a55d4102800f007a182424c84e90c8e339a5e6c0550742162c39a83af0b32189c315943b19ca33a42a784b317ce2fac3798bccab2b0154ab855798e5a354a6bdc0550b3a164c2c585990d8e35ea8d4c7370cae46a264ccc990cc155d65f28be10de62f2aab8c03d05fe0634a3b8134a89b1b3c6d74d7b9b46440c6bd4cf58c5633d29dcc7272b29326664c82351a9149460239250a7031c9c67a8da8a45751344084081846202026bdc4b9195533d602a87370e6a4984a0e86fe89c711a4ab88cf509c643a49c044e39af601542718d27051e48aa271cd7b276a01542ce858b0d8e44fc27153b580aa16742c584dd00f6136a915c0550b3a162c9158d2709ba1afc271522b8b3a162c34b86cd09c135ee9158cf52ae255e46bd522baae233d464684751aed35ce63c93b513fd342ea6989ff152e073c5184cf5aae2015401e8d73290e48bc67a95751af533d6ab880551ae648bc01e9487040a189c0ff959700ba017c2ce858b051e138c9dc846d1b62333c67a8caf097248ac68553b9aaea359a6b9d59700ba55c423493b92b32564c6b986b72b3611ac66484f31b29566e66084f31ad5564eac790e89ae735ccac95599a77255c4acc86210c5a35cc6bd5599aae213549dc803d08d201542ce858b04060a3c27090e91ae635ec3658d86a773565c1d4805f00c201541d7959927720d2c19f8d3f19e20c5c1198a3aa77355c4234858b0b3255d46a99255013a4ee2accc6cd1b3d565e01e846900aa025aac9cd6708d6363aac7c0550b3a162c033922709c155c6ac5958f1aca564c39395712b2b09446d455938b2610840f3858b0e7216741da862d2b231b6c6d54d4b8e561c9c6a582511ad9563eac5847b08d2323402a8e0cab1b1cb46a7558b9b3e56260f38621292d561e02d8d52ab0b127c82f5581805a445aa97c7390e6e1084a9740558482093402a4e018e6e3802abfc251192d55ce39c957284a31cdc39a82509b0b1cdc39a8d850e4e360c128c3011895015602a8250a92f1ce439b8421292d55a6255878380860a3c8aa405580aa354c39b87350e5a36a431586ff18960c1ca0e46318e7216741da85930b1635bc6ae84210db501566a995692afe015402dc72d1b51015602a85452b09015669f958108ea0154ab6863104521cac6718dab005201fc02d8782ab0b18b4ac1c7370e6a1bfaac0c17f19c5370e2748dc2aaff093c646557d8e5640b2ab4cd531aee164c31681e7083e162c39c859d076a1b6cab4557b897210ca128c2511b3d01e60138078a4b311ec92c55799b3e11d46464c1f8e22307a9c0cc8d1aee11bc6b24dcf9aca11dc6c54b618ada1c82594d2bf14622a5c0e58a18912f4e0444b8b29039e07245b04b29975607545944d5b9ab61cac6e74d739ae611c423b8d5c9ae735cc2368d5eaaef55a46a955759aee11b46b247258bc21c92ab9c6510d5555c63958d52aadf17b438e556d8e721cdc0f3841f0c5a1822ab5c72d1b8155a63958daaaa930f44aa4554d8b725532ab3c6292a3955961e781b6aac70bfc8bf420f8c72083a788cde1047608d4788529b87e24a6c886556187ce523e2d4948eaabf16942ea510787ca441aaaec80b108a2212a2ec35728b910d601686130869536ea6d8a46a8eb0c04a3a43adaaba401a1d3c3ad074e0cfa9fac565257537e69fa8231045637e2aaece3908de3faa21bc4371105489e1478d26a27f0a3c91346458c8a44fa78ecf131e3a08b46f2555ba08207649c5555987ce555e99b9234a9cb539498b5555a13e4c5aaa9c5b90a8d55462cb85890a8d553e2e692da886f205c21b554d8a8e163c2f1474d87a21d32aa5c14107d637caaa4c7610e9d54762dc9054aa3316dc2e990bd20c9527ea4f8406a91f0efc2ea8ccb10c621b4829880d27be1ca4201474985a20dd4968438f8dd616cc28a910510c2218c41f90530a621d0439e838f096220e22e8d51d2a321a4c2d5948f141e17442d28a152a3a51a450583b90e9153be20184c50bb1523ea8e951927870f443af8750a11f192c22f4749a57e1a6e2ec84c5291d17462d585a5142a22fc461951d2a32168c27e85d10a062844349843929de137c81e8597094a442c2a7908f27851746a8e95190d261d242e884fd0b56169450a88bf11865474a8c94691416140c508937f0872198c50b94ef0932137c2528039018e1a6c3af9547941e053638883b9029a523a3a4c4fd0b56169450a88bf11865474a8c85a30a062844349937f0872137c81e87490ca2442c869908f2a611d2634994ef0b2e137c0538a172a8e0f6ca9880c721a60104325854f0e921b42aa3c69328d2282c3a8875f141e492e1dc8361264d1a2e345924a8df31a6437c8752a6434b0c3799320aa6b0f0c0d6548d87e2332aa0ac3db282921be2e2886e99db06846765407839e) (q (ReplayFast.packedGroup 6 0x21ec0738d3e806b090c6d14031806a00c4ac48c8704ae09d46ae862100ba13f49da84e300aa25fc8818d7d194e184c2598ca3102a22048d686b71b0100d60188d77006a08f4107424380ba13f45e6423d99ea108439c859d076a164c2c581e71b4636a431387272b21083e01a805d09fa4ed44bf8db0806b00d46d286b91b5d00d602e80550cd600d46488c850c1618cc259820f18e619c456b8811102a220434084ed18ea08f463f82a9044508f6642841703c208cc3b48c830dc655fa107c05d09fa4ed43c184ed18e900d66b280350c56367c2cc858b0a8e017425984170c66182c33584fd276a138c39a8da9041e10c44e5922b18d9083e2978ce32b2a55e201acd9f007a0154101828f0062079c01a803d00aa080c13a85930842079c2c587390b3a0ed436d860b00ba12cc8d68883102e2b5c9c08cb480bb027402e958a8403017c661409d806235da040c23500a6083a02ec05d1b161aec6d2405d9b160804121805d0c6602746468255218e0bcc04e860b0062138c0f38d53047a198443c80e5048e35b4315952f0c620204699424789c600b41238da90c5635ea179cd8b040255e212ac6330c16138c43d8661047a354a100c24300ba027430584e300aa095443d8879218e0394128820105e6321464b8ca30c2a31cc17f8c7685e70944863809d0c16138c02a82f31a8a34cc6a38ca30c2a328466c82ff851e558a179c09d0d3e431c17f86330cd6182c271843503c208d40298211062a0bca21acd33197a328c034915719410bfe30584e307660ea414d82b509ca34cc651802d194255a412342f3a18e027430584e3277209447008d6f1b96105c21a86e50c85095604e84e3277236ac8d48d3f01ce3232121c05d013a182c01884e31aba321c1218255218e21ec0738d372352361212ac4e300aa328c653828f28ea45fc6c182ff0c2a3372121c02d0c66182c2718d4d047a2c2443d887d218e1e1c6518247194e12ac3c18cc5009e34040c0925880bb00c46bb805500b9080602a85930b3219648da806f04860cd49c7409d8d8e368a02ec48b1c1900d66a58630806351349da82f3006232a43c18cc909e6365435c8d9a806351349da803504aa0bcc31e8d8f013a365c4bf80311b2218dc20c84e300aa017493c82ff2b1901763068ca3102e12e46cb858b0e6a166466f854f0a5e30444e58c6d0cee1b8c42b403184ea0954a2682f30c7a363c30684e31b2200c46ca866b051e1a0a018c2f3289a00c41478ca880630bcca268d9104ea095431e8d8f0c1a00d422884e300aa1ce401884b919462054329878d1a7608d4644805d1302332204ec60d09c6015439c862b12fe440c6c88ca90972328c40a8881040209d48d68d950ca634ec11a82330139080631580550406080401e8d4f047a322204ecc89013a353a31ed44d05e62f5c31082f304aa513427180550e721cdc0f38d911782365431e866b17c21824324864d1b3234ec322913f195119160f086130832328c408881b0ed21c343224be185e651346c88bc11b2a19ac12a86130c42138c02a800f246609d48818683995212e43418ca297830bcca2686b31b350bce5e086b717821ae45f08bc1006a51349da845100aa1ce43298dbb09d60bcc3c18ca1046a017463942f380aa0ecc1d48cbd193608cc1478cbf22fe0bcc0664be197821ae46dd87391782194c12a84eb15ae431c43d8be08ca70aac32986aa97c309543068637289a1144271805519aa017464c4bcda76a25fa5e0c4e91b49260605080b692ff1ce439a86271799017601e805d092a025a356c6ab1ad500d601a8255a89a357c6b886b909d235aa01ad44d276a138c02a87390e6e079c35680350c4209542598bdf12fe2fa212ac0350c42095407b944d09c601540f38981283a560a4c0c0f70e721cdc2c585990a9e365c658852f13022fa201ac6ad04aa00d407b944d276a138c02a858b0b322f04315854f17c218dc5f292dd1b2d2f9688b90b117c92f866c78db7096614bc5f34bc18d5a184c12a8035289a138c39b873517c218dc330906b10f614a429790c7222e2f025f0c6ad0c26095401a944d276a114427180551b1e36ec2598bdf0866126440a803d1102080c13a91ad0d7236d2356c255289a138c39b87350d5a36443138bd71b1e18dc83585290a5e2f0637f8d968d5b33d412a80f7283a513422884e300aa1ab432e849517c214bc6d446ad84aa03dca0e944d276a114427180550d5a2f042978be11302125464e80550e721cdc0f3807b0c4e32bc5f4c6630c111ab602a84b517ce14bc6e08dc30d5a36da5e6c2910d39095602a858b0b322f34930854704a92f9631b8b08978301546e0807b1965095602a8bcd24c251349da845109c61cd412a8d9717d22f046548beb09322f925f5c05524c2365c39a8bd717d636425e0c055289a01ec5e08d9099631cd45f2cbe10dd62f925e0d44d276a114427180550e6a440c147862109322f945ef867f17812fa612a8bcd008e51349da805517d232a414781ff230a04840664be984aa51349da8bcd17d2364402a92611b2e1cd45f5c4b917d61bac5f34ca3806255ea5f4c05524c2365c31392511a9e2f5c3968d8e97af1af46cd4255979a095425984b517d22f5a64ec62100aa440c6584be9808e0154310910300aa1f8c6584bd7896a12cc02a926117ae2fa402a926100f6) (ReplayFast.packedGroup 6 0x108479e8e95196713b47a14cafa13e4cca4a6c711101d2406730822f1cf5093e12786538ca2245a31bc3572591093e34f824f0ca618dc48088f10b4e0f9c355c7250eb1194e12784308aeb16142ba46378c0217ec16086aa85e7386c4a68e24849f093c2858644849f1ae417986b1083e137c25586010be610847ef901f1ff6184c35b901b195e18dc12792450452194c88193a11f45093e01680371c5a3df4127910285e7108c20f84fd0e1a1ac4a76891f118632a4179481187ca5112321c8110c8525362368e3e84ab253412a89c8996307644784caf8842107c7ef8ffb08da406a64acc9511e132a646181cd119505fe0bf8ecc994f501c828938c994b16ac1de9106994716a4650c3bf220d327646581d11179255e2d585a512ad326e179891e992f108420f8c971fb611b464cc4751c21325e210841f1fa218547fb47a1a822040c3d04be5a66a1a541ee875117c932560e988ca991313142014c878a02175a642c6932669320e96690aa98ef0dc420a49518b56169c4a849cb939642b263ac5f30c0a1c0469e86fe98e716c4636c6ef20f52f9e2e583dd266a1d445f34beb87b64b3a5f4c1ad0f522014271470d8b8e1c325f3c6951a192f962e5801d1a191f6613280d90fb12f86384924897af170c5e6c75f17831a549b04b09a1562b5ea14889a93bf1d7c42d49cfa0e24e324e5c00f003a4f0c3af8d79019526ae1ee81be90fb0f3443e454f883e109437e85c30a9d26863888ce0931f1bac978498186b2082c7cb497f8e2242746824883878a4baa440c41f084a170c2a448118dd6204243ec2d106e20c3243cc2d106e20fd419f481b8a023dd240cc94d138a02d44c4481787e243f240ac9df05e6255a408c6ed13411e366f5822d1e491e2609c87090ae11e0e9fd8f1c8ed3218c82992c28e4b1e8c2e9470d8846107c76346518c8a143c32886e58d96179a36dc36b264d1ab62ca85e28d07073c67946718e223b02328c6510c89196e84f8cb88ca3108420f850f0929191607088f88c7f0b3497e463d8b9a15b21d6c6ef1dcd03861d6841f0c7e1914070825d0c79191e2de932a81c318fc1d6825d0d9e409c322846d083e038475786bb09e63f92070c0170c7e007415f80e08c8b108420f8fd30c7e0eb412e8ffd08ee3fd436790068c7f003c00b8469012e0eb231ec63d1fb211b4806463d88e211ac7f04631a39e14ca1d6c41f084218f431895090d920eb231ec6310c7a1b2431f464393be1bbc4d5463f8842107ca85463d8842107c1d646318842107c3188e131c3e11ac71346318842107c318847308f23f4a318c421083e3f642378ff48357040c211841f282206ac1e380ad2182263a313c7111eb10bce20f8f3705e618f423686270c623d4231ec4211e7d18c636586cd1e9d189e17986310d96189a318c421083e18c479984711e7118c623584771e81189e210841f1e7611ac7a2461588f63872306c3612719139616883d3260d10ce8518d1a865b078c0f2839885e70cb41798906865b181439d82f30be61bfc3758f5685e70bcc48b8255886616dc2eb8255065a23e420f88630f52414c64793b3015a19d41dac50b09bd095612a83b510c61ea48298c8f09724eca1dac4330b6e175a196c4330b6e175c12a841f10c60cb41da89ce84ab10cc20f8f350d9e095221ac6eb2a3110ce47c84fd0842107c24a84350865138e1f38402886b0bcc48386050e7617cc37f86eb0d9640ca219c91709fa107c21a88630f52414c1da8433191e41949d980ad0cea137c37589ce886b16dc2ea443387961ea482993e3191d10c62808900876b1ea4829913120e90cb63d4905320ea14bc83242f3883e10942dc82f30a920bfe37080f727390bce20f84252aa50ac605693be84ab107c79d42518a16477a123c03924a5090e19691d2847b34f486642318a3a507c96d420f83164fba073c6fd0e9101c603880819ea23d1c2388f3e80fb152497a854a80e301c403e8f0103823aca03ec47124f901c678181c11d6901562de9548806300c4a268d8a80970f2c9c340318096020403880310c5a107c02a87390b3a0ed42c9858b03ce019c6be8d572b121b6c03e408180e200c4ab6805500ce012c04084e91b7902066ab86470c9e01f6abe8db0809700c427e958f00964972038c07109fa00c4ab6959300fa1244ac48647190e13a464a407d80aa00c469382c509fa19d439c85930b160204329807c810313f401880551a4e0b1433a956d0102193c368809d8b26162c3924081806213f4ac7925d00960204ab6865b0d72356c6dd4081806213f4ac9807109123232038c67509fa00c4ab680551a4e164c2c580712b260b14331849d0ca201f639286d0809700c4316804b00aa162c2cc925680bb37242748d86806b16a4a46403180ba13f40188071013a562401a849f232900d601a809d2b1200c4038805d09c602046b38d43005a184c25981e100a610cc40888190f1201f41188d5504a236dc11e8db5041e18fc073423d8d7236ea107cccf09da36d2073cd670c26105c27e806901ce36d433587690da636e432a958481cf0ac4ab94081806a00c402e84fd276a138c02a87390c16083c699823501ce020443c829b01ca08f425b8ca522061e0c2f68cc11a8a1ab211ec09d2b1200c4038805d09fa4ed42718055093e2f7a107c05d006a00c42719581218e))))) (q (q (q (ReplayFast.packedGroup 6 0x164c2c583af0b3211ec6908da91aca18a48be86c310d20c246718da3053232ac171827b17750396018865d04c2323401883af07421b84185890f08ea34846bb802b05ca493443387c3238a03948d88cf080b7220432e809d0062247c130890f1b5e0b9c36286cf1aa6368c2ce858b00b645f46c58d6509b6207a173c8810cba0274018891f04c2243c173491f9b5e247c04e888112d20b1c36783a10b26162c6e785e11a0e2ca44ab8408923f36bc04e88810d9e243c48f8a3e921f00c44b6890f1a3125b60188239046634524b4c2771a0d247e6e7891f12af45f4ac3491f807e4e9404d42e787420ebc1848bcb123e0b9a4a8d2830ad925262c985991c022d8248fc7370b161cd42cc87010e0618a42a449178e0645a42a4490f847208bc69848819b5e1b2c6cf42e59aa60b946d44867875e0ea41a08d531a7e36ac1158bc6903f12cc5ef42e986aa4702173c03105d2346469482e719ad0ba66ac82e505d2336a04ecdaf0d9e027240ac031046a08ec68a409d9b5e104c04e4651991a11f46c5460da9be20122bac5b72a7114ae39b86490e3911fe01d805f030e0252218d38b035d10961af8ca6884314742a341bf837e15242a580450c521334225441f8e6a1d7ca4c83b684ab0f2c05a9346803b00749ca8b3f03962e02127c24f1de237940b88ece849f3b2c6ec816f1bb903860708ae106c22b72070c36706da2f2206fc00b2321008601080df1cf212cc73940df896e12e47ec4021a01e3a0425a8fe2803b00740e681d31671007658d81d916f9005e2eb886d101a0f04306400f81be243c070824f003a27141f38651122e003c0108713002e04e40ad8df30b4a26c200bc0170042037c487842508421c2400e857520dd005e06f8709049e003c4e28651122e243c070895729a20f9c6f981390baa21b44068867103e218c3d48861209643f40ce801700421c4c12a870d129226b421890411032140c27884f30e5620e4295847e84ab037c00789c50ca2245c48780e112ae0f9c2ea88612096054440a40e1803a005c3288917001e008420f8da7025203844408254921f1c2448f80170e2626b4487899a92874adc826910c923f0074210802102b615c2487c651122e271400788cb8772250a127c017049d1a6e1dc869a8e1b0dd491f401d802e0074127c0e112d900764e283e70ca2245c007801d262e4af445788b3217221144878ccb0bb215dc275855881bf194448b89c5262e22cc422801707ce003c66585d90b5213f4a88870d123d0076388890e802f232c0078017003a037c12748cb8ca2245c4e2800f0042108427e850b12a2175c430904b262e1c24465857111f2056c4b448cb9196243a4a8c651122e008420f842529ee21bc4a849698e2625a2348c5571e7d077e0ef8619006e1a424a1c5030d35241e2ea886111e3412c98c48e3877a51720a8c5d510da20340a8400f8ca2003c48b48cba6322712007c00f1929230e16893c6917b2104413424f849e25f2329c6eb0b5e4c3a010c653001e0084478454fa1a221b2010cc9d1312005c00e88c32ac2247c06f80210a9e238c1dc869b09fa250a010c01d002e26244618c9d117a558448f80df11960f741f3836d08420084483949d0b4a534487e84f317ca32d479386c3282d271600788f09313003c65888f1117a25761b689458b5617542628818927b4834431454f825e153a474c3b911d123e6827904b207e1e2498b48e986be100a46ec4ed21f9235e1f888cf8d4a43f240cc3bd09c51e8e1f38d168f1b3a5c7a584f31e7906ae1fa81aa8c8b0dc487b400f858a003a321c7252521134e1e3941083570dc4924400f801e194448b81ab193a1b3c26946058dd6550a300c3f3199917ee703822d04763eba2f9c78d1e35134e16084d288634a444d844238f464412007c00f0be60b1c10181ab09fa194448b84231a5e10c463a85fb0c86247c2d488d7259a550a2fdc37d2549108e32889171952108c3288917195217ec1638021002e003c00e83d105821d7c8f7926b11ba502447445fb858e233a269c5fb0c0218142f991e3049e10847af8f4509e63a7a218cd2f079e06ac007801d215a172c8c380cb09a653243a944239936230a128c18b0ae106ae3288917083e10c40d593cf09be19d49e18ca9103106ae0d58651122e10c49e18423083e1094a76886f0cea094448f8907258e23a2128c3cf0d8a49aa0d5c645086206ac45e8651122e108c20f951704a253b240ad2b7128906ae32284310ca2245c211841f1312137426f91110b4617242e38675102a175443187a920a623e44ae81ab127926263228421002e107c24a84970cce482a4bec943196a3d2c2798e969287093c65a84e909d63a72480c3c726f206ba47cc74327660f244a1481991ae247c1e4869d8b521ddc3a144318ca2245c2189511086217ec2f9869d0cd21a7412e841f131220647ee84211ff210c4715846f11f12066360869d886218042f98021002e003c00e89c50d3a0b1c16089cb0fc6032c04b91ef1efa325c4be8819120127164c484310842107c7fc8fdd202e11b447c4989849e19d44e289890ebe1b424c4c9c50862005c0078989058e025c64b49c5886217ec2f982c70cd110c62188421083e1254365901488631944218891684a31b041284989938a262433f89c8997f11c423e8e0e997b0b1c04b4cb5849e) (ReplayFast.packedGroup 6 0xec61d983b09353140c2ec499fa61a21824c4c123255d260e2d48a4892f332242ea497585ae054c8b1410191da22fc08081d9122525c62758f4292c316d4a9c495386ae4c9a4a3c4fd0bcd24e61a682cd296124c60f581e707b61a5414c49238ebe4f0c1e885cb1782484a378c1ed03ce46ea373c3f9069119a627687588bd71d7466c440d918e244c0e988ec87ff0ef42da81ac85fb07a40f581ed19f63c9467e840c82670df44ba41318de21b9c2f5410192c222fc080891b07fe079c4a983e7131104061a589610cd222fc2fa800d003e181c4a98101117e19a44b0895306960ef4098893912460f949c690851a1a201449886e1135d04c61f388bf0cd225840988953077a0d2c20188030e121734099851d0ade25e44c182fb05fa5472099c8bf077a100c401904f1a0e25842fa81e9001a007c30381ed03ce04cc37f8971062251ac1cd93e9128d04c64b088bf12a604c2356c6e1133d04c61a588bf07ce4cdc40c41018e0204c4a8e86ad020227744b2c5b11335258633488bf0bfa181c4eb89b712c20dd44b285b90a3a04a42a4871f0b7234843e149658cd226dc45f89d712c20dd44b2834b077a100c40290531a6125861a585f50c0e1c044f08cb1077a25844ee8d0d07ca25c24b0c3bd12c226a4a4090b30f520e4492d4961877a3434a5083e512c127862e685b9084254740c492db19be1c1a4dbc9b707ff275c33488bf07ce17341de89e113520d841ff8803100a1ea4a4089dd0a3a15bc4bc49e187ce16dc2fa86070e020ef4202911d100a32c44d7c7a9135d26de4eb8669117e0ef40f48975073654144b289e1136e25e24f0c1e90cd225d41cd950512ca275c45f81e7131316dc1de8405131244724dbc405100626dca1749d7934622fa4d9c0b51d11254e0ea81cb12451ab64a98101273916362c686ac9347072c46349898dc220144c4830e93170c2c17f830893070f9c1de81ed03ce16dc6869295133519a645f89b307ce181c2fe871d03d207b4334834b06c20d141a0813919ca0e6c4ba89611346072c974904d28d525d60f681e71a3119a61f3866913c24ba445a880d12f224b60e588188cd30f9c30385fd0e3a0ef41fe85f503d200340f681e70b6e34dc4ba90851a1a266ca9c89d70dc21bb407b80ad13460c3c188837506e60e6c1e989830692262c68b892d191a02643348ce092eb072c4ba4d37877a4c9a699c7112ab126ce4d9835711cd26ce1f38d3325d24a444d94d3387ce22fc1de90609a63246c95689029a53073c9c24c7f845e31fa690ccdf2319346618481292801273e1df8361139e42aa68ac36111053436a1284029a0f0ef48e594129a03414c9b3496587ca0f844b249afa0ea267e07b951c928f4e344018805209e1ea4a09910f135d05f62d4911c820304040be89308203251c080899e9357172c4d54cf58b52550a678c6a501b24d02674c1cd2901339e1e0819d04ca4d22660c50b22f126de38989b6920307344804cb19982254e3768cb09253246c37688de82fb05f449449218d8e179a0bec10d124105a60b48e0b02fa376a0b4c16902f63b620b7c16f02ea05ec766416f9bb605bc6ef4181830205d477c41018202254a672c015003e058a671c5bb25a533867888de11e4608b478b4cdf8bfa00548774cdd87ce4b0c83888e8928f040c083894699b7050c4ab4cd9801a006c97687510195335e2de8cef0a1a1a4c97c4cd591da072c45f4ccf878607546ba4cc98a12179a662c9cb080d32ae2d485d493a3068465549b99e5a1b2c798492d925a274467989b8998713a474a4cc193521bbc4ee4cb587360cfa658c6eb133d32ae1fa83cf212532a637e9236994f1c4c5454c9d8a0228aa064c011000e032264dc14906a61c541f59068992f4ebc0e14c9585a24c7a646c5b90872433c2cb8548861b0b441ba830c98eb16bc3fe4be9897a15f4299468b84de1a2a5f2c1431be52f7e33f89b0979721b44069444979325b444e4bc786da4e325ddc3bb264d2d860e08eae967f4b0c85e91049673420441c4ae181b24cb256ec23b1f21272e26285d493930f9c0ea836d25d2411440c49c589ce13a43fe88ad0ea926c61df9301080926b62d287772585266e1de8be8931303dc3d490748f4b06143d2840292fb1a9487f496da852200a4b4c3e703aa0ee42db8d7492af073c1f287b78f6e070a48fc36d077e22060e78ca690ef0f5c3a7486987ce332a433c08d010e008a42cc30f1a4e5192336c64f219219b403f407980d21182027c04f00f11e5e83a8797191d10960e78424903f10f406084dc8f9714542ad47c38b9a47aa3c2c045234e113c3148752801f003ca874689801e4aca342c00f29e9194600793928c13003c42c459d801e485a1d8c00f07611666007868889b7003c6e34127801e049a1d7c00f0d090e86007937e85cf003c9c44253801e412208dc00f023508de00791468423003c885407f801e094a029c00f0c11008e0078022805718e4029823700560b9c10883a106b601fa1d0c60f243e1e12173c0530c1e08dc01587cb0fa21f143c381f706ce01fa172d05f0bee12a2171c2e31d7a13ac80042e389d213b475940e58a2a16bc990409d807e112202dc05b1102027407287370b26166443b957681cb465402dc8810cba02746d78031121e247c130805b0ca234fc6a980e5191a00c41d9859d0742)) (q (ReplayFast.packedGroup 6 0x214c4ec4c8d882e107437585af225232e24e8c3bf27be1ca49c649b9926223f2491c41d0832106c3fe892290a716bc42949a3883a106438889310ab1263e20b80550dc214dc07b92972786253a498d0b9115e4c2a429c417083a106c375929d10a524a620e84190286156a491c84b10dd246e1e6913c8a6f14dc2bb853883070db40c192750e5d244ea3486fd2555243e168930506220dcc931490b92163fc4237900a921711ec23a8fd69207106c20e87fc91fb15dc437c7110ab1148621c85c1024621bc46391f30a42147c17380bb001a198c24f48f58b824e7483280f7114a4fc48f948f1914a23b6422955e90cf16f43a948338b5220ca218c39304f210c20b3c3dd2a0102660b38098837b0f640de43a38746425a000c47d0001003600688668cdb003433648e7801a525a007c00d001d1a2600686888d0b00343424651801a194246fc00d19191826006860891b300346584599801a166226dc00d09b5049e0068126875f00341d743a1801a0e82173c00d05cd094e00682528237003408d4211801a084203fc00d00fd014e00680528047003401148d383a2552a02cc05923410cee19d874e919b2a4450981cb1455231e6608597112922fe0f88d1c8fb31a943ec48b98a1e179a378c3b92a51181e2d485031905180e1f890588bfb16fc8c645fb8e2a3d622fac4ed1c8117ce6fa85f31f5608b471d45f3847608bc70145eb8d96107e3609334881f08ac7d7440d9f963e641178f7685fb17ec7038f6d046a3e32100c7131eb107b605691b283d70dac4c741e98a1a338c36285e683cf173400f918c826732e4478889a820316bc012d2a92615007e36785e280370d4c96440159142229c3f6880d265d003600f8101058e0b1446688d30036003446f81f111be17d430381e70e0224a41b28f72801b006c08082c7119a007c0f4800d002a079c1e680250d9604cc0498dec804b04041e6801b03da079c18482c7119a0b0446c86030bfa17d40f48607082a0fd447388c723c6082c17e8ea51f3207046fc82011ded006e08082c5001a006c0f580c711a60b1c46682c111b207a4205840f082610340f888df06e2239c10580251a92424a012c02504f6327a206c1e719b234ac84941eb82020b1446982c7119a007c0d083cf03d6237c0f8840d0816104c66c9092881b040416288d3058e233400f82c111b207ac46f81f1079e07a420688e713a20fd448784150d96337a206c1e903ce082c1a78f6283d70f3c48d88d3079234f4481940106960dc4a1e88e68203007c0f588d905760afc466810111a623b448d81e9001a00540f3801b06d6101c40287a920a632e4999890311fa103469e88bf018e323c9d9827b0cea3c6c9b686cb1a9910362fa860703ce237c380892903e23c62080c91b11da0efc2fa860702020dac463840d07ca073c2df841f117241bc2d78701264e240c8c5890a83d7007c0f5810111da0f8c48d83bf0bea181c463840d039e16fc45c906f11be1c041b08883113a240c401918b20964c2c48544cf86c24bc220fc91b06d64bc449486eb1a7a240a0f5c8ed003e4fac48d401f803e0afc16388c711b2006c0f5875d17ce33544a141eb803e0afc46c82c711da0b0c46981eb11ce231c1f181e9081a5114401904f209651ac68281390e1235541a241eb87760d5c5e4401f83d6233400681e70036107c476801f07b60f5c1ee88d3018e237c45f835d03e23c4c72b81d9016a244c66b88fc803f007c39a85eb2125007e0f588cd03d2003400a81e70b2a133c00f9177012d17ae2f5801f883e07ac46681e9001a00540f3801f081a024c3c145eb87be107c47688cd0eba4bb42f5875111a649bc1b588fd117e268c68b441f83d623340f4800d00360b0416283d10ebe4f0c49188d911a6031c20a88fd117e0fd405a88e704160d6472f41eb919a07ac0f685f307a2102c20f45f391ea22fc1a588ed077a17cc3ae85bd264e4a3448545f391da23d445f88cd03d2003400a81e712261bc40ec809319c21b2c2f948f58036248c85692d907ba3da42f5830307121bc648988ed0bea181c47a81d90de222fa47ac34b122626e445f85d1077a101c402880b0f5221140d780ad1262234c68d88fd0d26175caaf90a512064db447a49b98bea181c378d18726621bc200fc913118e23b41f2840d119a17d430389b9003e461c378c7051ed1007e48188bf077a007c46f86f101ee556a00fc00d003e0b741ae810d026e3b3a4dcc1e703d207b467c88df06ba26e26aac40d069623b446382bf11b20364a4f4d53877e16a443a4d4f82f2379a6a6c09719c10cf68da833c9a9703a402b87669a8f465c0654d4585ae03d269fc00708c134ee33f9280911f16a4376888f215534de28494209a630f74a904d2d86f21c820b3c00b000e059a692c0e9063605cc0a74d2181ee06c268cc36112f133062e08cc0903f172440f4cd78eba335a212c3b9084909562da825498e70434639461588ee185267ec5b92655080601d820099f70754a09464587ea1912210c5b90841039e1eb80e68df3171c37c4ce58c3a45aa1d8c3a5076131ee0188c7a99bf00c46924cd9806234b2170c3c105c132c639a907e991b195c74d4c89a5be40c2007c3d5001d2f060e994dc93c3074ca6849dd871a522a4ebc3f120ad26de69e94f0935f0d2c6ff432387d60c8a0fdc37f03f5) (ReplayFast.packedGroup 6 0x1e163c28481126e0e542d3892f0b5224ec2a98d75278624aa3dec41d083606740e9921c8f0b1ef43c2483d8b52209e3bb90aa8f7b050c46445458a8a3cda3c2c7851192106420e855b10a21ef40e8946a9003046c8d94785883a10643c288af217221ba3c2c71109021d5c1f383f113820b044cc45839ade270227dc3dd0b961e144d580491902113c3128d3089ef120448a432584160c9225fc417083a106c45e4481897e2304464894b09ee16ec8fd80f709f6120420b841d033a336441e853289ef13ec27b88011246120442188db104e253c2df858312de24a4497482789f6252c2408417083a24d40ce8925104e210449f85bf23f603dc29949259246252c20b841b124924d627d89231296105c20d8cd91046249625d84bd0cfe02b4938894091b7252c20b841b13aa256c93880ad12f612f40ce8cd91045210e491894b00aa1b8469186750902105c20e841b0a6220f44218cd91052067425d896e89f712042d785ad1296106420d88db13aa0b044c7896f132a20f406c86a5105a13ea46dc94b090216bc9e1891c89f3099427c4801926a2494240852911b6200249ac481124a16bc1ca492592961d8446d89249247252c24088db124616bc4a38761124b26344f14923928e252c3b084810a52236c1ca89e31003327c4bb439592460e546b645839296120420b841d083247ec1e780f724d614cc41e884919b215640ce871712cd120646d8583082e252c4ac83cf124a271c4ec8d2f1a7a24d44d2836712c6278c37692c9136a12044c2876306ed120620b841900ee197c24088010e65258e4cb9270924b252c4ac8925134625ca492cd2f1a7a26e420e84190e2235b42ac83f3109224944b1888b06ce4d724dcd2710b06105c4c689978ec2348c44c8fea931b268c4bd4959897e236c4ac89a3127d20ee4578d04897f252c27b84bf03361064491883b137225ba41dc4f7131a4f0c41d498d833616dc491483b89ee066c20c897b1372248a417c1c9199913de46d890c897f066c2da84bf1076263449188db0b06271c2da819b083a106420d89770ffa20bc27f84f701b20ae44cb498d91b6248c4c644bf91b612fc49189be907702d42da819b124616d40cd88db0b06105c20e841b138e20ec41484ff09790956375825499b3107420d8838917b16b425e88bd0a6526ee9ad84ed28cd252e25f88ee91271c244c348019002224a46dc5cd11b616fc00f85e0920702b425e48db897e23bc2e68c8d1296160c20b841d0832106c47f88f7118213fc6be819b123a240c41d882f105213d425d86a50cfe236c15c88d49297168c2f184bf19b21d844a585b51375336666c895b0b6a2752646c5cd1a7512fe25f85bb1a9a17346464d4d87ce35b448644bf897e23fa415c82b0a6d34ee2dd8c8d8a1a1782356d0530f5241d43569064930f17344444127824e008c222854892d7016c2d0495f88be11842f68007089520de22584208e5301b482f44bf897e31d439444bf89fa1ca464684170eba4bb446488d5106e4cd433a84bf07ce208c82592e9268a243241bc19d083a106c4608d811a991ca6394891d0b6623246af88ba8e533234394910921b202b448e8583082e20dc4b5895f09fe34ea41bc5b30b06105c20e841b033a20dc41d88a510524ccc25e84ff130d1ca66c3891d1192072c3944d87927e256c0ce841b083a16cc41b880b1b0248d2394c5b30e5135f62de8d7c991b361c3ae8c8c9b0f12ac2c1841708323fac8038d858892111c003923a9b07105c20e92c30de644a26c0c1cb118135f63ae85e2991b2414646891c9af717bc25445fb862a17ea6bcc44725be18a43a54d77a48614ca6bacd6f1269025601f8063012912fea5984be9a7f34fc2244d0783aa341a6b8c25b04b2127a6b7c3e71ad917ee39085fa9adb107420c88f58e22512497442b1887223d437090c52aa219d415891108e53066c1f383bf083a106c41c87fd1006226c45684030e821ca498b4d658ffa35926b5c36d264a100a2c1c5831191359e37087430cea43124a0c2c51281356e424883c9aab19d469845838b0622e26a6c5b52412346a2c1c75d0b0531d63ae85e6937b24ac4de93311295160e28785830bcd24a60ce841d083631d449445838b0624724aac50f2319160e3b185831aaa23bc6a68d5f0b6616bc4a78d5b12a9357e0e7819d083a106c41c88031ab9356e1df85090b72073c8c6938512b1353647783bf033a353448185b31ab6050c47f8d5f1219356e1f281cf1ab535361f281cf0f6a20140e18d5702f2105c20c8d4c9acb22b49744d5f8a1217f26aec36d1aad356e1b68c969a9b3cfc6a68f369ab302ec06080630045355e1df938c9aab067420e841b039216dc41c87fd0f4e1ed483a8c8f039251ac07b8417083205c493d8f3f1a9b12246f34929909624a26a4c5bf0bc134ae1b69084996320e4a1f49d38b76436a2c1c58312390c5e18b8f9e8b07268c6588c8d120a268c45d85b91962105c20c850f0b0616dc2d989d3087214846b18d651fa625642e6851d272e11642d08cf9894a049a4e9d18f13a5160e287819d083a106c2c18837101a22949ef94a921561b8433a90c5231e274c4d2933326e604a44c6895907a6072c471830d136933562d988fe996332c42878cd499b316dc2d9894e99ab33543b185e699ab463c4df4cb1833a214c4824c9f833a))) (q (q (ReplayFast.packedGroup 6 0x2ab21a6c8c1118628bc07688c9152a074c559937314f60efc1f9885315120d3497f485394b223044618a2f01da232454a81d315664dcc53d83bf07e61bb469c83610cfe220c2008aa7155a200c402850d0376413c82587d70fd60e741cd85e7262e4d6c42992770d961c2427690f291930b1452c83c91182230c6978aad058229ac56b92b0918728bc0768a1703962a540e68ab30ec60b142f38a59142e1b1c2868aa7019a26ca460ca2f13fa03b40e78a9505820b145358a59117b0364352841891771a9428092b88e4b4adc280872490df172c5e64809a5464ac23e9c5010ef7128488680d90d4a1dea3d9c3d303f20b444c540ed81da28ba3cec36d2a4d1dbe35290908e970e241a246d587ce0eec9f3423f8b5208fa33dc8f12561101628086a52a3d0c76436880d215108fe99990bd190d03b6076894314d508261f9819d209e412c18e87fa83db0b441b98cf6826351ac3ce946681db03b409882c1152a07b455a83f314f60ee4202880320961d6434f904f28ce0344a3581390eae20243e988050fd61f5c1ee85cb0e120d849488a89057e425452282090daa07c411f872726b2516468e41ed87e629ec54a83b9080a200c0f687b314b107b653d8a9507e60ee420288032096201482987eb0fae4ccc55386ed25222a2415f885303d904c60768a7b07e6242450b83c310de2acc1608a95080a200c402904f20961ea4a3594670eae1d64a4080570c762ab40988ab507e6412c3ac869f25da1d7452c9083154e1a4c3a8868b0a1a1b441cd839f0e961934a4d4131872a0f0c20288050f5216dc88e89b1191e41d433580a1291204c208ed27f296d03b61f980ed03420f5433d8ab30b7e4dcc4fe811d156a1cd422a8a8907f20b4483b9133076e2964131826d0ede2a54656836d0776200c402949f2122325c82587d701a21a7c09c87570e12425410e821b0d0a094c3288675062207bca37476f8ec251ca08ed37313fa0fcc1608a95246a0efc1748803100a2a24827904b20a60fe4168946b0eae4f1c09c870906960d2410d9085155a451408e80c1154e4ccc36ac2bb14b119ee076867b156a1cd40d083f305822a5436a8407288a0d5c52c907715111b561ea88031016412c42292912abe2a2455682bf05a2451409789128cf70fcc1608a95194648d44018669a09e412c334946681db285c4378ab301da2ad41eb82bb14b20fcc160875d0ea222ea076c2bb14b20b7448480ed05822a52076c3950b6e0f1c1f9819d288a26c488e88030cf619dc218904f20961feca3587570eb203b418e86d50c761dba45dcaa721062a52437ca17057629641f982c1152a5574a2247b3a09e443415d8a6a83db29ec54a8a450f6616cc0f68aa68f670d8437683e725e107b653d8a2f07ce0d841e2930306c21bb41e287d70fd6414c83291192562285c33a8aad03da03dc09194b105e24d644fe82cb03de29640e787b3018a0f644018299074a4f1a0f6d2af14b207c40f68d1c90a7410c52c836110de03dc8fa80ad10a622fc522485386f627f442987b290df0d841f99359148a1004429c80320960afc95b8a6a8f3b0e54376805728f242249ce88a501d204243be814f191e47843ce44f78e1204e40d5441d87ea0dc4461441b8c52111a1cac4f7072a16ac429841d0836066c90e4853872a13dc0e688c88e97170c108874a90a3072c1f2953885ab148c16a484383964432337c66f219120ae10890ea90470f9484247b3839e42a23c2c4d109f518c61ee88510f6620ac4d5461d82b242b4060c0bb0182008a299c61d0c3634c2290c045229d12062858520883309943014395918213dc1ca84191191105e2e29054872b0e54486848109ee105c48e88c9278614cc47f85a70f0914ce46481d11175105e48e848109ee230441180f711de210c29984170c62241428183a111ed105e29984170b061764436880d21522382299c1db1175105e20b85d30b4a241220bc0f710c620fc20b893303b6153a20bc417083a16942994851809245f48368d3090870f9c07b8417083a106c42188510b4e174c43088631072209425d86751a6232046b04851925e076c31885d9139a21b42c1880d11d22672421c3e701ee140449781db0c6227342c1899d06be0ee447490911006413c276946712dd208e96c88c08903120427b88c11192208c09180f7033a21444824823882e107420d92d9138647ecab2897b0b461724056819d13aa20e441180ce890313dc1fe88c11086214c96c848127fd214e07b8123120a18c620b841d0b4a18c4aaf484389ee074c464483b877e2f22191c3230fee20ea415d1a71a611ef61dc86ef1056100a3c2c41d0836067490e45838b96147437e812f0a95106620c819d0b5223bc42983cf0b0624140dd88ba8b07107420d819d03a2487225fd4bd266510662d487bc872b230424089150f0a0e5420c88ff0a024b6407b8123120a52cc25f4419923a335420c84f711fe140420b841b0ba63dd443188d5104a0f649b484bc88332474091812119aa24146c188e0872b1e1420c891d0b0616a41ca4583890227942409211134e210c4ed8d2f0b05210e2d78d8288331e1420c884290a3105c20e841b0b4a35da20ccd2f0b9241bc96c80f708320e544d185a512e5106624084170832276c4d386ef072a23f46ad8536908712042c1878502da35bc4de85a50729) (ReplayFast.packedGroup 6 0x5746a24a599e5a296411993f294b33c5c1158f22881f00fca9b440d881a103c11982391ed9103e2078f8c948b493c2b549fda306379a297ced11eae14bc79b49e38b52169c58840dda97e037409a49378b52169c616404d8576013205bc6c326de1662026c0b7009a24dc2e888d714c5265e2e18ca89317125401f849c816f0aec05b4767942610a450840b7816e278c2928767009a174449b80e30baa218c3d4899702b60dd45d08f2b032e03dc092836b2082262c0428a04932f174433e899693cb04a48b949e3809a174449b80e30baa3a6443690d124cd23ce32491b88ecf24dc161804d0ba223cc1b589450ecd24162ea836b2a4923ce5208405146d1d9e2e887668b8f0efc4bc44bb9506141454244418caa192424e431d888e18a464442998a3a15ac036888881f3171c34240b7809a24dc05b85d1063a29cc50783c30cde2a4c28e80f910c2218c82787a9104a414ca9a81af01ee02b48b98a91094214048448a9907b6170c2a5937d084e110425d8675144e270c1338905053103e66438a9101f20e8454c466f85fe520218ec9370cde0c7402685d1126e1752337c04d0cde174405b89372ac229fc1d08a77080a278a337c9370cde0c7449b955f07720d8415d876f14d123661b0878b87ce25e23b3ca09080a284a337ca79126e557c430904b256e278a17fc7a910c6557a084c66f11b103e687582ff22e502de02689370ba202dc54785030bae21848278a270576270a05bc04d0ba224dc13a89e513fa285c51783e529560f944018805209e1ea481f81c52a1a410402b80a1021203e42808503016e23cc3b3878a945f140c5144a178a0628424fec50314e9279602685d1126e27941f285d710da2034a558ca51415279649b869b1445278e15d8a5e93b716a42d58b6293b316ac2d28b5c93ab04344cd49cd8dde282a0d1c1a3288d262e4c580bd0045271e82989b09387443453149a7893a125c30f844e932f2a0453089971449268e2f6844e932f03644f0493587b21022054c0a90951057e0af815d004523fe8b88c390dd630d20dec35b17a901364d3804d0b0624d48218937037a169c53b8a2b21520ee434d8361100642440efc4ed290906f61f385d521fa21b440686a50576265a026d0432a0e24d449b85d510da203402682bb132e541c46b404d934e461c4d39415126a24dc821950710d21c242e583d9081206f408c8303060e02b447f804d03be057c1a2806f0ae1077e43487130baa218c41283e721fa18ec5128a8513e64cb46f986a1019e1c2c1b680d30276077c7894935926e410c4d389a31522169c2ea8863104a24d46d38123084e26ac05680ce926b24dc82189a71346160c5398a2713ea0d9c7958389056e24d24d1d0430576268a4e0c94314dd26fe2808aa4937b14044fc49b995262a649618a72936726cc6d349b58b0e48f220bd37d22d2105a4d9d2f5231526c65168a27197228ca4d3c5cf0eca24dc7ad49a58b9e4ffa4d1ca931522108c531499d87e621a4513499985a20d224c5c98b0045265e8548a5e932b16a42d28ab0852f1c6c38c8296931f0f9c474498d9fb6185464c8fd092170b942d042f392160bca4c5c23721311b7e29186de8e1b056c386498590da2034a55495982b2256247fc0b911fd25ee0ac856d00c606424bbc5a50b4e2eca190c359064125ce9688a1492df20cc50649378b9e24dc4b3c2c51651258e69e8a22926f0aec49b495b906628924acc1550045253e1ad92c8929728840e889ee928f27e40e88a2a926f0b1449b48bb87de036445d494182aa044c0c9493f8046003477a493b8a02441249bc3d929a606ec49b81d3145a28848218a2b0847140421192b6926f410c513893594c60fbc06c8a6311762a42499c5030ba524be94188889257004c003813492534a4457f4925a78e2182491c2d10dcf0874373491d8dde1cca48ad095043a1672486c21b21291ef61af81070f79231e9b68cc1118e54c467c49098776444a482c2b7248123fe05f802283eb087487b41f383e607d4470414f829e00163cf800491fb16ac2d38b668f9b18a43e648f7807e0662478c50d277512f621484bc91df0d9445f48e18eaa1dc2146c5a90bae42f49994287850e0a341db48db8e26307a46ac3c90cf523260908192823f047c05f956490af143c38348558e6e43ea1cac3951a951e5e1ca879683bf0e540ef4679872a19e2002c39500091dd61ca87748ecf0e543b34771872a215a3b5c39510a91d561ca87708d470e543b54641a4be1db445544f58d461d5432084f4911f0d9c44748c39bd21c72460cf5b0d9e3d1a267cd670e810d368258d050e12413ca358139068a086c9e382d701810bbe37684ce857b03b4517834d057a2a540e98ab325da29641a680ed118228bc15e8a950396285c9988aad230e29ec3778361215a02b496c80f703a62acc3ae93350cea4ca215ec2c5069a0f444608a5905de2acc9b1876115121c8415e87130ea2285c52c8aa7019a214e05a8e8c85df296451780ed039a214c50b42bd91820d348c38a7b26622ab437783c1215a02b496c80f707a249ac99a8a890cea0b341a9828505de29143f782bd0fb64ce45354853869a42b405692d901ee23048c38a7b07a21d7c163926b266a2914544867505090d3655a88c1145e03b41f988c311922a540e98ab326e629ec1a690d91a2a)) (q (ReplayFast.packedGroup 6 0x6849348f2a978f0eec1dc8bf69783076cab08aaa9677169460841df877642442718d1503be200a0ebc1051426041455e81d712b92af65a38105152124f61de85ab07ca17544bc893d1be529ee1dd83bd167527461dd8bc68de31bc45d34131a112226c8278130937b340443148dd87e62374996498f8cfa2e72484c3c910111d364c78b92825b0eec1dc8a4c820b04b408289e88547218c2e9412d825a0a8c01346258c4a18a43a6412d820a2d1c4848c9f004e26f41f985a70bae43fc663812d10c21a7c38480d1209e51ac09c89d1157a2184827946b027221b4406904b0e1229ec4088cac957b0f742e5921304da42b4a9181a10e6a0fe484a8be510aa0874a4e8f69075e09c41084a7b99522b9ca4893c515b52746436880d10c61ea44f68d1b10222af2484cc9f0b4e26f41f985d7198e3514431886d20a620344e8881115d5085610a82608e8f0f9ca224411aa662a62082c027020a0a8e16094d2820b165c64f85a7020a2d1c5138a1f026b0f9c484410590da2034430904b209e104464f85a7004e443c5a383f328d6519c9ad8d05178204e4068869f0e12524484a821d020a172c1ee90ad27064b6457892132a463da41518aed026a029c3a38a7a820b173c3b2810515da533c91f834b09c52f961fc913c9783293c4848a808a9f280c05a8a1e8823173c6b985970b9e327c6b988630f520b4c2e78d730a9e173c6b98b4727ba2184827910f10c61ea48258c9f004e34e49ad8d0528d6519c1fc869f0e1204e406882bf212a2f041518be5094e10425f2cd0f23922bb2208c2bf0d9e1b2c6818f490e561c9c7948f4d082249a25e0cc9f02092d1e160802695eb0eec5bc4af3a91e2e0a578c73503420f741fc82d1076e09b489985cb043a086c342825319461944346890e95df0eec58d4aed87123cc41b1c0e106c62bda146c1d715a2073455f41d783ae07445924027804e251c146460381b2180a0d1c1a30045253e2d392ca804f009c4a5828c882b075c5044027804e2bba17ecc79215a1d7c5f380a500224e0c99a83d10e6a0fd4163841529e6024c360824305f9009e0138aed0ebe0a340e88c79193e1f8496c86e123ba2bc44a78a2495e31d7c63c9335215a2f9c052801103420f4439a83f5058e1054a7994030d82090c6f84aed95da2bbe45d89e895db0a340e88c9f1466287c64e8f748f5b346c05a87ac959714145514abb83e209f2146c28d14ce0a344a18a2a954f557c85f84d2931f344c592428d8a022a9c660898f051a29ba553ccc1193e292a113c2270ad5263e280898f154e4cd4363898f1e9d2a9e64f85a70bae218c3d48cc113fb32945044993a72228224c7c75f004d25f61f88aca927b05cc49e491380922a9a04cc18b013123261eb89128b2f169c64341bf8b2e06fa0b4c16913f918761be88c882ab055430e491b87ea246a2fdc5530bf5251621c8d3682ef05dc6a7493783a232aa493c1db131d1f9664f82bc812b122404a401783a6005a3cec3bd1a191dd61f28c96837f16240df476b83a22f923a9c1d912891a561ed86950ea51bc64ae8b248b8f34f456942e18dc23554170451b993e2952217c5a90b8d01361b68cc4804f0134013842f03b627e2217c04d193e009c67c8a66880b16ac1de8978820b2a6411f8a50816308446984027894e009a026c501004f534c2028027016224dc082842f07ca0134ab08d1d17e910be5c48b8f051a01345bb410595ea328456540b1816233dc01340b18162009c08283e5033a1014a698af1124e169c37885d71782547ca728aed10c2218c31d870b0b06413c412883f15e6070c02b84a119aa14643fe41858b56169c5a340b18aa6534c2028027020a1e741f28af1124e2aec2d394e50bae2f04430886310da413c3d4880d03864104a86892d01d2015c692802f01620012082c027080a534c3ce8aca804f1014a698c21004e30a4146897c804f10145778b8707e6534c61085a70bae218482781c3027604fc432879910c6331c87f863b025a264c2a9870b17e62d146a58c1b06ce20fc412819d0b4e128406986a119aa1ff428d87e50eea1dac082842f030a009c0674d4b880a534c6108bf3168a2e1c1f985a7198e1c2c57785d710c6209441f8861209e070c09d813f21fe18ec09689930b06308c66ac5a701a61a8421592fb019e19d40568d3113561b8407b853897e7169c2eb88630f52346c4bec04d17e5101620294d30f3a534c4be85a712862e9a215c42d085623824bed4d312f9101666a94d3128610145684d4596062c2c1468ae6961b169c2d28b0c9a7354ec5a94d1d877634561b694ee99f31b5452a4cf7a9a61e7266cc3e3288910162d3840499ab2bbc58194d31983169c4bec3f112f922761dd889c897f0efc25f493b997242f449d46ab87e21a943554cad8e262be2654d29115c9329668d8a4a894f14045484271894e09c2651c6511355010e1038047008626aa64fc2c5009932664a18a08991329bc06c8a3298734d9c5194c2d9a6a408a60fc3f518ed2f3601f844e97932a2454a80929767288ca408a028a47148c2b8471f843a1c7a588c6ef17712ad686181aa956705e478145738b0a15ca556c5f1214d1c7e38d83448a47148c38f426984d202aa553cac522fa1d4a54ac03f00761522544c05f00c64b6a53dc6730421089e113856c94d74654941834482bb) (q (ReplayFast.packedGroup 6 0x31046fb8f8b046a3daa621c39d24013106620822f04763812620cfad045a38f260dd5451c4d3046024844a970338c481082351f4d25f6036816291632e044be8b96909b311c7e647f781e244e23bfc515109a37ea38fc77f12391bee1eb94330dee1bec34984db0e3e1f7e34580f8853f22c43ef88af0fee0fac14f4bff8a2a15625fbc3570e262eda4ebc2650e22275a5efc21128652f461ce8cb4822f0b5c08b92ee976f51c44964b7384ca1fea150c7df07e20a823c0c3f326e90e361c6878092fb07c45b944a58e121c32222c4df09c21114252802290571a2c84a821d1056465216ac6f705a9053e07d814e83cb0d840f2496d86da336a34cc69901f1251e1328cd9275251ba021c3dd0b964cec02148478e224a9c9fb47aba51604343d5476192da2272357c7790cbe2472346c68d0e0919b61ba84bc8bcb464c4238c72897b0b44a2042f3822a049401141e586d62f420f1c1e303ca1fea074c0e913fe0bcc4fc84bd0cda1d8c9a285cd0bca28044f389fb255a226c82592b7058227ba2f2c2c125da348c3b080e324ce27bc06689470d5e1a9472344bd8cda1d8c9a285cd0b7e49c416089550bca02b413b84fd09791afe3638d22897b27ec93389ef0942458425e466d93f20b144f483f30cda0af429089ec8cdb1afc3b18bb70b72280416083d125da038c0668947057a499c4f787110d4a392c3368e468d7f2edc16082bd1a7a2f7c162897d0d7d2f7e500876312412ede5db89f892fb0fcc4be4bb7858227ec15e89e913de06741f9875b89421a943ad4bb58dda2e761e280248fb31a943ec475b8b5a1c4428a929f0eb51d862de87610bc92b8e3888b9c920712840ce83f306491afe95a890285e70bcc4fa45378a2a32c20fec1fd0045148665792e885e727fc07489f91b2614dc69e83e705e628042d982ef13e10bce3ae92ed07ba42b499a87e1268a51b429085e70a1e4f8435f827708c20bca481c5b3266642ac57145379b2627ec2d683e7176e28043758cb91142228c4208829176a13f42878277085214dc29880f70afa240c4554bb78eba4b643f080f70dc24c3c15e85cd1af92ed66c985bf0266463415e4b678cfe2d9c9994ba786d610025cec71315fd2da60ce937096cf3e2445148a987c60bba418d2e911525252301c6eb20f512f62d684a109fe12f2192c5ad169d0c863528602853f0d6410583250642070414f47d981b220c2074c0e9058a03a416087d89243248499a4b178e222ba256dc711162d03a607482bb15b52d962dc854a95b727a44a189ee81ab4fdc06a40e993fe1f6407489f884db0e7c136921281d327d44f680e907ce5114402905326662802074c75d01d22b6c3ae93350b9a16f436385de95b70af45b283e725d222d440693c5057e2b6a5b2c2bd07ce4c94a224b4f8a2a35923ecc9ef13da1f644f44af7909e41e20a5c5b317bd0016002814a8f5b0f1c3d640e9928e395206ad46b28ce341407480d50e26053a55ecf59211a3d5a53dc38917ca0e1a070c0e106ca2bda4c7c7031eb9251e4f380b513d91e5e074879691fb04e44c3488fa7922c022c1d52328da058a146c88f051a23f42c1802705fa0af44c78abd128e29ec4649431197605145ce4a7ba86205345c9498fa86225da4a3d431174d23f62c185a905fa0a34a6a802718de34f447e8c428b07160c447c2fd128d160e2c18907111d160e17e8027057a1754430904b0b062e9c9fb82c1171123f642a8aaa851b0bf4013828d03b6263c2d588fd16d22d941f38b4f2a2629ec6b54b4f83b605345a7498f851a076c17e8027131e241c5b3498f851a1d360ed895c8de30f3463b44f790b61b14a34428d89ee0bf414686f10b5650c459246f18e9a13dc17e828d157a1bc23a6c4f705fa0a345b486f10e9a160c4c7474d85fa0a345b4874d079a2ed45db8c1e8de3160c3784bb785a2175443185cf0eca0f341b88cff0b062eda5dac58316491d362ea8861209e18043a644f7804e0bf414688fd16ce316401382fd176a0fcc33e8d13199637cc62984f718812fd644d92f311412fce1a082d702c513162628596978f1b846aa8d8c91930b44097914524ca0dcc4644bc1942a346c52b4b47828a050c51249fdaa7a2d8a46fc36714e5230e13688df11850c261368be483f30b441b981f90612510c6a842fd85fa009c15e85a703b6241a175c39705d527764ee94a6882b294468d8a0e85fb009c17e85a7057a160c51342fd882a27f42d38027057a160c4378b47215a548ca3692d9004e0af40d0875f0fc247743af816305fa3c3c0a28a24968f27f455ec75f1eb527f616282c1004e0af428085a70ba6218c829886120962af499993f71495105644789fd0a02169c2e9886120964fdc160841493fb223c16285a70baa218c3d48209058227f259dd33314352af69fb8a6e911f009c15e48558e22223a218cd4108611dae9c1915b25b11a9e39086268b070fcc3b54431a7ee2e12104c7112919075e1f7876a804f041401389f881630f9ca5783bf19d6082421893b2804f02c40828abd004e0db464f81db03ae1a9c1dd8bc717fe160c59d867c8d4f076c271880320964a4454240b1957a04145e04027804e0fe42e78b47157a076c9ee8c9f03ae06840828bc10b960f7485692132a4609b442a8be5293a0db45f986a90d4e0ebc0584bf387ba172c909826d02ce) (ReplayFast.packedGroup 6 0x169c1e68219193e26440878a3307e2280c0cd83cb143e43d413280b50fa62292087cc9f143e0864255810513220fc483e80ad024234bc0d3837d02da169c1e683fd04ca28cc999867f050622844518a2d03ba16042bf819f108220a437587c1098636cc3ca842d021d264664f84ab020a0df41e691870ebe0b1c066926b225e280c50f8a25016a0d64738429fa5221c4c14f47d38efa348414142d385a60e3a17fc9c50866346c17f8ab085a708643e982d285070a0c99947fb8cfa2a32141c3c90cfe0a0a28dc66709390b4e64f82d30b2e218c82990f485a712ac0829187193e165c43187a905a50e3e0a782190ff626441c781cd1396284c1be83cd230e34bc0908aa51556146c1e48809150a0b440ad8ab4939748440e68c9f117a281a4e2ca1b142a2354503499193221fea1c7c38f0ff5264610c8c9f1286074445e89ec8ff7053c10c87fb14564f0c5198c9f06fa253c28e85c1025227948318193152a056465e4979943e235451647fb829e009c9e182190b9e327c3fd8d73146634f44a7d2b7115a414c50f943714591fee3fd821891af2b2456c88d515a51fee01393c3146616a446b46ab8a061aaa141c89b11461fec3ed82cb273e0a0a4a5c2fd160d053e0a782bc83b30a34587414f83b2053c4a5821892772aac33d8aa48e8b0f2c9968df30baa42fc0c2414f83b2053c10c8745127622ec97b493b9522327c013918708222294253894e8e8b08644a181d88847294446a8a9283b3289c0a782191322076469e92be83b307644bc842329d61d1449d92f68e8b009c5158c9f07aa04840db80ad145a1d1450f4991829e0864513956112f124ee49d8b2692f328cc211c027132e25e44c892f703b2108c5934991804e265c4bb88d692f3461c013494b83a6250a1f4caeb127a2d020a7c4af071e086415e84af029e0fa20d7c5a90b562caa0a7ca27029e34f41f18ca1035d0fa60a78a27193e0fa440bc9c71009053e25788170d2651a40a7918711b6461c4a5492587c624924a5c3e3193e24968898ca115dd236e2d585a5164d053e3499469102e053c2d28a2c829f327c4e5814e902f1a4ca348ba90b4a1a94257881691a70a3456a47438b5216945dc44afa9a6484495f441d98162c2c6308aa716c50e3e4a1821884e30fbc57041afa91e2caa0a7c3e3288a101c1b68ac881af0ef42d583e52abe27844bc8df310c6035c06983570f52053c0d7421787ca16acaaf89e1080a37cc431805706ae1ea410b421994be054620e815104e208643a142878a0a190a10cc5a9043248446978a21033a299c53488d3193e0a1c15e8a61071e1dfc25792c691a7299c40d8a4a8e87054451085a90e861f943cbc99f0ba90a1e837858b024206841be83cd07ea0b44143921a8e8710740a88271149628843cb837d079a234c1e4819d0b52175443187a920a633fc0d7874305960b4413c8a6107d60e62469cd2f14111e5e52583c90cf629a2138c151083a09c453181d303b22c746689211171624ec5c4427182a25584531418580ae1e5c0d64151883a05440c28a6e843328840e68a08830b061451081cd230e28220fdd30b0e22145445788b3217221142ac89c50ba506165108a6f030a461c1be88db07ea0b4407388d2830b461c4cb816d0432175443187a910c2413c2a98c9f07e619f4665946728d61c2402b813903562d0c60e8991042e2fc20a8c41d02a206140e981cd1852461c5a24185970e2e3c0ec892482a310740a881fb030a30a461783e518b2168c2d5906f1699061620e8271230e0614639821884e309c420e9187129509c6612930d10c21754aaf85a7184631cc61041fb970e2e3c5c683e718b2169c2d28b8918e62e2a0a8c41d03f629bc20e899714c6461c10c8c9f02a108662d585a5169105461f285d510da20340a84217878e5504057814f835a00bc0a741fb8a4a2e1c5c783d7132e2e2c1f385a50cfa557c66590fd170a218c384869f05a20dd40ad87a9068a461c58e840520820dac07b8b6d061a50ec0fd821704321bdc01183af04e2014a4a5c5d510c2412c1f2931919422d2a0a8c151166924968c38b1c883b297c20e8c6e91a7234c2d589250ba9234e5a489252abd107667b89ef1442252c686893710c2107468685a911a62982686d3c314dd340e2d38c58966b204459a4c6fa9a63d6c63786b91eaa13b4680c0e31d3131bea698c6f0fca1764430904b2632298a67cc3d70ea131be6378a631442354c5374c6f94c6292c1dd8c6e99ef0a344f74ceb8bf251fa66dc5ab18b100d6388803499ab2ff42698c48998f4c545494cc196162c143028ae68f0748cc3c14b598a062d6265dc9c50ab132d69e1828c99631b849874caf86b64c42656c5a90b4a34f46304ca987e228044fc8521058a27b242cd0530f520f2c64790750e8602b407b867510b1325e1ab8c9691b71c8446d8f58994b346c5744ca3aac22b6ca464ca183b20542637c3e707ae27bc0ed828d222616946378a68992f1c54a664c878ba205448898c778776281a639c3d718df1bf4a194c598baa4c8c4304af7a0a6133a38bc71715ee3502446cf7116d6444a0a8c5ab02a10d561f083bf0b520d544bc472f8dda1cbc445888d1092414ca314c5387de4b9a3fccc9b0ff2435a093c5c1024d09fe1e0934304fd310633f80b528a64cca39fc5af0a6d09fe39f827e846b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x218c1f9905321fa332c6f9932d0c762b6c58b83c90d3a1d0419686770c221b4c3b884f1243a03bc2aa92b10fcd00ae026802b01f20b7401a88d70baa2184431904f2096414ca3594671a0a04e40688709021e33040ef908728be19440c180f90cfa02020efc3f31119043e026802b11ae03e42ea88612096413ca3594671a0a4d6c09c8709035613b432189f281f316a42d28b1481032c0457e88d515c900ae02682dd006a0f5c9e1943319f21a6437b84db0d16094c087811901f2421c1818307057a3cac78a89cb0f22325410d805f00da1b3c3658f211bce3d44040802a81f30b7401a80f903be087479081e103ea0f9466d81f9158107d65748ac3042e2c4a0efc1650e421e447798f5915fe0c6c3ca4119959e2c1c1f98282821f0f5ca1982dd006a1bdc34c84db0d16094c026810f210e0c0c0ef83d728661b8408c81f507ce0b7401a86f70d32136c345825313960bdc2d2863715f90bde22e8df30f12332a0fac6371599077e1fc8af113c504669e189f4821f154c1eb943305ba00d437b869909b61a2c12993c3009a27d407c89e7116e035c4fd40f985ba00d455c88db0cfa21a43a98acd0e120d2c1fc81f4809b01342bb85cf0e764ffa026c10f08aa50c416e803501f20db408c83d51a7a421c07b8957027201342d282f703be305ca1983030df6304a0efc36d07e6077a17bc36d08aa0fcc0ef8c008233043c2bb85cf009a04643098f5a823316941b6893d07e6077c59e40f9821e15dc16e803501f206841ea8d3d210e04642d294fb1892317439a94330d322bc41fc82d10dee0c0c4f1859c8233421c08c935507e60b7401a8df3265a332c09c80d10e12517c0118a8103070fe410d899881f315dc07c8c73153103e608783f30aee0b7401a841d13b21a4c2ea8df321fa332c43181390d3e1c243d4868b154e248c07c4135843a2662087c10f0aee5584513410f8aee043c84380f71a7a0f5416e8035026a16943a18ba916fe50cc1b683bb0dc20c0c17b84e30c6e201c5cf87990ef20fe40c14135821e15dc16e80350baa19f4432886d0f321de4406895d175a04d45c1495d87aa50cc84382f706061b8467c811901ee34f49aa8ced139625741fc931f03060afc365815f13c22dc24aecb9b0e8e2dea087c577021e31cc5d681af12b9043e46d85d510c61ea4087895d87ce444c4ae8aee956b189c15e41d981ee16020cfc28d004e067c0ec4aa799aa2d4a100c7910e42080457f49e5851a23242ea828d10c2218c82587a913ca4c2c01381d9194a2b0a4f2cad11572346c56449e38e3643da48dd1b512364fb234cc5ed0bde1a624f0c1630436017c9fc4065a25a01924bcc9791465272e2e48ced001d26863c882bc93231e0c9fc4925a36a089448dc6570ae123262d585a7157d223ea3d88628f8349743e0482988e63ff23e9ce371bbe155c70f47c180920c423cacac30ea62c1a3c8c5530d4d1a0678185571fe9191603080928c2731cc3b245c789da3a622c0c3c70b5606b22bfcfe90aae3bfa2bbc2dd058200d2298cc8f2a822972291c5230ad9130e3c88212886f184c33584370d01075e082821903ae00d2256c651036d075e2e781d71ae510c6499827683af10c40eb94d31a7a12b41f789fb1402194c07b920f195112b656c8ad30e860fc497485150ca61bac45688b301ee20fc829884523f614c489091050b9212cc56844318b9e35cc0eb94d30ebe51cc1fa8580871f0524a7c4371a61620c45a788b3095a4b2a139cacf15a604cc56c41d783a2534c14693c3058a0b1c50f8c79146628741e48d3d0e220dbc9438a2c806b0e3c0eb8105043210c41b882d107ea154c2e38035278e21842bb857f04e6130c2ea4035806a2b622e3c37107ea508a261c5a90b562b1a218c10503ae0e3c21888610b02130c655888e898732ac56c4431a09e412c26184308b03154c3af816522363c3a2bfc9e30ba915deaaf85d50b522c52261d0ed13e505fe0bf8dde87d30f3460f438f820a075c1c7821884e742bc139438fa8620a349e1838f1a7a06bc104427386e20b441e681a1228a04bc8ac94570176486c01882411236191413985f7233d0e3e1698a2c86ab2184825843083af086408281d706aa0e3c2bb85531aa6130c1f48ca2898715dc2618c730b56169c0cf88c9157d15de26185a513f5130e1f18c5887d316ac69e8ac6871f0f8c62c85ab0b4a171c55c43558432075c567810507de0a0c58585a915c10a0e0fc8b0518e6340c58141f98b4a31620ebc10504320e3c26183e303f2075c66685a9209e200c66c907313060a0c69e82c307d10a0e161828283f30e3c26183e303f234f40d785d510da20348398577291e0b0c5ba41f9871e130c1f1828d0e861754431886d0f5220fc40690730aee410c0fc948f177107e61e98cfb16562c641aa81f9164115de1c784c319b20f8c57944c3944e075c65689da871f0a341eb94330dfa0e3c1f184c3208615fc0a181d70aee26822bfc38f07c6134e46d8c5889870a341eb94330dfa0e3c1f184c3051a0f5ca1986fd071e134c46d892489a70a341eb94330dfa0e3c34994fd06da3caa1c7c38f07de130e66687bb11664fda1c7cba905a71694104428387de333482788611006075caaf85a929f6336460b419fa7922bea087cb7d1752134c5914105857a053c10c838f05a622ec255810506fa) (ReplayFast.packedGroup 6 0x34f40a7801d05ba0b044a78150820b00740a7837d079a0b741608151020a0b1c0c78a0327ee22b4829816b255a1b843a48a2c831f013489782dd020a154c0a88a1f07921c8451288090e2a26045168129031d053e0a7801d230e28ca0a7c14f079a007416e8a3305821d7c9e1810524d603342a98721140628ac3888852829f287c00ec04d003a34f410e84af0356074c0e8814f15ce2c0c5858b05004e0f244a582258dd600920a7c04d003a08740d581211a7a074c16e8a99152629441e488090dd62a040128375097a04540a7401d843a01340e981cd07e6173c00e81ab16c60f2444b82dd044a054408293f70a42009445992f70dc21bac4228b5d0ba64a145ac42258b9e013400e81d3039a06ac5b183c9112e089445688b320a621144fe92b119ea4bdc5ae86e1250a10c2112d291261634145a984a516bd08760d58225009a34f40e882dd0b9e09040eb821d140227b44fd890913e508761fb821d0de1090616e82c1020a05441f7921104e233c4120427186fa0b1c25e4241949e2a342908a84844b013463c83cd035601340e682dd06fa0b040a8810507de067450d8a0725d20f2413288ad0732009416586e10dd625ca10bc1490e2d06ae0d5804d03a607440ce8217095e4b648c38d3d01ee2c0c0138b0512960fcc1b8421783564afc02641ab83560b740fcc2c103ad06ae0fc837d009a461c1eb81cd261622bc85c81ab13be28520d5c55326ee37ec09c8a0d035621e41688657233e1c74185887d0be2090496b41f985ba0b04082404d83f209c40268225035e085a026c02b03f2334402685a70b5607e41128c731649013616e804d044a00ac0fc80e7020a0d542ea427199a200aa112c02b03f2334413c41f985ba0134082822504e21d0c0fc427185ba00ac112827122822daa112c2dd009a041417f822502a200ac8c382d3164d0bfe015918704f3174416e8271809a09c40a842258b56085e16e804d020a07e6104815083c7226c452904f0efa078a0e2c7a90389078e0e181c5a09e06740e281e30309051e1f28bca822b0f541bf81150062486a08ac37f07aa0b4430b81f5281a4f5401140ed8cce450a026c2bf0099035e1f28668816702440cb40af830a51aa040c5d510c606741e5867b065a1d12026c02b009a02bc39a83d7016602044cb89a0810300ac057918705821744015804d015e1cd41eb80b302da04542ea886d101a02042a980ed01ae204450740d78aa600ac0b6867d15022a1c47280d681db29445038a5711a2035a040c5d10baa21b44068861209e03b404090ed10222a0208ac5d100560134057873507ae02cca8d4081857a0c2404088852abe2cf2040c86110da413c40690ed01020dac54040b385a20dd411240af822a02bc1608d3d033d02be08a804d05ba00ac0b685d103f214a409482170baa218c3d48279079a0df4a2a82d105fe246452e8a1b151a14c42c083eb015e02cc6f9932d028e0e543c942ff85ba00ac09483cd06fa515416885d10baa218c829852902da0bfcaa186e126a10bfe2e88a07149e23441f5874484f317442ea886320a61ea429482dd005605b45078a9911d603bc83287450dc20fac42c83751501085e01585d11466280c50f8a2708660df4515912320a62164370816a83f3174408a804d0056067c1e6837d12f227142ea886310da1ea40fc8a5d0b0203dca2a82d10ff507e64e285d10f5214c40569053033a0f2c67f907527660b2c16880f70cea085c18382ff04f224ec3ff84df07d613f40fc4307a55a295a112c1df28a905ae8329543163504560b58115005645046a98cc510ea0dac112416b8056045409083d507fa01341838d3d07fa05aa183c34b1f2a0b44a2a41159ee2174443a890514390136015804d06fa04541878997230e0c1c4ec83750cfa2a02183c30700560c3c8c383e5190d0c1e0158115061e265c8c3804d06fa0d2c183430f805601341be89a4822b013408a802b230e0df415e8375069613dc184c3070612276420a430987ca0c242038405101623b45aa430791b61754436880d080e289a08ac02b009a0df41ba834b057a04541838d3d061e0c6c4ed84158baa218482794e886373dc41f28775085e10140a48b56861f06bc2ea886d101a4f145134309a7b643b2183c2bd132a0c1c2ea886110c621b48279053101a43b49e28c49189a18145fe43078e861754431886d20a620349e28bad175250dc5be4283808a4bd2112c3bb178505ae40b8406822b260c15e85d510c221b4827880d080e2f548768b70809b00ac2e7819703320454092804d1eb6087439a83d703be05ac0ac8991044a17b432692d723010136015819920c60a0c39a83d703be013217bd1b5044a193424e42838b9e3d6c10ec2c10ec9085e69387cd061d077e168940d03ea0bca0b5c16b03be01ac3c1404d94860134aaf41f9886a2a1a0fac1a50611077e8c093f900d605ac112800b2471067e2118a9882330c148f2410f811a065207ccbc1154903be20a8a9081032efc5de88e3165901364308035a0964a4451d402b80560b7415d8034805700ac0268d3d13c90136015828d05ba00d4013804d0aee04640408b0d07ce03bc07c8af121fa332c99693cb1be503e6013819f0b4e175466588610e22412c49440ef804e234c4bb8c5881032794015c5cf005631cc2bb93fe809b03e446b819d0baa)) (q (ReplayFast.packedGroup 6 0x288c07e8a7684ff28cc0e68a1a83e707cc51141fba4f248840cc41f3839a282a0cfc1cd111e1752040c3f30101049e0e6866e820b1bac28a8dbf167103f62d380b51201034e0ce81fa819f0d4c31f4015824e005452840178dde169c9b38bf5167d005600a85a7002e034c0918105024e289c2ea886110c6412c4129053082226ac056930b057a369c21380ce802b005400b80d3003a049c082933104fd034e0938105033e0a8c09380152856041400b801d008613ec5138a7315261754431883f01fa23ac430904f07e643f4a35946719961c3c02b870b0d42034c0f9842b1ef10bae15f8bda81fb1bbc28c80fd1b650a8e00a8127152109fea738c33104e316a082c127020a2a6400a881b1521041600a8127002e059c85685cb07ba484c053933125b203dc548801d020a129c27d81a1152603dc056821104ee1cd42d385d310c2218c825882d0fd6209441f827f14e623ac37793590a6a28f42be85130a2e024433384c10b42126c2b384f50cf249f213fcb910dde1fac412883f26b214d45b8857d0122199c260849f0cea1b3c864410595262a442d382bd14e631b441f810484fb1bbc1b2865f0e3e4d62138c6ef06a61fe20bec47b047621fa093c27d02fa074c138812703f109f6093801514a907e600e8a4c82fb287c093c12703a605f400e81f904e313141f281d3295507e60e984c507ca074c66c816b04320afc51c4127824e05f400e83951445049e0be8127003a173c511836104e228cc87a867f097e1bb444d88a11442412c3f6827d04fe20cc512947d03f109fe0ad895a84fb09fca6d4271803a288c0be85a7024e005c99892d9215a28b407b80ad042209dc13e809104e228940ad906684fb007451183e7077628740f8835d080220143eb87eb05d609f213fc1f104fd08462d3850508520a8c0dfc825107e2fa20bec127002a005c1088a2b03a60f940df918b0dc205f45554211824e0eec00a8017003a0c2c0e983e5037e048c8c58da713561bd402280cb1366029c0528a7706c252ac401909111f21a7c22b8211075e19ca0dfc30b002a541c00e81bf077630fc1d8c5a510e90c2e00a8a2a837f0eec1f281d31a31049e00a801d057a049c0df830b133e165c0a68a76861706fc00a8a2b0b4e241a0dfc017002a074c9988a2b07ce14845194127857a005400e9507120e074c511894d145900560938a51024e005400b801d144e29cc0df8a990b520c2c1aac89b114a2114194c3550bad0c2e54c85a91372550c370918b0f2e0af20dfc1bf2abe2a4c24089a9151d06fe1ee94330dc2289c1f9886110c6413c82587eb28ce51ac682935b25d24a4406881390e121a7c15e8a81138642540fc83f9043628f48569359069a030407b832901e9051e1bd8214824f051c50f801d149a04b400b83b1024600542e481a10616297439a83dd135602ec0a6929321520d8415e8a4f100642448b9851d02aa23e408b904f0d3e06fc093806910e220ac8868a4a861700540a38a1f079a0ec400b85a90bae120418543cd87ca007409685788763051c00a8a1f14ae0f94aaf801d130a29320a3c3b107ca0eec00a93ad028e0d542ec43b1802a005c00e8a232152202c422955f145a12041d84015802a29440e98a1e802b005400b801d07d629cc1e083f71532105420e83cd017616a40dc842304ee142c333842f01ee044c072821d01820af42138459092910be2118277012210bc15e8959032110be96188a5108a441421182770122226c42487f50b52067464d85371502139c1bd93d10f95108e2818b3e883b2a642d48a73221247d44dc8a9301ee22944228607220a087413b84fd01db109c0764415802a0fdc54c801d14e6005c2e794db082a02b420e83cd879a2a4a20eca9914e64b0c45187db11421fb437988ee882b29cc54c910923ea26e454980f711421bcc91643f7802a00741f58a73002e173c99892d9215a2a4c07b81130b4a1bbc06083f3261e0af41fb935929b60afc202c8bd14c50fde3f487f12096211468289330e124f3413b43eb802a289a1e6c4810c0e09da00ac01d03a6288c00b83cd146616a400a82bf1152288200ac1d3002e007451183cd146616a41dd85cf29b607c41ae8015015a0fac5168481145e320a1f5c3bb2586220c45183932835005688491f5145a03dc379801525850f360e985cf26624b648568a2d01ee044c2d286ef0182253431b880f057a28943848155279a09dc35589331442218c0fc87eb26b2536a10ec6f32586449c29c41538046045e0a98116802f4afc00b8a0f144e16ac46e88c0802f087400b43b1945e1a6a00bca07257e280c00e8a0b0ba2005a1cac4c52151035e1ca8218802f42a400b80d710050e560a68b4a86e31e9c3d4904f2096218c4dd85d686ab413c82589ba865b0ee446c431b95962aaa187d3c314350c2e2818a528613492c5054307aa8e282a17fc655238d0b4e1a7915084f300745268a77103629fa138c5010ba6218c3f58825178e24e2120c769168108761f38ca083f30dec54f418f8772169468c410590c6129c2e9404d92de286a00ec04d003a1694082818f1a7a06ae4fd81d11459063e0268c79020b00742d1906f0ba10076082801d29a601320a7c3b10ce50076082818f230e484469e801d193a053a0c7c04d020a4afa0b5c3bb174d053e2e989c710c5041616e81f9020a) (ReplayFast.packedGroup 6 0x1cdc19d40038102000c00a801b12860b0452540818036287a026d2e10261000e00d8003039a287a001c01b002a000c6978a068037006c0268081020a073413c883d01fa2aaa082c0030036013404080150b861d7c9b08675039a37144a182c114cd03e68b788950a3e1c02040c01b009a07342d5800301020fcc62c81cd0b560af41b881d922e50136040801b002a000c00e80f9020a34bc026823f142501362d4873b1a5e07cc0fc804d0dda2ed44508379057a1fb45d0815b01ee065c9ac80911409041600180810a1603e41e485a9099e2294422889b2096005469788c70d1e1cec00d801d065234bc0f9804d1a0a4c2c1bc83f50e120af4875815b0db20d0a07cc0f9002a000c00d8d2f0582284c45d8a0881f3000c00a8d2f061d020600d8003002a00740938081039a16ac53a80f915460d5484440f9839a1d7c9e185c326c22a6c33a8dc48103006c09380f9039a16ac0b68105039a16ac04041058eee422207cc1050036049c0e683c70b56005400e80f914fe292432f8365033e175407b88650ef21cc438485d510c2413c1f9867d18b251ac54682bd02720de42b88a6b032903e600d8127039a16ac00a8003003a0f443af93c30b861d3c37080fd0546175452080f910c9049e00a80031a5e284409385a9002a000c697801d04220774431905303f10846697860703e507e68558a0a83bb285c2eb4127802a000c6978a11020a005400181dd1a5e286c00a801d000634bc505812714090776697827f0ba20f443af93c324d6284c1438a0c824f07c41e8875f296903b60f8865f1e2d006e00a82c701da049c18d83c1002a000c69781af0036077437690ab1136228482587ed143a0d940f8935905da03dc1cb839118824ba45159173057907765198127802a0b1c00a80031a5e4f0c17c80cd0ebe0c6c2e183d1003a4cf409340ed945203b4082c2c7002903b600e8015000634bc51181dd035e28cc37690ab114222943bc810501da44ba0eec015000634bc00e83d10ebe4f0c93f80cd05f2049e72e81f11439041600a80031a5e06bc4228a2f0bad03e63bc80ec803700540018d2f1405005e006905b0045000e0018a570006007400b82110e0603e40fc86ef14ba4b0c44d904b03f200541e7801b1a0a293c3848379020a49aa07cc01d01f20774aaf812704810846001801507a21d7c16382c124d607e45258a3525aa293a0eecbfb166e0f2c0e6867a81f3073450340ed86ca538200bca1f0007005400b8003003a28b453c8035132a2ac4855889b20960f040ce83f3176a20cc68282bd150e1c240ad837907ea0d0c16082cb16e629a201ac3cf25b242b43af82c701ee02b499a926b148619d41428a86802f007400a8003145a29e450a85d1039a005c9e18ab106aa42aa00bca15039a174407c87a910c626fc2eb4003802a03b40d38211002e00d400e870304e20f0414086f32586226c452904b108a000c8829033101234149ad8709279a087440d84ed150a42dc8a48ebe8007154c1fe816d1eae07743df88090f362894001815b1e150a0600e8015006a03b413883cf0e0644d400d83cc84e31c0c5118a7f226a50dc1e490331136412c4048d0514e21c2410ec379020b1b2c61640ed8422005c01a801d0e06005408282810de64b0c44d88a520961df40768ce9009a34141bc815b0e12065c61691b70ae103b696188a50efa22843f686f30b4a280c5d9829f021a142c9ac821d01da44ba082c30b14fd034e4cf955e802f00541ca8035057a007438185a504e20fac06980e501ee47ec2e492c31142210444d8b3f0de614542d28a2b0cfe005c08286c51b990fae1e48a23226a0092138c3cf0e0628cc53f913504e20f361fb8a8d045207c41b28379294a3dca1cac035057a169400e8281061603940868bb514050c2e13f866f14350a7e501935314550a060f988d514fd00d600a801d07a21d7c9e1830b008642b416382c124d651b410f875f266a19d485680ad25b203dc1e8926b058e16941ae875f07a249ac16082c7006a29c414f867c806b1cd40d090ad0ebe2f9c05283d10fc24b6493582db076e1b8416082c707820e54132840b215a1d7c99a8675015a17ac140840d006a1f521cac01b14c10a7e51c8219053e29c21aeca23143a0a14512430b86ba0c2c1e083eb07290d7600a93c3019a1d7c17c8e86861700549e1801d06150c6e00e8a2284fb0b1c5ba4211802a0d742d2801d042209dc53a83c10dde175433d886315461fac96c80f726b20b1c51f4211802a0d7400e821108020f3489a83c1033a169413e8411063614149b3802510120fcc44d82bd0976412c0ad837907ea3414160870914ce4e8c1a144118b4a174c208886506ca1aba20ac779123909f61e785cf0b92102407b827d08220b1c88a4411967e0fde1638a48879b169453f91352a8622944228932842300541ae801d25b242b407b80ad04220b1c9e18a7704fa29021aec35d003a0f341fb83c708020fac0e6867b14fd1006511860714650fde00e8a0b0c0e286a1aec01d06ba0f362d28a11145229d41e383cc86bb00541fb801527861d7c00e85cf06160f041ae83eb0ece284c28285111fbd0fde9e1875f0c4a111a1f5c5a5079b04340cf4395803a00549e1830b0ebe0f444e6801b141a0de41638a0524fe07c41b28f7686bb280c17c8a2b021a0842185ca0b0547))) (q (q (ReplayFast.packedGroup 6 0x49ac8569335058e21bc33a80f7015a0b7401a835d143d00d60ce83cf0ebe49ac96c87e105b61cd40d090ad266a0a2c1db83df10de4f0c69782cd01fa1d6c01a40fd99e2293a013c02701fa2a64082c75d190903f6001802720862eac6318c27181206741f983dd215a50cc056930b0dc2211c45680d78fae2772013ca9926624b6407b8a93144e1e04548401d952e000e0018027003a076c0e989e88007086400140d3a4960af2001c027003a000c0e983fd0b9e2ca414f90d92086541c3928a2a803b034c013801d034e31e2069c01d004e000c0d385cf12cd00de0468196803b007416080d2803b00dc00e802701ae04140e881310b52288c51083c501fa0af495b88ad20a64b0c3a081ab0dc243ac355827681fb009c0e888551445035e2d480d7161227ba06bc13113e1034e01b94d3004d00de00182c5003a283c00190d91526410c64f82bd144e067410b8a81094e000c64f82bd21b22a4c28a904315220f642d48b3f0ba629cc4308863024241f441c9053061a02b4370943909621cf200ec01d1436007401b93c3020a0bf44f34037941e007600e8037004e28cc0e882fd140100de54c801d806e21bc9e182c10ebe00740018043020a0cec3f089ef13e227b415e86e107e20f0413288471f0e36b49fb82df22a500de01392d901ee0f742e58a27069a2a4ca6983f30b4a000c64f869519620af2013c027006e0072013c0d3004e090406b82d30e9a29ca013c0d7004e282a06bc0d3048200dc06b85ab0baa218c3d48d7f10da20344f6874713e9035e01385d1065a283a01bc2bb01ad009e06b8027057600dc0a88a2301a629cc09683b114f2558406b8027020a0aec01b815102da04240c78a7e806f00dc07e82f8806f009c08280d7024e0d7c1dc90910d3e067c0a882bb00860f74a1986930e7605b40848036833f009c093892710162114aaf8a2d01fb03f406b8027020a049c1dc835f07ca08fc068945f271a200c8258775027210941fe82bd21224c5c34f870903ae054406b85cf0eca067a0ebd2d90d16046c0eb845d11f1075e1ee8bde81fb049c013835f07724e3440588452abe0ba45438127004e0d7c1dc938d1006412c98b870921221a7c1f2823f01a21dd409c83fd02a204140b680d70b9e067c07e90ad0ec903f615f838901f9067e0b68aed1e6252441c2412781a620f454c812701ae009c08282bb02a205b4084818f87ba1a4ca1980430df21bd426d8037a5b214a42a28f151ea600dc7aa41279532009c08283dd28661b8406b82bb14a22a4c083955f10c61fac9ac82bf1479034e16080d6805706840908375243600c45f24027804e034c015830a81a7009c06b8003024e0ae419481a101a60e44a6b8711133a3162069c5cf0eca0ca400189950baa218468880d2824f009c19482f907e6063c1c88126831f265462c4027804e090416940d381ae413c82581d720ee4c2c5114027831e034c697802701a634bc9e1820881a7034c0cf4027857a4f0c013418f84e2063c19482bd13ea009c1d088cb13ed063e138834f031d09c6138832913ea27ec1dc83610b4a1e2a138c18f0483035c10cc2bb000508264f483f30799034e104834313f6034c4f44209aa0e1754430904b0412000c98589e884130ae406b41d7a6320d520d7c15d0181067e15e93c30675063e0a689f481af035c51080d7031e067c09881af140616a44f48a2326f235fa0d7c0d7031e067c09883f10ba2280c51989e91446075c6678a26833f000c3f2818f01ae067c10485ab035e2f5ca898271163d067e1f884d2831f035c0cf813113d2288c0c787e5143e4adc36a88ad144e414c0eb8c38831f035c1f8818f146616a4467418f81ae067c4f4813114460fc40c782e1143d067e06b83f10006063e3f28c590b4e410c51540d781ae063c2e88943043228244f783711afd035e06b819f061e08620cfc18f0ba20e5a0c7c0d7031e250c1e9821914de0c6c4f74127a9ae316206bc18f024e250c06b87e5000608645048d1313dd035e06b8bd72786000c0cf40d787e6154c66d80d6824f063c4a183d3024e08644f7943103ae0d9c3f28a630d3604b412084ed21210f4e10c80031a5e1f940a68a62806f00dc21b43cd820a340c4fc439787de0e5c001418f831e250c10c8a69135a29ba1cbcc590fc9063e1cb93c307e6250c10c8a69031e298a1cbc33b057a0fcca838c5885c309941f893f706ce316445688470af60b821cac7bb11664ba21c8c98900050d56a748a2683fb0f4c1ba81f503be0b4490d940d03f90d3e86c8002869b06eca694343a086000a19dc027193e000a194c7e500050c6e4de893686170c2c4f8430f907a29ba185c83d14010bf6162800285f320f451942ed85ce142c27042d3805627c2166ccf115090b2e06c8a6e8547017c0b1429f9442074c531428da03a09ec73e4281878207c41404287873a54fa140c2cd069e1eaa13fc4a109f109e633a894684e3053459140d781ae2d120cfc19f0f2d09061f28240838b0714402424186c208fe0e994d8843b0b3416941df86ea077a108c5c1088907e60b78ed083e70d9c48e41dd8eba24820ecc5af0c05006e2c8801a822b048408a41d782da32d20e6cd3d1395067e08288c882a305b4015413185ba075a093c2dd02a1042625582fc820b05b414640fd87f20d32040c5c5082d006e2c48108802b) (ReplayFast.packedGroup 6 0x3f3a093c003022601c400a82bd032e06640ad812318620822089c0710ec9028e00181490e06311c7b98f2f00ff536ca62810080e3009c00a82bd0b960f7496c90ad2662028c0388189022601fc3f04113a5b201c40c69331014618c485680ad004e0f7409394330dc20d2c00e81130432087413b4127a5b201c40c69331014618c4856802700860f742e587350342484c052801d02260e0c121821d000609dc6708be282270dec10e8277047d01c6051933125b2005415e80710fc24cd43118155030e0792038c0a3215a02b496c9383004e010c1ee8155030e01c40a4809727560a2ca3683e702d650ca038d0ad27064b640898155010a008c05380270182059c0c393310146172c39a8015057a01c40938f6926f6118a093c57129263da2038c015057a0684038887123d20d12038c0030d9e0afc0938071146105560019331014618c40138043002a0af40cb815902b6055461881d1033e14440d541d184c23da415f937b21b9067e001827723022f8a051d0ad25b24cc40cf9335234e028c0c686c7093d067e00a82bd25b2044c99890ad0146063413e8459018213ec367849e814742b405692d902264e0c0138043002a0af449f80a3050a061c048814905160f9c7b4816b82921b840cf94db0006296c0e8880502d5067e0cf840303a22012145c0031756075c7504285a15a4e0c96c8113127e029c99885cb0e6a06840cb91a504fb12743c2849a84e34cd43f083dd0b96009c00a82bd1132369c03fd37b0bfe01fc642857128da417a135c00317f230644418c148483134492f423f800630ec9478c50843300740cf83e7080620143eb87eb0432087636782168433000c6068c3b117e2f8a10bcc1b042e403423c8fe0842f11f4a8a420980061c0c42641e5a6f61c1436b84630ae1076e331848d092215c46d391b90e321c120ebc00318124a2461b41d3800622c20e8c0030fd61f5c53e8a5b117e291a0d5cc1b1f8611ec7d9419f800652b20a4c00303ca30dc1b28bdc8263000c5504127800630345d888bd185504560018a7d06c22a5a084c10917da1bb45e741098dd61bbc5e94027858a009a07ec00314da4a6c5184035800629f401a8ab681cb09ac0294027804e035e2df801503ce0af2013c2bb004d00ae1618382804f000c53e8a6d152e0ee41f1836127c9005601382c1002a4dcc06b81530056009c08481150cd900ae06b801526e60f540138267005604240a940d7a30e005601382c101ca04c407e8015024e29fc511871102664c6453c88af01ae120485c8a7114ea052494c40fd824e0414072c01501ca04c407e819f07ce2e645bc85211725067e1f28a7f14ee148452640fd824e005499892d90eba03dc45c80fc8263005453940fd94ee29d453c83e7085216b441840e5802a436407e90d901c903f65118a7714f20f9c5b440e5972230cc4818c34802b067c92580fd2496005206bc1230b7e04c200aca2703561bb4013812707f200542df930b176a22b42d987d70fd6035c09190d9221202b40988c0511de0afc5ec40d78dda4c2c4569053223219d43f587d7176a16bc1f985bf01ca035c603850d19c602b447782ea826334ec098858f18e106ae013812707f22a6400ac5bf03420f7499892ed020a1d7413680150fc21a3499a40fd95020d4c31f8a2681cb0f141ec9043081203dc0728ba901fa315a0d3c19d0e7d049e0018a7d024e067e160802682a31c441f9934c824f492c00e4027804e05449b98a5f02a24dcc01381271a5e4a5c07b81a7144629e41f78652824f049c0d3819f077e05449b9802712a629c20cfc15126e6009c5394127834e1cec0a89373004e29cc0cf83bf026629dc36d8a791472049c88441a782a24dcc0138a7f14464bb445e8a4c831f063c65c419f82a24dcc0138a7f077e067c52685b316ce4ccc05688a11156442442080f7226a41ec53c419f82a24dcc0138a7f0b7e0f6482190d9081229dc89a8a7901ee16cc3a0818fa24e07620abc003152e2aa45b38a5a82a7000c55b41518006054453641099a7a000c54b8109155d0546001802702ae05446978aaf02ae000c5188217151505460a98151021200720abc003004e054c39d81571a5e0b14163866d172e31146238bf90b5e0f240124157804e054c08083d502420c3409686e107e216bc00e92b527bd054e0018101230e2ada0a8c101025b000c69e8aae8213000c64b8a8a8203000c53e40d7980e148462b4035a5862aba013d24b020234bc0848a2d004e040401a80d68213035c08083cf0ec649ac6978027021229a46788a868203289c080812c826344240dd8123022e03040ab819100c2310a096c40514a1049e0dc80bb06f641740a941098b5e2ed2080c027208643640808c570b662ed2080c0270b5e436416e873b11fe2e7206bc0d7000628c40018d2f05ba009c39d8c47078a000c0808aae81af000c6138bab07de067401383c50dda4ba401288ad0b5e317c88490d9015a302406b884681fb16cc0124035a52e03dc0724027a496009c01a8a6f004e00d41e780fd0ec649ac0848ba50d4a087413e4109879e1d8c93582cb058a33c44eb8c0281fb000c69782dd188e211c1b282c717dd00d669783cf278642b496c875f058e21bc05680f7266a49ac33a803501fa2e145b6828516ed03f60ce8a6714d2298425085ad0efd00d696c83cf0ebe)) (q (ReplayFast.packedGroup 6 0x1c3c82787a928ce015c16c828302a6426c025879d02ae035c83a866b0dd2028409d80ff11c10a0e16c81fb03ca0a2c08a801d03ae2064401904f28ce034482583bd0eea04e4848869f176e1c245fb822f01da170c42189bb09e608747a78f45212a2fac8ca850b05050b6608a801d03ae0a2c40c88050f5207945fb822f01da3cc42948cfb06ba0dd40e840ed851607940eb82d9003a04541f283bd06aa03b408082d9022a079400e83e503ae0ef414584031006412c827876517ee4c2c848946b045e0af434f8139026a0aec14186930fbd03b60eb828b05b204540f2801d07ca0ef40768355a7620872076c1d705160b6408a81e5003a0f941de8403100a1ea4a4081fb2136054c16e880320964c2c15f82bb0d961b3c15e81d303b60a0c1d0934b01da04c216cc28503ca250c145cb2906aa07944b3821d117a076a141cb2903b6075c00e87a304310a063ae864684431d8c45c416782b61c6416c888902cd087e0a9820b843e0a2c16293c303a2076c14082c1230e0df406683cd058e08bc10e81d30416090c1ac8e5f044239ba140c1db278608641e8875f045e040414183c103ae0f3416381d303e20a040fd85c326c21d3c33a86e1267e1fbc3ed933905090a2e10f81d106ca00740eb83bd022a08bc1f0824326d5087e0f2816d07da0a2c0a983ef1ae60b0443793350fc20a0c5f392d9283200448ee82c70aa2087c0e986c11bd90fbe160824301f90fb61f6828b845e05b4145845487db1d7c0a9435585360a12090c37502410d3e9db834f06aa387a1f5c5f12add0f66675919e87a70724a1843cd843202d40eb439d873a20da1e2ca9303aa28521d8d08514350e7621080492a390e5e73b8fff09723f4a1c8d1d70bc50e36052802286e30eec306840286bb00740fd835d03ae04340804365a30e00d21aec11503ae25940fd43538be612dc1a9435b86e613921aac4711c5d0d4e7be8fa11c5237f21a7c47d10510d364b88e9c8687161c918433b86da0cb65b88943178906f61b681bc865326643a5431186220b441c3432387364f4a187c30f131a185465f41f99f6a3efc25a8e6c82df05bc0fc8de702e23bca0f5c5af03d50c6e3148866861f2634187847908d63882187ce1508e63f52186c3bf0db50c2e19b8abc85fb1c441b58bb685f3162444f42f1936a4632177c36b03e50bae09c836b0ee90b3e16792e885b7145447a41f387ce4f620bec9c9057904fe1b382da820f0fe448a402d820e1bbc1af81cf07ca0ee4854880f0f6e201440387bd0f4a1c3c09f87eb0ef200b417881f30c3205f2170c3bf0ee90b7e2de887684ab01148ff410382060952169c35b05a5078e2db85290b1e152c0f1931a85b71c4439742d38e260fb43758caf250e0e3444542cf909e4dda166c1df24350ae64a2859123110a7e28a9437217615620bfc17f1df10a2e00e81cf03a10a0e141828585820872141c1010506076c0f28ce7045d0a0e080822f03ca009c0e88243064509f68218d7284d715041674115803a04541ab822e822b09ac0e881150696048400e836b03a62ca40f281ed04e3250c10e4121802a04845d082bc84d70db400e40af915a22cc95e87a920a61eec95680ae84af124401f844c84a30924322413587f21c6c09a40e9a17222bc6a04003800603a2121c003194d08fe0018910845f000c545421d800629b210cc00315510826001850683f7000c55741e5800628c20edc00314b5075e0018a1883a7000c52341d1800627fa0e2c00318d506ee0018c6683730fcc35688ad0f6a34140e1870911f906ae09486fd0a95067e7b7816b9f8608bc7c941678e061b7a0abc3e70ae9055606493c0829316fc8378034824f17344e941238e6e1ce402941138b7e3a8a07cc1cb07ce066c2db94af209e412ca3594671a0a4d6c2aa84f1107103d63488f5881af072c1f285b7077a24b43ba81c5100503062db82ee810316c41b080808147072c0a640818396275203fc07f172a1bac5cc407f8dda2c4201ac0d7006901c661686e110ba34d48124035804e005415e8071006a03d4040807f2316369c672849118fa0944060407f8006095c3818c471f223d84051825f00fd028e12b825d014503d600a82bd25b242b42999331030e03d43f081db04e103d629986bd1a62076c0f2403580e2005415e80f5022603e4001865d14fa045401a8aaf082a2282089c071002a0af40898123033206440ad86670705044e00180f5188e1c0c0408071004e3d84333814924e6536c7c881d303ae0f9413581f1020103d6038841f01031b2c038c015057a01c409380810226062c0c681670b8a462c28e81bb2212369c54a839d0c5245a422580f51ab215c2089c081002a0af40aa80f98246462c8848da7050606e40c891f501762562040c12700e2009c00a82bd0226048c8848da7087e020407c80ad02ae122412841578322056c1c182bf00062adc0ab8a6c8227000c0898071004e1c0c6238155012248847c8807f1ec105560018071188e1c0c0898015057a049c01390390006311c381834b02aa39147b0815b06f6064493c8add29b505560018a7d152e2adc5578ba31105049e00a82bd024e05540b380c18b8a048c28e9109152a26cc4a0819302b203020b3c003022601c43818c47206505560018015057a009c093809103f6052408980710146048c0408ba1194e) (q (ReplayFast.packedGroup 6 0x76437585af0716210497142178bd24632037c65900de173486941fb86da237a0f8c36d1521079607f81db944e072450741bd807e06f20bfc19902d2000a0b9c24f02e605fa08ec1910239074e78481751c6507465598e26839b085c24f801a82e705cc0bc8dda838b12dc7d841bd958a0c6c22541bb8b7a0072018c03121d249542638de2835f114c00d415fa6f6467c77441578ae6054e4e9801c8297143400e412d948629240998a3c824304841b7836b06b22be2090c1bd15bd046e1eb875d0ea101de03b801a822b12741a7801a820301b490340f387ce010a069c1f91cce12cc73440af89320c3c00d404daa56006a01ac42900350076026803501a602bc00e83e703a20454026804b006a079468580f31a7a4f7407b81fb210a1edc0a9813902020fe41384101809642b4057801d07ce045401a804d05a20f540d083b7014a0404370830317c24d32080c04b0b9600d41ea94152866484a079c0af022a007401a804b03ca342c1f28d3d25b207ec842815281a7048402540af858a055c142404d81a6012c01a812d009a054c1179291115a414c962943703a202bc0ed40d3809a054c11780350096007494888ad1a7a414c65c81fa806b00d40af82bb0439010e388934c806b052c00e810101a603cc0a5801d0202012c01a81d106be0ee41f381bb035e342c20188032096413c02183dd0b961cd40ed81a103ca34149ad82e928ce51ac384869f045e034409c94910236074c13681f124d23c4a079c14b003a0404025803503a20d7c1dc83e7037606bc6858403100a1f5c401904b209e0f7439a81db03420794682935b05d2519c3b5949d215a4b64384869f045e034407980ad07f252441db81d304c62aea0d7c14b0096007401a81d10202054c0d781fb1a1633720d7c14b003a0f9c080804b006a07441af83b9035e04e40e284031006413ca3581e4838b012c0a580351a1506be0a5804b006a342c0258153029600741f381db020200d40e8835f06e2086408dc14b003a0404025803503a20d7c1dc83e70806200c82593170e12424434f904f037607941749467045e0344486945f1002046c0d741bb83b608740a5801d0202012c01a81d106be1d820afc14b003a0f8c080804b006a07441af83b903ca342c9d8414b858208740a5815783b6099419081e482970b0410e804b03ca0404057886f02a6052c85585b3043209f44a1414b85822b5c10e4131a16a00d207cd4e3041d006e13b801b058229944a18a288037006c54740b19a2e0e4c3d6401b8036087c1f382772aad006e384821f03760f9c13b813114a628a445e819d14ca006c50885b7295e03e4058904f20960af4541946728d61d642e680d109e204e434f909510724654a63401b826209dc10f8a290376294c0a58a9b038a29d49b989f7003606ec607821f05d22a0c9aa813126e634f40e68ced02ae057c0c141c58376087c00d8c0f04ee04c41fe82dd006a27dc66e81c51539087e00d8aa283af0dcc3d941c587ce23a4401904b06be109468281c50ee906ee13a82771452087c4a18a64803704c400d83bb25da294a00dc1310eba09242de83e704ee006c1eb885b05be432437b83af153628a454e84a1033a075c4a185ad169e2a0c53282bd03da04d41758a3e803704c4976824907fa04c40dd8149000629d454d8a29005a006c54e41bba73629d450883e704ee0d8485489612a7206ec4014249826216f43ae8cf90a1a4cac13b82bd029a29d2122c7110579075e13b813107fa11545fb81d70005090e44d92ac847f1b3c383420fa066409c3939034803704c4255827700362a0c38993c91a0a0af445985cd0a3a1eeca358139130e15b4556865523720e7200dc2770262006c1058803041e09dc10588030f4e294c53a8a8f278a28fc1ad80f7025e0ffc508421f8576294a107d0a9151d082e1f9904f209651ac3ab930b038b04e40e2401b826209dc00d87b528d604e445683f326161d5c0e2c8930579006e09884ab04ee1ea468d8a1120a64ccc00d904f1006077413a81c50b8a06841f982771a7a30f48548c55079e49c494b8d2f242603dc00180a706ce52e463485cd0a3a25aa00dc01b20a64ccc551401b84ee1ea468d8a11095604c41ee873504ee51ac09c85c503424cc40018601221e0af454185cd0a3a261c38d85a10eba006a0ebc149142106ee0dd904b142216c463293170e220af42e6851d0ade2eba0abc36d077e220415e414b87ca052a08fc54f145504760b7800281db16442f14099813203b4125833300d609148e682f7069e04c42e68343067903fe0e781d5140503f62259567089103b6124818b0136062c8f3824b1316094206bc703157902662a1824b01ae127404c8333189e1c84809900509d63b0415984e9205d035e199818b049251dc107409984960ccc234834f0492026205cc0930136018c24a40af8096047c013801520fa0af405c89590c39012e11f81d703ca0a2c025822f01ae0b7407685b70796090c9488455015d03b6025821e81af012c0eb822f020201349708152809b1cec105404b81fa154c02580ed051607940eb823f01ae0404026815301fe076c1e8810106ee04740e940ff858a012a07ec04b05160af43888285053603f206bc04b01da0fa202bc711176d012e0eb801d077a07941f28115051608fc40c8bb721221dd440188050e16) (ReplayFast.packedGroup 6 0x3d1a0d2c3eb0bce0dd4226875d07b2470a0afc3eb0895057601f80fc82ab06bc79f40579e7e0acc79b400d801a015c8a6800d000a0d3c1a581550e121c841f5837523fa0af47a88307050a007a0aac005031603d415e4057801a00740c58057029b4a3405bc587136a4a0c31e40578d9e0d62006c005069e00740c6834b001a0af445c875d016e05542fd834b00ae2d5c0a6837516a105561df8332816f22e43ae82bd02da283c54c930912fe0f2c1f98a930b72078c42b400d831a062c00e8087001a1734002834f069625548bb8587136a1c2405b8a0f142a208c50d40b7976e2a4c54c856f0485007e5db8a3c800b0d3c00e818b031a007c0438005016e003450a8a03021b283c2e6895522ee26d450d87090cb6341205bc2bd069e001400f81e9003a0634466850f0942179c05b875d143502de1a18a0f14060efc2d981a7004a28543708b64801b16e404f937c800b001415e80b7144e0ef419e4005803e021c00e818b031a027c00285b926f9001600e834f03d2001406680b725da08bc0068375144e28941f081eb143900361a7822f003a007c05b81e9000a03340568a230706464c00687b1114e26c205bc1cb069e0014056801f003a062c05b822f021a0af42f28a7306ea0e2a086c50f231a0bc42de870901f5027e2e692290912027a05bc01f010e07a41a7801d031a16e405b82bd231e123c9be40b78b7202dc2dc81cb119a16d49148343021a05742a58a7307961bf454c4005869e07a446685b5003e021c046801d03160634002922909120d0c31e82bd02aa072c0868a7306ea057c0ae81ab07962a620afc21f057a113c391838e821b072c46685b507860574207822f021a0eb20aec5e7068616e42a586e1004a1d7454c4155831600741a781e9119a007c0438005245212240c683430c7a0af451385e7033612843ae8a3307ce0c9498c822f115a16e498e4005869e007c00e818d000a08bc2dc80b78a92163c42b4005800a0d3c0f488cd0b6a066c00f801d03160fcc05b8375043e1c4c07d8155057a1c841c741558b7a17348c6848b0eae15b425092a081f70fcc0e590a1153102de00281cb14e604341a781550a5207a4466801f003a06341c186ef016e0af4388815f1dcd02de0e58a730dde0434294818d0b9a03ec05a84b914a202dc006c08d010e06340ae8237001a06940c587350b7a0f6c8c69167091615c207dc1cb14e60434726400582aa063400280fb1c9a0d3c0f488cd003e00740c684b9023e288c513852907061bbc4a682bd0b9a4bb405bc70302ce3bb405b8eee81f700141a781e9003a06341ba8a251c9a047c29492ed254626c2002c8c5143a0d3c0f488cd085a03ec08681a914460dd451280050aa61c543908e84800b0dd40c58e4f003e021c0b682bd0a4a249400680051cc5027e1a1856c800b027c106800482ab06341c9401f83d20d3c0c6801f00c6025c01f803902aa23341e68155003e018c04b8039069e00740c685b9152a1474443823106c1055600f8063012e00740aa85b9152a14748a6415583d20d3c0c583911405007e0f4834f031a0d540aa801f013a0e8436683ae879b08bc01a8edb035239ca1d7c3af076e0f064668035045f08bc51643b79dba06a473a43af9fc21d9c50a43a1869e08c21c9d27b1ce50e4604e88cd045e00d477f908b16c108c61188285140a0dde0e58a3c84630a1450e401f86aa07a41a7801d031606341a585b9003e08c42a4854d057a163c37085e30d920ddc1c882850eba2dd49a78b188723055477187331cfe222c0d4904b26322c8a1bbc34b02a1007e00e85b906aa07a40c6803f00fa163c00f4365835e3ff21aac1e9003a06341a1835506c700fc03e844886ab00741a1818d240a00742f3875d031600741a781e9068618f41b28363057a538c381837521ce0ddc1a1863d06aa0af21b2c2bd06ca0dd41c8872106ab0d54466803514590e4615e838b8e420dde1c7821e86e30dc40e58f6686e308bc3758a1a86cb179c3ae913486c7400c808829b1fcd01f62dc807c86b317341a1895105e10c86388832081db162407641e9803a0d640f443619dc60d7e0d48e7e83d707ac5194359803a063401c8359144e28741ae82bd06be14241278a2d129a04cc511811b14650d7e9d5914d035e0a148038ffd0d661b241718ff486bb323400e4359803a0d6464682bc86b300741a78039031606341a5855306ba45340d7835903823c021aec19d010e14241279149045e14540a88711261622bc85c855d03823a3c75a852d19750d669d5914d035e3aca1aac57f1fa50d3e0a4801c867b0d2c99343338e2207ca190c1af20090c6e2348660841311a4104401b8906006a03ac07500350c3e23d801a85ef13fc00d42eb88f2006a16fc477003501ce039801a85b711d400d42d988e6006a167c47100350b36237801a856711b400d429b88d6006a145c47d00350a1632f801a843b08747fe41d383a63d52141c3e705b509b61ba82cc84cf099c13641319f8e04c213ec3d5095909de1f382ce84eb05b41b141ab8b8606aa138c1bb0d09046e08d801c84af187c12b426385be00720c2c3cb030909468a6908f0399093e1a188948497187c60841d183a23ef2124c8890a3a2912117ca1503962a4a10fca810396283210ecf050aae409207ac0f51de508662e68390837f16b40df41d98ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac51943ef803a4dcc0018a1d145634f451684fd07aa49bc056811301ee0e0c00dc07700350d061c48340859b0b3480343ed9fb2389c1668ff487d317744b543e389da330a1edcc110a7a0f4e2f682650022417a188c31107110f466c4828b1b390f3e2198a98879b0f9468343c9a4962bd499343c3878638c21e3c4670a860d021e1c2d91ffd0ebe95d919d24da42521d6c1db264d0e8689b804e873340847ff82db1c610e4636581cc86c738c4185cfe3061e4082135c2eb1fc507e6365811482ff07343fb817e838b0db43b740d383f2071406942658bde110c25441db877a31da09fd0270516405207fcfeb202a0bac71c404b8222012c2dd80b7000604fc07f85b903b61dcc223876d013a540c314830b02dd076e02581db0bba04442dd80b7000604fc07f8f5a83b7012c09f85e7022216ec05b800301fe099209fc04b0b7602dc0018111027e0e440ed413f809616ec05b80030b7204440dd826b07223d6c2ee8f3719a6497ca818f5306960dcc09f8f47096e3942135c04b06c609aa1c8c04b06c71d8c1f4426b809616ec05b80030b7204440dd836304d6315c98a8c5a84d7012c2dc8035152509963658264816f012c0ad8375016e065a132cf5b0bba069c7a8419b806a3faa07dc0fb045d012e088804a81d716142c380ea822316fc00e40eba29615aa017ccd904ca20141e5819b0f52414c1cc9075191e4194956802f01d60444371826a871f37bc496438b89d213ac75643838a1e0072072c59901c90df63409012827f315c5ec8c5b16b60f2c09f436396ba00d45ad43619d5e3acc1598eb886ab39cc1598e76867b538c038432f9eb23cac3958f50864b005415e4285814e0a12183c6dd0e390b1681282b31fd10b060d5804911ed0a8602280ae850b1324254427f8b9a378a121c5ed08c508de0488004844b001c226421f865e46ba0f4c3fd1426052400181cf1455078e1058802837f3be47dc85571f9106f678681751c6d046e08d81e303620b140de80d90d4a06fc35280d907e60bdc95c41bd8362078c1608a6705ee06f416082c51496078c533867f058e28dc0d8801d0ec607a436386cd050a40da0f4c1bd05820b1452581e314ce19fc00e876303d21b0480f41e985820b1c51b81b1003a1d8c0f441bd8582078c0d8801d0ec60b1c0de8a3714ce29bc17b8d230d821b1c0f4c285203506f608d83f303c606c416282c1037a2aac52e8c8903d106f6160811b01c6078c0d8801d07a2348c35886c10d8e03643528ec31d6e0b7c1458eb1037a375a08dc1e30362007416282c1058e046c5108a1d145628cc17b86a51a461ac436086c7050a40620f4c6a505ee09fa08dc11b144106fe20c8a54823700745158a1f0b6619fc17b84a10792099408d8a0324e202b4410411b8cfe16cc08d87dd037d078e00e876326ad07762d78224817302e40e641c984ca314c15087b882e705cc64081cc8363088400e4103945a28cc5158a030206287a0d2c5e70039057e693920300f61fca00dc285003505762df8015251a0af209fc0770f41046e1e3935e8183057c00e8a270b9a0af408d81a5141e0304549930919ae2a62060c11b034a283c00e8a2707e6173415e815d15324c2c45688b320a61eec41780c113e9046e0af801d0a1a31d400e85cd057a289c0d889f5028602b408d8a93153204fca188a73039234f450741b1815a046c549801d0b9a0af451381dd02bb00740af850d18e9046e0af801d0b9a0af4513815d13ea005450793090bca2a6408d8a7282bf057c0d841bf816a19fc26041b1952200742e682bd0942289c1f9819d03620c9454941b1834a283c00e85cd057a289c0d889f5037e077654c930b213e03020dfc01d034a283c2e682bd0e224bb43ae8a51016a22e40d78e7727ea3a120d8c01d144e17341e982bc834b007451385cd057a00544fa814302ba2a4c8a28a73027e42b454c415f834a057c54941a5803a2a442508a2707e606742e683250579057e00e85cd057a289c0af801513ea050c69e8a73027e077454c415f815a2a4400e85cd057a289c2c78a0f019a16d49768a9926160f2c45680250f521b840d880f716c9057600e85cd057a1c445138143126241e2060c01d0b9a0af42c78015141e419484486e114e604a45b2401b806a006c0df881c800b00740028221001b00141be818d003a062c3b185e70a1a053400685e31a5a163c1b192050d7e1d8c2f3870301810036002801d0ec6179c1be85bd0b721c0c00680c18d9a1d8c107400d8316001400e8763029a34b2002c01d031a078c00680050b9a34ec0ae400583c6003401f809700c6001400e818b031a0af407a815f1a7614342c781a503d100360c6801d000a078c10f80c10019087e2dc92050b1e0d0c28e85e3229a1b240d540c19afa1d742e685e7229a1b340d5400d83c60034002834f003a062c0c680c106ea087c0f381e8843f06341a78005001a03041ba81e3003a062c05b81e9857a453439080f483c70034002834f003a062c0c688b90a1e1d741a181e3240a03041ba81e90a5e512c7ac82f104890306381852f164e2ea45dc8b9507ce03020f1c01d0a1e0d0c45c875d010e0234006800503160634244809f057a03d41f587210bd20dd448b8b6503c507a65938ba903d22e7a106c9b5251907a640b88e283c701fc7ab41ab80ae3d420d3cf3705be) (ReplayFast.packedGroup 6 0xc9e1a1801c85f30be400e411382260072191c8b900390416082801c85e7215c00e42ef92aa007216bc64100390b5669d801c84f335f400e4271930e0072134ccfd003909963e1801c84a7335c00e423f99920072110d51d0039087eaa6801c841b33bc00e4209a5da00720ffd26f003907d6455801c83e3463c00e41ef8bd200720f6c707003907ae867801c83d3173400e41e78b7200720f1c5090039076e2f1801c8387178400e41bf8bbe00720d6c5db003906162dd801c83071c441f740f18bda1132020c0f1043e01041c64181a26a263a0bdcf5302f638c20bcc07f12da23fa0bbc063240d059e15e81650e4206fa0a6c711168e3bf2085ca3d143a109451c404d89360132059c0b3021505263d7801c826b31ec63f8c908233001c8ff410f835e0af2085c1771bbd03ae0a28143174a07645cf40e5830e503a069c06921c502de38881bc8167060479581791de5027e0ce802d1a362cea01bc02f02b60e0c178401782b600bc1c1875d0d7200dc11080b30bfa0d1438d87190e120e9c0938955032e2e8417c80e30b16168c043809f059216640728017051e0a24a51862f026e1b8408c83df016e2964196911d149102de1c185fd044208bc0238a1d03d6289a023c221070617f411780fb0219005e017815b032e021c5d083450e361c642cc8269002e0bcc16b804706460cfa023c7650b9a059c059802f02b6312c05b8047021d02de917802f070617f497281ff290e038c14784df10d63aac01683ff01a63e0c50e40b382b602cc017c0b70d9e00ba05bc15102b6042c00e815d251a08340c8819701d602dc38d94cb20bd042e0ad814d0039039e7f390030566408a017c1a502b600bc073819701d6041e8c6801c81cf056c1ac801c805f056c0178a6b019f0dec002402f82b64654067834506f2310c4da82f103220e4401787652866244a067c05b02b61c6c2b2856120be004400386cb039a012c0c880cf064e135c06acce30039033e3b6844b04ca14f200fca1d003e2812025c3d1191500be00e85cd0096033c11f801d005e1c0a067c01d0eba012e00e934500960dd40c287028097204c0ad814c805f012c0f3402d83b628ac0838a13077a033c1fe802d14ee00740178aab07ae2fdc54280d5069607c41b580031482039c0f68aa514ce16c4a1681ad01ee1d74976921b219629540f7827881ab041c5098a2b005a29dc5fb8a85077a033c1f288fb003a07cc199938d071e1c2415e8803100a413c825820b0f522a942d89411133654e4001810b01421c3406a8a66805f041c50980cf14560f941fe802d14ee2fdc0a48a8503e20dac52081ed03ae299c0178a54820f00b453b801d26e6000c0678a2b06da0524555810710064e341dd81c2820f00b453b801d26e6000c1b6814915561cd451580cf08aa2a141689431057a0f540d0904f209651aca33931726b604e406887090d3e0b540f181f517ca060c1378135020e194412993d704e1078e51580cf209e1014a334149819e28ac1f2801d210a355c0f18aa4819f0ff40168a771456007446681cf26e6000a016ca2b003a046c548802d039607a2016c11b152228ac00e802d019e2a92016c11b003a0824509814900062a440168a2a841328ac08d8a91041202045524209803a28ac08d80cf1521076e08d8a9083874bb452a41b98c66082441a831a833b007400a82bd023629440ce81c313da052450381db0372295c00e83ad143e2fdc0408a4f149a0bbc525875d14ba342495842ef943e07b43868a350e120bba0dcc11b14a200740e189ed0292281c1d6819d003a1d7400a82bd0236070c4f6801d0292281c52e81b9143d070e08d8a510386046c52883e706da007450f83b914ba42146ab81e314ad0ee60ce83678eba00720cec015057a00740ce934514ad067608d8a51033a2974a67801d06ce27b40a48a0707ce48941d6c1cb143d0d9e95888a7101a0db41f384030387073c50f419d802a0af400e81858b7a4a320a8d3450039033e0f190a880ab1d8c00e4015802a046c5284015943e4c6445987bb115a1ea402a8a5d02660f9c388801507fa234400e891f13da052450385b70396070c0c292bc80ab005452683fd003a01545279319115a22cc3dd8a1f033a501c4f6814901ce281c52b81cb0a2a0a0c2d8940b09de1ff202ac357075a005452683fd003a052469e89ed2626295a00ac055002a27b202ac3b91a52287a00ac01514a200740a4840a802b01544f68015140e033c52e897f143d033e02a89ed003a4d8c52780cf143d01561b3805502a2287a02ac01d0dc21bb402a8a5c8817281c0518a1e8813036453040b59556286c05a8a5c81df270c8d180ee880b0364533440183ca000a1ffc0d91412072c53143f787e612843ec4027a6e6009a1fac1af200d05de0bb8e0a87df0f9c8239316859b3fac1668e3884c71f0422741bd837a3d62113c223044d02b623f804c803700749b9800304c6073c69e8a93147a0304548801d07aa49bc056811301ee4dcc00185bf07de2a648ba80c109fa45dc00d43ef9a7a2a4c00e9373000628f41b78a9104c61bac1fa83830b7e46341f782bc87eb007408993730006026c4db8077006a38241818e1887df1bac0a84263803a044c07b8d3d26e6000c2df8a1d145a289c1f7918d057a098c1b4c18f1465098e1b483e700861b843ae826287e3)) (q (ReplayFast.packedGroup 6 0x13a039c03100a2013c6d080591fda01cc03ac26b1fb901ce3648ff280b3257c0f480a101fa0024003905f05ca17b4223853b06b101466d88d690c3e239a027c0311c2e38ec30f864b009e166c225404f830a192c30f8c931b42423c872831303d2001c6ea844d04fe131c71581bf0d6617d2018ce3103fa00c403980750516403c02881e91b46368402c804f01430f6c3b640598516052c807405191223e9c31c926d12be01e48ce8f0709a23aec8148e81053a028406d404f82f63b92018c28b0cba403c0188891170222447d3926d2576257c03c8f07205a134475d805907423a02018c28b201e368c6d081e900623e0411d804f03ce14742d084c707a6112c004800705c9013e6c291951f4e090474081e90aa6368c6d08185098e16844388563205a3c1c18f80590f9e1f443cf878700a2013c7728ebb009203c4189421388c2117c2f6822483fb197418541ef858a40120f2cf51059e3d1a0f0c711200905061c48999070d04f602591ff022904ee80a8e3905b2401a06dc0db027604f426140db83c21d5435187d10f1e084c0a080da83bf07a40f3851d03830fa40ed40c9819211820ddca7312fe289a0d4ca2114c629bc53483e51a55069e71b902505b6401200ec01d1f71066e06f811c830f379c7a8830f1e6d05ae6f382db1e7d046609b80e5057901f61ef83ee80b70fbc8de80368097012c08c90e48097053c4af805b0a3a07a40f3804b0b420f4c2258c11000e01f20a7c773088e027422485ed0b36045209bc2f7005903960d78ff4814f061426f84dd0d7a16440df403787da00dc709829b1c3d022e0f8895f04a1015e0f28d92808f53fc12b8049033100ee36586cd034900de1f682d905d63f4a010c1e903860c9c24a81ef155a15aa00ecfc305663eca00bc1e905aa005c00280910116112c2248243006d005e00b8005003a0964010401d800a0244045835d006e0b1c00e402183d20084048827907f900e67ad802d033608ba010c09103d214741d68187125d007600b8005012206ac0f4834f045e3f4c01a82d50059005e12e800583d2001420580e5007600e41bc818905f20e7402b865d0042005c1f8809705be4d949de803d07de3ef40c98ee11efa15a40d44017802e197404681e9038606ec072800521e64574866862b003a512a00bc0170cba125422b81e9038606ec17c8189073a0de40728005023600b42598347014e056c02340a79f8a40ac39591b92059005e32e849508ae02340f481c30376162c0d2837901ca0014197886b0ad2433438191b9032618ac182814f002d008602b803b0072102c09b8f370cba125422b808d000a3ecc17c8189073a0de40b580212292029c15d8f9b1d5e08cc50e811b07fd05ae0f481c30b160be40c4839d064e0de4072800527da089c5d08021294606d40fe80a680430084016413780ae00ec01c840b06f2069c08d823080af102c02b81371fc1053e00281931236077c90c4137807600e41ef4057807600e420583df05f206241ce802d201a062402b401d834a00140f481c30376162c1bc815b1742007400b921922ba10341368702810f014c26d814e802f2f4400b826d12ea04da02bc4b3204100ee205800500be52ec031808700c200bc01d84031ff900ee32e805706c23ee47808f9f062e07041198b6e80730014207808d007200f401d802f03260b0476c8f6f03ea0c647dc91b50cba3cac735816b223d0c6618c85691f710c667e191b70d920862160c005081e00ec0c9803903ea0234017803d081603940f482c1236a15a48db8411082a0d540d4835f1f5208ac597831920490d7e1af8f5083530e4c19781a9076f1cac742439384722ccc01a82d516610d560fa83b704723e6c1c983551fd10ede0fa8f391fde0edc7ce83191419105620a82391dd23b5418c8a3a882b3bac76b8319045628ea208c1f51cb23b4c7d4841103523c52208cf7f1f0a08cc1aac319165d0b063668005007600e40fa808d007a102c1608ffd06aa3b7c7bd81a90472281218dc7c510f60c6a207c383012d10361829214862f0c5c78040e583d2079c0f8851d15122a541d680e5012d102e0f4840b03e22a24914440b880a00147dc8257080a00fc7fe840d1dbe061c1e88327091e1f24205440d83d2101412b8ffd007e001407b93a702a6103c205c72d2005101601f8063196d029e06380cd014e0e72201c5710c9207a429143f18012004404b42178c3e085a03ec1e700fa012c004890a8723283c50d8a1507ca48921b8c51d0759011e08382f10e1206ec0f88047031b26c4aaa8a26803f47b400f41898d8a0692092c375031204940c682f1155a085c1c8434786e20fc4117433d868e0cf423243fd88c64a0c19e43ef87de3f647e982cf1fc10fbe1f78ff5056640321f7c29b05be3ff201bc3d70a3a061c03e401d806e007200bc0170039011e023801c804f009c00e43e987d200721efc6e5003905760ae801c87af553c00e410d821a00720afc15f00390f4631e801c877323c400e407d80fa00721d6d205003909fe13f801c80df01bc00e424f849e0072093c1270039082e105801c874f1fcc00e439da40600721c7cb65003903b6076801c871b163400e42198432007207ec0fd00390de62fe801c85030a0400e4359873a0072178c2f100390d0e995801c865b352400e42b98572007210bc2170039) (ReplayFast.packedGroup 6 0x1b845058129071d0216699807c810301f41868a1c80fb00340d88001064a283c1c18a2701824c240f68a9280e300340d8807101820b52038c085077e00340238383036201c42db807d26321c444568af7031901c60428071001a00041928383140a1c441b594cd142a04a4127407d810a0efc0068047070606c40e5808100fa04b2042c00d008e000419281b1143628cc54c82fd149101f61b5833280e300340238001064a06c40388a1b14662a640518a7e80e301f4000832507ce01c45019483144501c603e800d00e20e0c0408001064a0c22040c1cb056101f60068001064a06c40dd8a0e80e300340238001064a06c40388a0f15322a4c9848a2680e3003402381b1226a04b41b580f2808f003401cc3670645007600683830122146a006c00d0d9a0072019c6c9059900760178001001a007495d814b12be453438890251fd20c3c71b402f80020af200ec001057a00cc0178001001a0c940a581ab02361c4401681ef035e3ff43908fd30462033c1e0801d0e5a401c07383670d860f641cb812906b60332019c00d02960004017803f08960fac190402f80020af40178711034d00be0198001001a052c017804d21d20fac608844701421c7432b8df080670004006804d029643a41f587211822051c1bd9399032900be00082bd064a2874502811b06ee055200fc02d033a19fc05a8a1b14662a642da8850801b00bc00081a5003e07e415e800d019e062c12f872100e1007e000908f229a00040d2801f039a00cc0458d3e805f046c0178039008e0004448846108be423c8a6926d000e17b41618261032a11340948d1e808f000415e8047064101c610e837d059e0782023c03907be045401f802f010a011c00083eb089a1c8408b801f03120842023c03907be045401f844b0c5204dc8ae4039805e000412883ef04ba00da017c001005e094403e802f805e04dc038802f00020c940408047011a449401c408d807e025c03082bd06ca0b3c7cf82331f71011e040803f008d020600f8071022a04ec35e80d480e300044488083080a01c46f69255245e04a4936819480e34aec0418325224a0cba017c001003e069419382f906ce00bc1d380710102064c1d6805f00fa44ec19e4081a6ca018c08c4071806e07340cb806d110d00be017917d00924574023c2f9034a007c02391ff0d7a43e2017c199007e4e9a00fc001003e00bc15e9451034a06bc7fa86b905c500e60f28f3e806315cc0e1402f803e00ae1ef8114804f00dc12a8114803f0004192801f2a62118200fc001064a03244488697034a0b5402a85732576423c8a6926d03220b0c147917d1be2449455e400183d20b5400f80010056068408880db0262009c16b80452202077a015c001003e00e4223841b0ee600bc556820f00e20154018831d005500c6000802f003e00e42238aad0062047c00f80010072106c3b9820f00aa0d9c92f8e83068e2af2018c01f000200e420d8773005e111c556820f00aa0d9c04e92df006200b40ce867f1436020454c403980720542040cbf7151900e636781f0803f007c3678001003e052c040815d023600e200fc0810002007c046803721ca493c1bc8001005e07a419382f112f6065ca65837f237d0236000801f236e01f200fc1cd003e0fba040c1e70a3a151c000802f03d202044798248810300040f4808d04f20202046c371015a0f5a040c3710252079c28e854719d6000401781e908c6417c03981cd0022056414c814b129245ac6bd887080530fcc89a80290f3a0082014cab114fe020450d402187622852000c38303e2049c00080210332065c014856902120734024953700e100a608a84970092085a010c383064e0694046801708a20f440ad86cb0041007e228801680030e0c14081f1046e00040c892c1034a049419381e9020e162c09382f903120de400f838305e21c240f8828106f206c4117818d01f6043200fc01f294606d200fd135005a06047a684b71ca500061c18127046e042400f83790586033415f81150ad204e401680011326047c0e4819c803f049c1c181f1046e04240e6925d022a15a404c828106f206c400f82472a6e2af489283470469007e11b8383024e07c40ad8109039a497408a856901320d2c0c48379036200040148ce1003d00a60168353224900061a58383024e07c4140837903620bc40ad8099021200040e6870324ba0dfc0148dd31cca396c116801e82130e0c1ef4029876e39ac74286351d0e37441b3870325820b741808e4d1cb200a4307823b063607da000ce830706457c11b81cd1cfe1c9c7438e851ba20d9c000862d155a39641ba837b04760422000c383046e07347438e79000200ce36280d4800308dc6e8816d24ba113c72c80490476393401987c70f0e0002105c9a321a507f6390864f0e3a1b7419f41bf8d9606fa0bdc11105dd03c6105880281b70de419240a18a3e1b5c1c74075926a032c0fa4045808a01240fa4073991636741878d6280a31c44583404f875214ac0a040318062013c02882d9201d00c6018804f07863fe2028c031009e01447118e2b1c861acc2748e4080a3013c01880511c4638ac1678e3a80a3014414582d92011014680b82db1ff1013e01886cd073100c6018842700760d8a018c0312042013c039803100a2368484790e5000e53fc13f84c703e1013e039814b00ea))) (q (q (ReplayFast.packedGroup 6 0x50437383a501c602aa03bc001045237b41c480418d1201ca01ec017003a07ac0f182f8803b08a40008097002e0004048807b007a00140f182290592073421c843b099a136426d801d0b3e1b4432a865908b60d9c6f680770dfe0e1c1c483f90282010418883ab07aa45b415a409184520004048809780c6482a048c07b000a005c11f815300de104c6f64083830a020a03dc017090e192c0f1818500f6020e0298687207901ee24381e30c36055a01ec03d002e078c14a815680ef04d440a8cdf045a350a01ec229080a001400b8487030a078c06180bd0876133401e85431be101ce02b8ce0807b07a4a3084590246068a002c017045200140f181850c96121c3108053094640f403d83a6800b005c228822900e6018c244803d2982001486985ed00ce080a039c01703c608a40e6843b087a440c3f180d480cf0a4414783b4802f005c1148e0d00ee019c048401780ee020c228822900e6005c04d407380ee01ca048c00b0399020e8ca914d1be101de366908f03d206140df40678452020c005822900ce01dc316808ba2060352040c1ff00ad01de114840500e746546f84067845210148ca80671be100de24b803680d705c40754059830a048c86980530026128c9fe4035830a070a019c24b036d002e08d86cf01da002c0408033009a1b241c1800b01020b34019c06b006601640058081006a052c1c180010d9a01cc0488111289a16840f48461030e24ac15f801a80d7163c2c3808a8067016400580330a7e1b3c10f4033806601dc0f3800b010201aa03bc01103ce016400580810706163c0f481ad0a8e01dc84782cc80ef0004026809108be04bc5f38cea8067079c0058081070600cc03581e9035a1184166406b870607040ed86c900e500ce1c1851d08c200cc026405980b2002c040803502960e0c000806b00ee1b3415d804d00e64654936806d0ac6417c0f485f70122044404b9155050a032c2d080a507520ad204bc111036e43841cd839f01520ad2048c057030d01de1c186b50d521ca4026406b8102052c08e40598102052c08e800101be07a4005808102960e0c36686cf030e076c0888400804b08848b482648017002c01281e9012100960a5800b070600040408035057601640888267004a07fc1cd807700ca459403586bb05690246088808b8d9e076a03bc08100160af41c180010296000c022895f089600d44db8077057e042a03bc5ed0be201dc38e87d2804b0e0c000814b000600d44db82bb00b201140888267034245540d9946d289a459405986bb24d2009202cc04501fa07d42c1811c8017000402b838302960204045800b08920164367815080b3257c0b58f50801702040248007001600040a58003070604740b480df02c20cdc36781e9071a08640ed858b00b1022e0a5838300021b243b9824b23fe05440cd4081806a00041c182bf013500d6000814b000613f401680350102046c0e783f714c502060408a21029600b400080030236289c95b88ad116a414c406836d113a287c1048a3313620d444b14035806a022c08d8a26811700d4510814b0002000c95b86d5116a287c40690730586287201ac14b005a046c04f8091010200040018097006a022c4e04035829600b408d809f01220204088800100060e0c27e8367033a0db4a1883bb03e61dd415e8709027209c46bc8f37006a1dec5344097829600b408d809f0002000ca33904f033a200c4e8409181220824a33904f1006052c00080031aba2702048c0810412046c0a5802d0002000c165809f011716cc16589cf01b2297c69e81a88103052c045802d0102024408d83f3012e026404f809d1931027e27e877b14c5027616583cb0002052c001838312d20ba4204809d14be075c04d8a3700ee379a04ec14b005a13f43bd4099811602440a5808102360fcc04b82cb005a13f464c84330ef6292a04bc02d0002000c10480ef033a0db468b8c988123280c08d8a27077a00040a58a2101020714001408b8002046c02b8d00810300040a5811b0801012e0e6804b022900e61c180010072000c0438189277500e60fd800100ae052404082bd070600e404681ec8073000402b81f501ee42b404082bd00721c0c89a892b22ca3bec0a18a2d03b228ca040c001010100e6000803901030bbc0888056807300e4000805703ea0524045808100020e2415e866704520d2c1c18323049a1ae4048913501ba1c0c0ce8097051a3df204bc0971d1613b47244097812e40ec2768ec4812f09ec25b8f8b1f1e182c0dc409183da0ae4001808d8182073c1e4408b80020afc1c440878002021616a800281031b14191407d89da3a9a038c4e909e63aa2023c06f21a601b41a4402f85fe509c08a40258002046c15f8380803b0b9c043400da64e060c1b59124800300bc0238025003a11440008325001a06c403e808107e61c4498588af209642e45ff8a93045e52bc0384081944e04cc516407d808e00340128667070602440e681b1087200b403e8a2707ce14841618a1e80fb011c01283f30a4201c6161819c808f009400e8451001a199c1c18091039a011c00083250362286c54c83e725d20a0c4568ab10f52414c21c8a3303960b0c04f4025801a06c40238025153200041928a1b077a1b6c524402580e200b40008325001a0e0c2d9807d077e020404281cb064e04cc0128bb5142a) (ReplayFast.packedGroup 6 0xb4400d83f900ae00ec00582f905aa3c7c0af8013008e03d49118114802700540048001001a049c00285f90076002c8cc8f1f070e015c01783351d263a4403984ed09d6122435c8f42801b00241b3800b0026007c0f881ed057a03047b8800c803f004c00080030696002402b8367005a067400f8103072202c41e7403380760054005800123b20452013c78d07c60d32012c00b03490056000809b0012006c00581a505f200ec08a81cd00960b540f484610426004400382bb0d8a031c87c40138576006a004c01b00120aec0094009802a002409b80010136002c1ee83d5004e012c872805b01ca053c12580250579009e00a80090002026c088802680270054088952d0025009e003800b009604f401b825103d206fa009c0010012026c00a800b0096439402d802700650026004800100260e241ea801b05760054088952c80130004009838707120b441ea801b0576002400a811102f6434c86a86e700ce25f2009c0090222004c177801d80360fe40008543003a019408083a3078d00762a1801b07f2000419491630caa0c1a009c009236a007400981110036002c000944f00c6500c1cf82b50d720d0c0bb401d801200041cd801300c6500a009c001002a000c0bd807c801305ec00e8041002601a400d800b0002013c004838901c200fc35b82ab00ba07f406f8093022901765f983288013006c15d801d00820054088800b00020f54a01800900ba058c033d16528b5017616883d50002068400d800b06520aac02e82a680130f540d083eb0012194413e890f019647e4150400980120064461404f82f600740208013002a068400d800b0002513c15282a900ca4524194806707d601bc1c482f5235e0bec8a2830304c6013c057406f8036002c8b18441060d01060d0801b001600041cd83a507520fe453d8121055a0abc01f4013800e05ec00a801b0016000415d946d0082004c8a2806f0712038410d8329263e07f401f83070cc600ba009c01500360aeca3681110026001c00088728083005400d82bb28da001c009817b0002019415180150016000408a89a70d6e45141c4804080d3002c03481f8803b0af40008015003a000a034c6cb02f60004005898b092a191435c806880df000403d4069800251dc151944f002a006c048909507460aec1fc83eb067e46145e69145071101564f58a1d039e28f2011c00113d628743418a3c802b002c0d2808b004601bc01d81e900d2041400d82bb0016000436286b90ae60e8c00a805500da0594233860907f20d0202ac01b0002025c4f58439075e015200ac00100161b142b9809500de07a415e859102be26bc00a40238076022c0f482bd00360aec005859100d2517c0008115013651dc151881f004619140d286b90746023c00a4097825a0af2048c00b00020e1c090803e811f006c000834b263e0482045c00b065901a6088800b0002513c04581a50d960454069806922921382045c001289e530c082800b0d8a1b0410681e9017200bc08a8079238e10e407c405d80ba366a041c2bd0002007203ec165016501ee1c3812102cd01de0f3851d179101c64e4827714290156000809b00160e1c0908fc303a20a2c705401b80160694365800b034a0154071800100e2000c03b86b900f6015c00d811102920e2413a81c3017e0a3c01f81e90172088c15e80951bda042a03dc00b034a01c4000800306ce015403e807b144e28cc41d8a2080f7038c03d8e9901b2298a03dd49f080e03c403d407d8002000c02a836f067501ee06c81a8807b002c0d280550002015c0e78111007901de00581a500aa0b22038c00b034a1b1400581a505aa07a415e85950b260154000857307720b2491382930512410c02b80770e420ce48d58a5900e227aa03bc057156900761c381210e420072038d43119e62dc2033c1b7248e0e245e84061835a00aa02cc08f0112008a029c467065d0106070803f807e3edc0388fc0807f0e2c03e8fba802f005c005813b01fe00fc09f8e38807f4394847800704d253fa01ac87121a900c6036916480570fd415e40178002466a002c017000a002c015401d82ca053200bc2290002007400b800528ee0a8c15e811b0592410c02b803123a203d2018c2290002014c00b809b0062437c08d82c92086015c34b8005006a019c1da805900c2482a01ac2290002014c00b809b0062437c08d82c92086015c34b8005007e191406a922700b100c602980410cc61994041401d83d208a400080530069005e000822900a6005c02081850d8200c200bc005002e00041148053013612544c591db0876007426a808a802f08a400094770136014c002834b002e01dc15d86c50d961ae42cf849513160e1c21c843b23b6217c049922307f2425415a83b304de0a5c15e852701aa135c00ac0151776030203bc2290002014c0d240599d263a442758cb280a7078c04d40418922026a01ec0c1038500760cf801d047208cc7b2401d9efe08ac7d2401788260692002c01d002e078c0028487014d001600e8017007a10ec02084570cb20012020c18500a6128c17640058002005c08d8229007a10140028ded0712124c21c843b003a094c37f843d03c6061403b93bb23aa016422d804080ef005c08d8229000200f420280051bda0e1c1c482d1087210ec00e82530dfe10f426582e70caa116c03b801912fa)) (q (ReplayFast.packedGroup 5 0x194071801322c60c1c32483f9280a0fac38494c301a20024a1382051bda0042009c2a901c5004602a92bc801f073c0604009801e07a415e80090181003e0f482bd018227a41f3836d00861b847b49319115a414c1f3836d008626c451986ed12c5001e0038057069607a415e80c1001250c43888bb713cd00264f489c91405001e0f480070012002c002800f04260942007c259006e045402294fe801b002c1b381a48013002436280248013001c004800d0b0a07a406f8165066e01941a582bd000a199c1b9870322b624d415f80d7226a003c139926700260144764400f83d2023415e400da9fa1daa004c5910b0a00240f184e101760314006800703d20af4002866706ce0044139800f022a114400981e9057a2c2c0288ae7053e2c12009d4cf13f60774500400f800a001c0f482bd0b0a163c0448059001e0e148fb80f7018227ec0c78a0080230014333800703d20af42c2858f0022022402c800f070a1c0c8fb80f7002605e47ab401383d20af401e8a2d06d20302008c00503d20af40b7811501ee4b042288011007a28b428a801301d605d41b9807f1c69004e0f482bd0ab6271c425401183d20af400881431de500460b792c11bce3bcc7ab806b06e601fa006c23f0013002c002800906e6001c12c825b03d204746b881151256012410540098b2a164c2c2838502260f5417a812b03fe002400780a5235e0afc1fd4009802251b415b83fb0019001e00382590009001e00381ad002e001c0d680130011001e00380150026073400c8439000606f40f48244803307a415e80b7022a07a403c82bd000a0afc9338670800f005400981e90b2a164c2c885850e420cc41958019022a073401a92bb05fe00440038439000600141b981a50d72074c00d800d0071006e2e38f46803307a42c2858f00324aec32a8485233e151a00cc1e9035a004c015800983c60024001401584b60012009c03b03d2004c00a843924da018408a401383d2059419b80df057a161400981ad022a01b44be9165003201d402b8626802700540f48165066e004c107401583d216142c7854900620132009c01300160452009c1e901be18a42258485034900260048f5a801b16542c98d4680133c3c0ba8e38800b046c012803b002a0024005800100ae0014006801303d2049c0f8808702fe05cc4354013801a001401d800b0026007408a40138012000402b80830401003600280090002015c005944f001a004c00e86b9004d004e000800d057a002402b86a6801b0004a3b80050012015c01d81e900ee021ca1a917b00be014c019400580360aec00680150012000409382bd004600142fc8389070e) (q (ReplayFast.packedGroup 4 0x4163800900ae004400689f5198e283a006c01100020014163800900ae003c1f3800d244a27ea006c001001a003c00282c707ce0044004805700260db41f383bf271a07cc1708029100a1c2409c837305a20a1c67f8020802734ac51640118006002c0f6400f80060034005800f065a286a007c001001a280400282c715320db4005800f03e22ac41e68a32801f003400282c7153200040be8a00800f046c0018001010a000c003800b001e0af40a281c30222079c038400f801607c4003835707c200340078ab11a0e002450d400f801607c4003835707c20c54004800f299a341c8f8400f877e0f1494940098006022a003c00d001600044fa8a99000e07c49628a92800f00044fa82bd028a1c540048003000227d400682f3000d002608780e90abd001e54982d31531000e08d8001000a0afc00480150022002400381e9057a004c02b800f000604140f48017021206bc8478eb2802f07a48788eab07d608f41ec401383d2004a00ac1e9057a499c00794308023038c154801103d201940688009000e0af41a28015001e2b8c68288b30f76071c4f9401583d20344009c00907e60af41ca9466802307a403294c301c6034400480070e121c841f583f90026458c5e89405060e192400882b7040e0854a288081257900460f480070e42) (ReplayFast.packedGroup 1 0xc003800b000a00041968a0c8003000c0078007000a046c540800113e6002c0ea931503da2a1a002c00f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31325 : (runProg 6 (evenMask 217) (s31325,get4 s31325 0) p31325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h39 h44 h60 h63 h64 h72 h79 h80 h88 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R (R Z7778 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z931,(R (R Z4749 u8 8) u72 72),Z931,Z931⟩,⟨(R (R Z1628 u24 24) u64 64),Z5447,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z6812,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3813,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1119 u24 24),(R (R Z4838 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1842 u44 44),Z5986,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2755 u56 56),(R (R Z7017 u44 44) u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z471,(R (R Z4016 u8 8) u72 72),Z471,Z471⟩,⟨Z1348,Z5000,Z1348,Z1348⟩,⟨(R u39 Z2032 39),(R Z6316 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2994 u124 124),(R (R Z7363 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z582,Z4288,Z582,Z582⟩,⟨Z1460,(R Z5217 u79 79),Z1460,Z1460⟩,⟨(R u45 Z2310 45),Z6588,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3341,(R (R Z7547 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,(R (R Z7818 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z984,(R (R (R Z4770 u8 8) u72 72) u79 79),Z984,Z984⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5533,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6850,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1172 u24 24),(R (R Z4863 u8 8) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6052,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7084,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,⟨Z1382,(R Z5061 u79 79),Z1382,Z1382⟩,⟨(R u109 Z2116 109),(R (R Z6376 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7416 u44 44) u80 80) u108 108),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4444,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1488 93),(R Z5252 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R (R Z6634 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3433,Z7606,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1016 88),(R (R Z4790 u8 8) u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1753,Z5619,Z1753,Z1753⟩,⟨(R u49 Z2589 49),Z6874,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z291,(R (R Z3979 u8 8) u72 72),Z291,Z291⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4914,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1948,Z6132,Z1948,Z1948⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7156 u44 44) u108 108),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z518,Z4131,Z518,Z518⟩,⟨Z1408,Z5100,Z1408,Z1408⟩,⟨Z2179,Z6426,Z2179,Z2179⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7455 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z729,Z4535,Z729,Z729⟩,⟨(R u29 Z1505 29),Z5317,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z6680,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3470,Z7708,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,(R (R Z4814 u8 8) u72 72),Z1039,Z1039⟩,⟨(R Z1813 u103 103),Z5736,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2651 u56 56),Z6963,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3999 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1316,Z4941,Z1316,Z1316⟩,⟨Z1974,(R (R Z6206 u44 44) u108 108),Z1974,Z1974⟩,⟨Z2946,(R (R Z7265 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z559 u79 79),(R Z4202 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u60 Z1426 60),Z5143,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2229,(R (R Z6541 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3306,(R (R Z7487 u64 64) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4686,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5375,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6779 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3542,(R (R Z7748 u44 44) u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z7782,(R u65 Z20 65)⟩,⟨Z936,(R (R Z4754 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1632 u24 24) u64 64),Z5459,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6829,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z177,Z3854,Z177,Z177⟩,⟨(R u88 Z1124 88),(R (R Z4843 u8 8) u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1848,Z6000,Z1848,Z1848⟩,⟨(R u120 Z2764 120),(R Z7030 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z476,(R (R Z4025 u8 8) u72 72),Z476,Z476⟩,⟨Z1354,Z5007,Z1354,Z1354⟩,⟨Z2067,(R Z6326 u80 80),Z2067,Z2067⟩,⟨Z2999,(R (R Z7379 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z594,Z4332,Z594,Z594⟩,⟨(R Z1465 u124 124),(R Z5226 u79 79),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z6602 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,Z7552,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R (R Z7823 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z989,(R (R (R Z4774 u8 8) u72 72) u79 79),Z989,Z989⟩,⟨Z1723,Z5540,Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z6857,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1180 88),(R (R Z4871 u8 8) u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1920 u103 103),Z6072,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2820 120),Z7120,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z501,Z4070,Z501,Z501⟩,⟨Z1388,(R Z5068 u79 79),Z1388,Z1388⟩,⟨Z2136,Z6392,Z2136,Z2136⟩,⟨(R u60 Z3056 60),(R Z7436 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z682,Z4462,Z682,Z682⟩,⟨(R u93 Z1492 93),(R Z5261 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R (R Z6644 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3452,(R (R Z7616 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4797 u8 8) u72 72),Z1023,Z1023⟩,⟨Z1760,Z5656,Z1760,Z1760⟩,⟨(R u113 Z2603 113),Z6898,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z3983 u8 8) u72 72) u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z4922 u79 79),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1954,Z6140,Z1954,Z1954⟩,⟨(R u120 Z2883 120),Z7170,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z531,Z4144,Z531,Z531⟩,⟨Z1412,Z5108,Z1412,Z1412⟩,⟨(R Z2184 u108 108),(R Z6448 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3197,(R Z7462 u80 80),Z3197,Z3197⟩⟩,⟨⟨Z778,Z4584,Z778,Z778⟩,⟨(R u29 Z1509 29),Z5341,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),(R Z6700 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3498,(R (R Z7716 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R (R Z4819 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z5777,Z1818,Z1818⟩,⟨(R Z2678 u124 124),Z6984,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4004 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,Z4960,Z1327,Z1327⟩,⟨(R u39 Z1983 39),Z6224,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u60 Z2957 60),(R (R Z7276 u44 44) u108 108),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4208 u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1430,Z5163,Z1430,Z1430⟩,⟨Z2235,Z6552,Z2235,Z2235⟩,⟨Z3318,Z7496,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4734 u8 8) u72 72) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5384,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6787 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3563,(R (R Z7752 u44 44) u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z7800 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z960,(R (R Z4758 u8 8) u72 72),Z960,Z960⟩,⟨Z1645,Z5474,Z1645,Z1645⟩,⟨(R u49 Z2527 49),Z6840,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z187,Z3861,Z187,Z187⟩,⟨(R u88 Z1134 88),(R (R Z4850 u8 8) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1860,Z6008,Z1860,Z1860⟩,⟨(R u120 Z2773 120),(R Z7068 u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z483,(R (R Z4029 u8 8) u72 72),Z483,Z483⟩,⟨Z1358,Z5027,Z1358,Z1358⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6348 u64 64) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7398 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4373,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),(R Z5236 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6612,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3385,(R Z7565 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R (R Z7830 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z997,(R (R (R Z4779 u8 8) u72 72) u79 79),Z997,Z997⟩,⟨Z1733,Z5593,Z1733,Z1733⟩,⟨Z2575,(R (R Z6864 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z256,Z3884,Z256,Z256⟩,⟨(R u88 Z1184 88),(R (R Z4887 u8 8) u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1930,Z6084,Z1930,Z1930⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7133,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z506,Z4094,Z506,Z506⟩,⟨Z1393,Z5079,Z1393,Z1393⟩,⟨(R Z2157 u44 44),Z6408,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7443 u64 64) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z696,Z4488,Z696,Z696⟩,⟨(R u93 Z1496 93),(R Z5272 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6656,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,Z7689,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1028 88),(R (R Z4802 u8 8) u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1765,Z5667,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,(R (R Z3989 u8 8) u72 72),Z300,Z300⟩,⟨(R u93 Z1281 93),(R Z4928 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z6154,Z1963,Z1963⟩,⟨(R u120 Z2887 120),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z537,Z4156,Z537,Z537⟩,⟨Z1416,Z5125,Z1416,Z1416⟩,⟨(R Z2188 u108 108),(R (R Z6506 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3208,(R (R (R Z7468 u44 44) u80 80) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z784,Z4598,Z784,Z784⟩,⟨(R u93 Z1530 93),Z5347,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2450,(R (R Z6724 u44 44) u108 108),Z2450,Z2450⟩,⟨Z3505,Z7733,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3767,Z141,Z141⟩,⟨(R u93 Z1088 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1824,Z5845,Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R Z6991 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4008 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,Z4970,Z1333,Z1333⟩,⟨(R u39 Z1993 39),(R (R Z6268 u44 44) u108 108),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2964,(R Z7296 u80 80),Z2964,Z2964⟩⟩,⟨⟨Z567,(R Z4226 u79 79),Z567,Z567⟩,⟨Z1440,(R Z5197 u79 79),Z1440,Z1440⟩,⟨(R Z2239 u108 108),(R Z6568 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3325,Z7516,Z3325,Z3325⟩⟩,⟨⟨Z894,(R (R Z4738 u8 8) u72 72),Z894,Z894⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5419,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2508 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3569,(R Z7758 u64 64),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,Z7804,(R u65 Z28 65)⟩,⟨Z971,(R (R Z4763 u8 8) u72 72),Z971,Z971⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5501,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z6845,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,⟨Z1146,(R (R Z4857 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1867,(R Z6028 u64 64),Z1867,Z1867⟩,⟨Z2777,(R (R (R Z7075 u44 44) u80 80) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z491,(R (R Z4041 u8 8) u72 72),Z491,Z491⟩,⟨Z1369,(R Z5057 u79 79),Z1369,Z1369⟩,⟨(R u45 Z2090 45),Z6360,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3041,(R Z7408 u80 80),Z3041,Z3041⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4403,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5245 u79 79),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2323 109),Z6624,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3418,(R Z7587 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R Z7841 u64 64),(R u65 Z62 65)⟩,⟨Z1004,(R (R Z4786 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1749,Z5606,Z1749,Z1749⟩,⟨(R u49 Z2579 49),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,(R (R Z3974 u8 8) u72 72),Z281,Z281⟩,⟨(R u88 Z1229 88),(R Z4904 u79 79),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1943,Z6114,Z1943,Z1943⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7152 u44 44) u108 108),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,⟨Z1401,Z5091,Z1401,Z1401⟩,⟨(R Z2162 u44 44),Z6418,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7447 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z4518,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5296 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z6668,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,(R (R Z7698 u44 44) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1032 88),(R (R Z4807 u8 8) u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1800,Z5719,Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z3994 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1293 93),(R Z4935 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,Z6184,Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z547,Z4167,Z547,Z547⟩,⟨(R u60 Z1422 60),Z5138,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6524,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R (R Z7472 u44 44) u80 80) u108 108),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z793,Z4651,Z793,Z793⟩,⟨(R u93 Z1534 93),Z5364,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6753,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨Z3530,(R (R Z7741 u44 44) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3793,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1105,(R (R Z4831 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1831,Z5974,Z1831,Z1831⟩,⟨Z2744,(R (R Z7009 u44 44) u108 108),Z2744,Z2744⟩⟩,⟨⟨Z465,(R (R Z4012 u8 8) u72 72),Z465,Z465⟩,⟨Z1344,Z4991,Z1344,Z1344⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6294 u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2989,(R (R Z7346 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z573,(R Z4246 u79 79),Z573,Z573⟩,⟨Z1445,(R Z5209 u79 79),Z1445,Z1445⟩,⟨(R u45 Z2299 45),Z6578,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,(R (R Z7524 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z920,(R (R Z4742 u8 8) u72 72),Z920,Z920⟩,⟨(R u93 Z1590 93),Z5438,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R Z6805 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3579,Z7771,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R (R Z7779 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z932,(R (R (R Z4751 u8 8) u72 72) u79 79),Z932,Z932⟩,⟨(R Z1629 u64 64),Z5452,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2517 113),Z6813,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3816,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1120,(R (R Z4839 u8 8) u72 72),Z1120,Z1120⟩,⟨(R Z1844 u44 44),Z5988,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2757 u56 56),(R (R Z7019 u44 44) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z472,(R (R Z4022 u8 8) u72 72),Z472,Z472⟩,⟨Z1349,Z5003,Z1349,Z1349⟩,⟨(R u39 Z2035 39),(R Z6318 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2995 u124 124),(R (R Z7370 u44 44) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z588 u44 44),Z4290,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1461 u124 124),(R Z5220 u79 79),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6592,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3351,(R (R Z7548 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R (R Z7820 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z985,(R (R (R Z4771 u8 8) u72 72) u79 79),Z985,Z985⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5535,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6851,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1175 88),(R (R Z4866 u8 8) u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1905 109),Z6060,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R Z7088 u44 44) u108 108),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z498,(R Z4054 u79 79),Z498,Z498⟩,⟨Z1383,(R Z5062 u79 79),Z1383,Z1383⟩,⟨(R u109 Z2121 109),Z6378,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3049 u124 124),(R Z7417 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4446,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5253 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R (R Z6636 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3434,(R Z7611 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1017,(R (R Z4792 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1755,Z5623,Z1755,Z1755⟩,⟨(R u49 Z2590 49),(R Z6877 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,(R (R Z3980 u8 8) u72 72),Z292,Z292⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4915,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1949,Z6134,Z1949,Z1949⟩,⟨(R u120 Z2880 120),Z7159,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z519,Z4132,Z519,Z519⟩,⟨Z1409,Z5103,Z1409,Z1409⟩,⟨Z2180,Z6428,Z2180,Z2180⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7457 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z747 u47 47),Z4547,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u29 Z1506 29),Z5325,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),Z6692,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3488,(R (R Z7712 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,(R (R Z4815 u8 8) u72 72),Z1042,Z1042⟩,⟨(R Z1814 u103 103),Z5745,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2660 120),(R (R Z6964 u44 44) u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4000 u8 8) u72 72),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1321,Z4953,Z1321,Z1321⟩,⟨Z1975,(R (R Z6208 u44 44) u108 108),Z1975,Z1975⟩,⟨(R u60 Z2947 60),(R (R Z7272 u44 44) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4203 u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1427,Z5146,Z1427,Z1427⟩,⟨Z2230,(R (R Z6542 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u120 Z3310 120),Z7490,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4687,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5377,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6780 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3543,(R (R Z7749 u44 44) u108 108),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z7786 u64 64),(R u65 Z21 65)⟩,⟨Z941,(R (R Z4755 u8 8) u72 72),Z941,Z941⟩,⟨(R u88 Z1637 88),Z5462,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2523 49),(R (R Z6832 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z181,Z3858,Z181,Z181⟩,⟨Z1131,(R (R Z4844 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1851,(R (R Z6002 u44 44) u108 108),Z1851,Z1851⟩,⟨Z2768,Z7031,Z2768,Z2768⟩⟩,⟨⟨Z477,(R (R Z4026 u8 8) u72 72),Z477,Z477⟩,⟨Z1355,Z5010,Z1355,Z1355⟩,⟨(R u120 Z2068 120),(R Z6328 u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7380 u44 44) u108 108),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z599,Z4346,Z599,Z599⟩,⟨(R u29 Z1468 29),(R Z5228 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R (R Z6604 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3372,Z7554,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R (R Z7824 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z991,(R (R (R Z4775 u8 8) u72 72) u79 79),Z991,Z991⟩,⟨Z1729,Z5546,Z1729,Z1729⟩,⟨(R u113 Z2557 113),Z6858,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨(R u88 Z1181 88),(R (R Z4874 u8 8) u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1924,(R (R Z6074 u44 44) u108 108),Z1924,Z1924⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7121 u44 44) u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z502,Z4079,Z502,Z502⟩,⟨Z1390,(R Z5071 u79 79),Z1390,Z1390⟩,⟨Z2145,(R Z6398 u64 64),Z2145,Z2145⟩,⟨(R u60 Z3061 60),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z693,Z4464,Z693,Z693⟩,⟨(R u93 Z1493 93),(R Z5263 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R (R Z6648 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3454,Z7618,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,(R (R Z4799 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1761,Z5658,Z1761,Z1761⟩,⟨(R u113 Z2604 113),Z6899,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z3984 u8 8) u72 72) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1254,(R Z4923 u79 79),Z1254,Z1254⟩,⟨Z1956,(R (R Z6142 u44 44) u108 108),Z1956,Z1956⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7177,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z534,Z4147,Z534,Z534⟩,⟨Z1413,Z5109,Z1413,Z1413⟩,⟨(R Z2185 u108 108),Z6496,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3205,(R Z7464 u80 80),Z3205,Z3205⟩⟩,⟨⟨Z780,Z4593,Z780,Z780⟩,⟨(R u29 Z1510 29),Z5342,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z6704,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3500,(R Z7722 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,Z5781,Z1819,Z1819⟩,⟨(R u49 Z2682 49),(R (R Z6985 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4005 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1328,Z4964,Z1328,Z1328⟩,⟨(R u39 Z1984 39),Z6242,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u60 Z2958 60),Z7281,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4215 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u60 Z1431 60),Z5176,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2236 u108 108),Z6556,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3319,Z7498,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4735 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5388,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),(R (R Z6792 u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R (R Z7801 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z962,(R (R Z4759 u8 8) u72 72),Z962,Z962⟩,⟨(R u88 Z1650 88),Z5488,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2528 49),(R (R Z6841 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3863,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1135 88),(R (R Z4852 u8 8) u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1863,Z6012,Z1863,Z1863⟩,⟨(R u120 Z2774 120),(R Z7069 u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z486,(R (R Z4030 u8 8) u72 72),Z486,Z486⟩,⟨Z1359,Z5036,Z1359,Z1359⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7400 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4377,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),(R Z5238 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6614,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3412,(R (R Z7581 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u1 Z43 1)⟩,⟨Z998,(R (R (R Z4782 u8 8) u72 72) u79 79),Z998,Z998⟩,⟨Z1735,Z5599,Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R (R Z6865 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z264,Z3885,Z264,Z264⟩,⟨Z1193,(R (R Z4889 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1936,Z6092,Z1936,Z1936⟩,⟨(R u120 Z2871 120),(R (R Z7138 u44 44) u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z507,Z4095,Z507,Z507⟩,⟨Z1394,Z5081,Z1394,Z1394⟩,⟨(R Z2158 u44 44),Z6412,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7444 u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z714,Z4490,Z714,Z714⟩,⟨(R u93 Z1497 93),(R Z5278 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z6658,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,(R (R Z7690 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R (R Z4803 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u39 Z1770 39),Z5674,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2614 113),(R Z6943 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z3990 u8 8) u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1286 93),(R Z4930 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,Z6156,Z1966,Z1966⟩,⟨(R u49 Z2895 49),(R (R Z7208 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,⟨(R u60 Z1417 60),Z5127,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2189,(R (R Z6508 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3209,(R (R (R Z7469 u44 44) u80 80) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z787,Z4599,Z787,Z787⟩,⟨(R u93 Z1531 93),Z5350,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6725,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3512,(R (R Z7734 u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z150,Z3771,Z150,Z150⟩,⟨Z1091,(R (R Z4827 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1825,Z5956,Z1825,Z1825⟩,⟨Z2731,(R (R Z6994 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4009 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z4972,Z1335,Z1335⟩,⟨(R u39 Z1996 39),Z6270,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2965,(R (R (R Z7300 u44 44) u80 80) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z568,(R Z4227 u79 79),Z568,Z568⟩,⟨Z1441,(R Z5203 u79 79),Z1441,Z1441⟩,⟨(R Z2240 u108 108),Z6572,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3326,Z7519,Z3326,Z3326⟩⟩,⟨⟨Z900,(R (R Z4739 u8 8) u72 72),Z900,Z900⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5420,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2509 113),Z6800,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3570,(R Z7762 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,(R Z7807 u64 64),(R u65 Z29 65)⟩,⟨Z979,(R (R Z4766 u8 8) u72 72),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5510,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6847 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3873,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1148,(R (R Z4859 u8 8) u72 72),Z1148,Z1148⟩,⟨(R Z1868 u108 108),Z6032,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2780,(R Z7076 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z492,(R (R Z4042 u8 8) u72 72),Z492,Z492⟩,⟨Z1370,(R Z5058 u79 79),Z1370,Z1370⟩,⟨Z2107,Z6366,Z2107,Z2107⟩,⟨Z3045,(R (R Z7410 u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4424,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5247 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R Z6628 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3422,(R (R Z7590 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,Z7843,(R u65 Z63 65)⟩,⟨Z1005,(R (R Z4787 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1750,Z5612,Z1750,Z1750⟩,⟨(R u49 Z2586 49),Z6869,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z282,(R (R Z3975 u8 8) u72 72),Z282,Z282⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4907,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1945,Z6118,Z1945,Z1945⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7153 u44 44) u108 108),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z513,Z4115,Z513,Z513⟩,⟨Z1404,Z5093,Z1404,Z1404⟩,⟨Z2170,Z6420,Z2170,Z2170⟩,⟨Z3158,(R (R Z7452 u64 64) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z720 u80 80),Z4519,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),Z5314,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),(R Z6672 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,Z7701,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1033 88),(R (R Z4808 u8 8) u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1801,Z5723,Z1801,Z1801⟩,⟨Z2626,Z6953,Z2626,Z2626⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3995 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1304,Z4937,Z1304,Z1304⟩,⟨Z1971,Z6192,Z1971,Z1971⟩,⟨(R u113 Z2933 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z548,Z4183,Z548,Z548⟩,⟨(R u60 Z1423 60),Z5139,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6532 u64 64),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z796,Z4655,Z796,Z796⟩,⟨(R u93 Z1535 93),Z5366,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2469,(R (R Z6757 u44 44) u108 108),Z2469,Z2469⟩,⟨Z3531,Z7742,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3794,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1114,(R (R Z4832 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1834,Z5976,Z1834,Z1834⟩,⟨Z2752,Z7010,Z2752,Z2752⟩⟩,⟨⟨Z466,(R (R Z4013 u8 8) u72 72),Z466,Z466⟩,⟨Z1345,Z4993,Z1345,Z1345⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6298 u80 80),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2990,Z7350,Z2990,Z2990⟩⟩,⟨⟨Z576,(R Z4247 u79 79),Z576,Z576⟩,⟨Z1447,(R Z5210 u79 79),Z1447,Z1447⟩,⟨(R u45 Z2301 45),Z6580,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3335,(R (R Z7532 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z923,(R (R Z4744 u8 8) u72 72),Z923,Z923⟩,⟨(R (R Z1604 u79 79) u127 127),Z5441,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2513 113),Z6807,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,(R Z7775 u64 64),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R (R Z7780 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z933,(R (R Z4752 u8 8) u72 72),Z933,Z933⟩,⟨(R (R Z1630 u24 24) u64 64),Z5455,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z6815,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z175,Z3823,Z175,Z175⟩,⟨(R Z1121 u24 24),(R (R Z4840 u8 8) u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,Z5992,Z1845,Z1845⟩,⟨(R u120 Z2762 120),(R (R Z7020 u44 44) u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z473,(R (R Z4023 u8 8) u72 72),Z473,Z473⟩,⟨Z1352,Z5005,Z1352,Z1352⟩,⟨Z2041,(R (R (R Z6322 u44 44) u80 80) u108 108),Z2041,Z2041⟩,⟨(R Z2996 u124 124),(R (R Z7377 u44 44) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z591 u44 44),Z4291,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1462 u124 124),(R Z5223 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2313 109),Z6596,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R Z7550 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R (R Z7821 u44 44) u108 108),Z35⟩,⟨Z986,(R (R (R Z4772 u8 8) u72 72) u79 79),Z986,Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5536,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6855 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1177 88),(R (R Z4869 u8 8) u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z1906 109),Z6064,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7106 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z499,(R Z4055 u79 79),Z499,Z499⟩,⟨Z1384,(R Z5064 u79 79),Z1384,Z1384⟩,⟨(R u109 Z2122 109),Z6380,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7422 u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4447,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5256 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R (R Z6640 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3437,(R (R Z7612 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1020 88),(R (R Z4793 u8 8) u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1756,Z5633,Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R Z6882 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z293,(R (R (R Z3981 u8 8) u72 72) u79 79),Z293,Z293⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4916,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1950,Z6136,Z1950,Z1950⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7164,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,⟨Z1410,Z5104,Z1410,Z1410⟩,⟨Z2182,Z6434,Z2182,Z2182⟩,⟨(R Z3183 u61 61),(R (R Z7460 u64 64) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z748 u47 47),Z4556,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u29 Z1507 29),Z5329,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),Z6694,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3489,(R (R Z7713 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),(R (R Z4816 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,Z5754,Z1815,Z1815⟩,⟨(R u120 Z2666 120),Z6965,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4001 u8 8) u72 72),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1322,Z4954,Z1322,Z1322⟩,⟨Z1976,Z6216,Z1976,Z1976⟩,⟨(R u60 Z2949 60),(R (R Z7273 u44 44) u108 108),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4206 u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u60 Z1428 60),Z5158,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2232,(R (R Z6544 u44 44) u108 108),Z2232,Z2232⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7494 u44 44) u108 108),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4703,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),Z5380,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2485 u80 80),(R Z6782 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3560,(R (R Z7750 u44 44) u108 108),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R (R Z7797 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z944,(R (R Z4756 u8 8) u72 72),Z944,Z944⟩,⟨(R u88 Z1641 88),Z5468,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2525 49),Z6833,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z182,Z3859,Z182,Z182⟩,⟨(R u88 Z1132 88),(R (R Z4847 u8 8) u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1854,(R (R Z6004 u44 44) u108 108),Z1854,Z1854⟩,⟨(R u120 Z2771 120),(R Z7036 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z478,(R (R Z4027 u8 8) u72 72),Z478,Z478⟩,⟨Z1356,Z5022,Z1356,Z1356⟩,⟨(R u120 Z2070 120),(R Z6334 u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3002 60),(R (R Z7381 u44 44) u108 108),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z605,Z4347,Z605,Z605⟩,⟨(R u29 Z1469 29),(R Z5229 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z6606,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,(R Z7556 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R (R Z7825 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z992,(R (R (R Z4777 u8 8) u72 72) u79 79),Z992,Z992⟩,⟨Z1730,Z5557,Z1730,Z1730⟩,⟨(R u113 Z2558 113),(R Z6862 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨(R u88 Z1182 88),(R (R Z4883 u8 8) u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1925,(R (R Z6076 u44 44) u108 108),Z1925,Z1925⟩,⟨(R u120 Z2867 120),Z7124,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z503,Z4086,Z503,Z503⟩,⟨Z1391,Z5073,Z1391,Z1391⟩,⟨Z2155,(R Z6400 u64 64),Z2155,Z2155⟩,⟨(R u60 Z3067 60),(R Z7438 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z694,Z4476,Z694,Z694⟩,⟨(R u93 Z1494 93),(R Z5266 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),(R (R (R Z6649 u44 44) u64 64) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,Z7620,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨(R u88 Z1026 88),(R (R Z4800 u8 8) u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1762,Z5661,Z1762,Z1762⟩,⟨(R u113 Z2605 113),(R (R Z6910 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3986 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1255 29),(R Z4925 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7181 u44 44) u108 108),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z535,Z4152,Z535,Z535⟩,⟨Z1414,Z5113,Z1414,Z1414⟩,⟨(R Z2186 u108 108),Z6500,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3206,(R Z7465 u80 80),Z3206,Z3206⟩⟩,⟨⟨Z781,Z4595,Z781,Z781⟩,⟨(R u93 Z1527 93),Z5343,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R Z6705 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3501,(R Z7731 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5800,Z1821,Z1821⟩,⟨(R u113 Z2708 113),Z6987,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4006 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1329,Z4966,Z1329,Z1329⟩,⟨(R u39 Z1987 39),Z6258,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u60 Z2959 60),Z7284,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z565,(R Z4216 u79 79),Z565,Z565⟩,⟨(R u60 Z1432 60),(R Z5194 u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2237 u108 108),Z6560,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3320,(R Z7500 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4736 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5401,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2506 113),Z6793,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z7754,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R (R (R Z7802 u44 44) u64 64) u108 108),(R u65 Z26 65)⟩,⟨Z967,(R (R Z4761 u8 8) u72 72),Z967,Z967⟩,⟨(R Z1655 u80 80),Z5489,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),Z6842,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3864,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1137 88),(R (R Z4853 u8 8) u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1865 u108 108),Z6016,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2775 120),(R Z7073 u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z488,(R (R Z4031 u8 8) u72 72),Z488,Z488⟩,⟨Z1360,Z5040,Z1360,Z1360⟩,⟨(R u45 Z2084 45),Z6352,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3009 60),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z615 u108 108),Z4387,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1475 29),(R Z5240 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),Z6616,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3413,Z7582,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u1 Z44 1)⟩,⟨Z999,(R (R Z4784 u8 8) u72 72),Z999,Z999⟩,⟨Z1736,Z5601,Z1736,Z1736⟩,⟨(R u49 Z2577 49),(R (R Z6866 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,Z3886,Z267,Z267⟩,⟨Z1200,(R (R Z4892 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1937,Z6096,Z1937,Z1937⟩,⟨(R u120 Z2872 120),(R (R Z7145 u44 44) u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z509,Z4099,Z509,Z509⟩,⟨Z1395,Z5088,Z1395,Z1395⟩,⟨(R Z2159 u44 44),Z6414,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7445 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z715,Z4491,Z715,Z715⟩,⟨(R u93 Z1498 93),(R Z5279 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),Z6660,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,Z7692,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1030,(R (R Z4804 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1789,Z5715,Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z317,(R (R Z3991 u8 8) u72 72),Z317,Z317⟩,⟨(R u93 Z1287 93),(R Z4931 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,(R Z6168 u64 64),Z1967,Z1967⟩,⟨(R u49 Z2902 49),(R (R Z7220 u44 44) u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z542,Z4163,Z542,Z542⟩,⟨Z1419,Z5131,Z1419,Z1419⟩,⟨Z2205,Z6512,Z2205,Z2205⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R (R Z7470 u44 44) u80 80) u108 108),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z789,Z4615,Z789,Z789⟩,⟨(R u93 Z1532 93),Z5352,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6743,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨Z3527,Z7735,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z156,Z3773,Z156,Z156⟩,⟨Z1095,(R (R Z4828 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨Z2734,Z6995,Z2734,Z2734⟩⟩,⟨⟨Z455,(R (R Z4010 u8 8) u72 72),Z455,Z455⟩,⟨Z1336,Z4977,Z1336,Z1336⟩,⟨(R (R u39 Z1998 39) u47 47),Z6272,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2978,Z7309,Z2978,Z2978⟩⟩,⟨⟨Z570,(R Z4230 u79 79),Z570,Z570⟩,⟨Z1442,(R Z5206 u79 79),Z1442,Z1442⟩,⟨Z2241,(R (R Z6574 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3327,Z7520,Z3327,Z3327⟩⟩,⟨⟨Z901,(R (R Z4740 u8 8) u72 72),Z901,Z901⟩,⟨(R u93 Z1580 93),Z5429,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6801,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3572,(R (R Z7769 u44 44) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3653,Z7809,(R u65 Z30 65)⟩,⟨Z980,(R (R (R Z4768 u8 8) u72 72) u79 79),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5525,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z6848,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3874,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1167,(R (R Z4861 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z1869 u108 108),Z6036,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2785,(R Z7078 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z495,(R (R Z4043 u8 8) u72 72),Z495,Z495⟩,⟨Z1376,(R Z5059 u79 79),Z1376,Z1376⟩,⟨(R u109 Z2110 109),Z6368,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7412 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4435,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5249 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R (R Z6630 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,Z7591,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1009,(R (R Z4788 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1751,Z5615,Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z6871,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z283,(R (R Z3976 u8 8) u72 72),Z283,Z283⟩,⟨(R u88 Z1232 88),Z4910,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1946,Z6120,Z1946,Z1946⟩,⟨(R u120 Z2877 120),(R (R Z7154 u44 44) u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z515,Z4116,Z515,Z515⟩,⟨Z1406,Z5095,Z1406,Z1406⟩,⟨Z2171,(R (R Z6422 u44 44) u108 108),Z2171,Z2171⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7453 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4527,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),Z5315,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),Z6676,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3467,(R (R Z7705 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1034 88),(R (R Z4811 u8 8) u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1811,Z5732,Z1811,Z1811⟩,⟨Z2628,(R Z6958 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z3996 u8 8) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1307,Z4939,Z1307,Z1307⟩,⟨Z1972,Z6200,Z1972,Z1972⟩,⟨(R u113 Z2934 113),Z7251,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,Z4184,Z554,Z554⟩,⟨Z1424,Z5141,Z1424,Z1424⟩,⟨(R (R Z2212 u44 44) u47 47),Z6536,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u120 Z3304 120),(R Z7480 u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z798 u8 8),Z4666,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u93 Z1536 93),Z5368,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2475,Z6768,Z2475,Z2475⟩,⟨Z3533,Z7743,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3799,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1116 u24 24),(R (R Z4833 u8 8) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1837,Z5978,Z1837,Z1837⟩,⟨Z2753,Z7013,Z2753,Z2753⟩⟩,⟨⟨Z469,(R (R Z4014 u8 8) u72 72),Z469,Z469⟩,⟨Z1346,Z4995,Z1346,Z1346⟩,⟨Z2030,(R Z6300 u80 80),Z2030,Z2030⟩,⟨Z2991,Z7351,Z2991,Z2991⟩⟩,⟨⟨Z577,Z4276,Z577,Z577⟩,⟨Z1451,(R Z5211 u79 79),Z1451,Z1451⟩,⟨(R u45 Z2306 45),Z6584,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,(R (R Z7539 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z926,(R (R Z4745 u8 8) u72 72),Z926,Z926⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z6810,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3591,(R (R Z7776 u44 44) u108 108),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R (R (R Z7781 u44 44) u64 64) u108 108),(R u65 Z19 65)⟩,⟨Z934,(R (R Z4753 u8 8) u72 72),Z934,Z934⟩,⟨(R (R Z1631 u24 24) u64 64),Z5457,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6817 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,Z3830,Z176,Z176⟩,⟨(R u88 Z1122 88),(R (R Z4842 u8 8) u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1847,Z5996,Z1847,Z1847⟩,⟨(R u120 Z2763 120),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z475,(R (R Z4024 u8 8) u72 72),Z475,Z475⟩,⟨Z1353,Z5006,Z1353,Z1353⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R (R Z6324 u44 44) u80 80) u108 108),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2998 u124 124),(R (R Z7378 u44 44) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z593,Z4331,Z593,Z593⟩,⟨(R Z1464 u124 124),(R Z5224 u79 79),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2314 109),(R Z6600 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u1 Z36 1)⟩,⟨Z988,(R (R (R Z4773 u8 8) u72 72) u79 79),Z988,Z988⟩,⟨Z1712,Z5537,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1179 88),(R (R Z4870 u8 8) u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z1917 109),Z6068,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2817 120),Z7119,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z500,Z4065,Z500,Z500⟩,⟨Z1385,(R Z5066 u79 79),Z1385,Z1385⟩,⟨Z2133,Z6386,Z2133,Z2133⟩,⟨(R u60 Z3054 60),(R Z7435 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z671,Z4451,Z671,Z671⟩,⟨(R u93 Z1491 93),(R Z5259 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),(R (R Z6642 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,(R (R Z7613 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1021 88),(R (R Z4794 u8 8) u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1759,Z5645,Z1759,Z1759⟩,⟨(R u113 Z2602 113),Z6897,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z3982 u8 8) u72 72) u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4919,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1951,Z6138,Z1951,Z1951⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z7169 u64 64),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z524,Z4138,Z524,Z524⟩,⟨Z1411,Z5106,Z1411,Z1411⟩,⟨(R Z2183 u108 108),Z6440,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3195,(R (R (R Z7461 u44 44) u80 80) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z750 u47 47),Z4567,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1508 29),Z5340,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),(R Z6698 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3495,(R (R Z7715 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),(R (R Z4817 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),Z5756,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2673 120),Z6982,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4002 u8 8) u72 72),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1323,Z4955,Z1323,Z1323⟩,⟨(R u39 Z1978 39),Z6220,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2953,(R (R Z7275 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨Z562,(R Z4207 u79 79),Z562,Z562⟩,⟨(R u60 Z1429 60),Z5159,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2233,Z6548,Z2233,Z2233⟩,⟨Z3317,Z7495,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4733 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5383,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z6786 u44 44) u80 80) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3561,(R (R Z7751 u44 44) u108 108),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z7798 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z959,(R (R Z4757 u8 8) u72 72),Z959,Z959⟩,⟨(R u88 Z1643 88),Z5471,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2526 49),Z6839,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z183,Z3860,Z183,Z183⟩,⟨(R u88 Z1133 88),(R (R Z4849 u8 8) u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1857,Z6006,Z1857,Z1857⟩,⟨(R u120 Z2772 120),(R (R Z7046 u44 44) u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z480,(R (R Z4028 u8 8) u72 72),Z480,Z480⟩,⟨Z1357,Z5023,Z1357,Z1357⟩,⟨(R u120 Z2073 120),(R (R Z6346 u64 64) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4364,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5233 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),Z6608,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3384,Z7561,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,(R (R Z7828 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z993,(R (R (R Z4778 u8 8) u72 72) u79 79),Z993,Z993⟩,⟨Z1731,Z5575,Z1731,Z1731⟩,⟨Z2574,(R (R Z6863 u44 44) u108 108),Z2574,Z2574⟩⟩,⟨⟨Z255,Z3883,Z255,Z255⟩,⟨(R u88 Z1183 88),(R (R Z4884 u8 8) u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1927,Z6080,Z1927,Z1927⟩,⟨(R u120 Z2869 120),(R (R Z7130 u44 44) u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z504,Z4087,Z504,Z504⟩,⟨Z1392,Z5076,Z1392,Z1392⟩,⟨Z2156,Z6406,Z2156,Z2156⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7441 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z695,Z4486,Z695,Z695⟩,⟨(R u93 Z1495 93),(R Z5268 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3456,(R Z7622 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1027 88),(R (R Z4801 u8 8) u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1763,Z5666,Z1763,Z1763⟩,⟨(R u113 Z2612 113),(R (R Z6925 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3988 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1278,(R Z4926 u79 79),Z1278,Z1278⟩,⟨Z1962,Z6148,Z1962,Z1962⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z7191 u80 80),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z536,Z4155,Z536,Z536⟩,⟨Z1415,Z5118,Z1415,Z1415⟩,⟨Z2187,Z6504,Z2187,Z2187⟩,⟨Z3207,(R (R Z7467 u64 64) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z783,Z4596,Z783,Z783⟩,⟨(R u93 Z1529 93),Z5345,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,(R Z6712 u64 64),Z2435,Z2435⟩,⟨Z3503,(R Z7732 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z5805,Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z6990,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4007 u8 8) u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1330,Z4968,Z1330,Z1330⟩,⟨(R u39 Z1990 39),(R (R Z6266 u44 44) u108 108),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u60 Z2962 60),(R Z7291 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z566,(R Z4219 u79 79),Z566,Z566⟩,⟨(R u60 Z1433 60),(R Z5196 u79 79),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2238 u108 108),Z6564,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3323,(R (R Z7515 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z883,(R (R Z4737 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1567 29),Z5410,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z6795,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3568,Z7757,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,Z7803,(R u65 Z27 65)⟩,⟨Z970,(R (R Z4762 u8 8) u72 72),Z970,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5492,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z6843,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3866,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1140,(R (R Z4854 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1866 u108 108),Z6020,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2776 120),(R Z7074 u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z489,(R (R Z4032 u8 8) u72 72),Z489,Z489⟩,⟨Z1368,Z5045,Z1368,Z1368⟩,⟨(R u45 Z2089 45),Z6358,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u63 Z3018 63),(R Z7405 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4399,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),(R Z5242 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6620,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,Z7586,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R Z7836 u64 64),(R u1 Z45 1)⟩,⟨Z1003,(R (R Z4785 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1737,Z5603,Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R (R Z6867 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3973 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1228 88),(R (R Z4896 u8 8) u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1940,Z6106,Z1940,Z1940⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7148,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z510,Z4103,Z510,Z510⟩,⟨Z1396,Z5089,Z1396,Z1396⟩,⟨(R Z2160 u44 44),Z6416,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z4506,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5283 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z6664,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3463,Z7697,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1031,(R (R Z4806 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1799,Z5718,Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z6948,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z3992 u8 8) u72 72),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1292 93),(R Z4932 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,Z6180,Z1968,Z1968⟩,⟨(R u113 Z2921 113),Z7221,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,⟨(R u60 Z1420 60),Z5136,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2209,Z6516,Z2209,Z2209⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R (R Z7471 u44 44) u80 80) u108 108),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z790,Z4650,Z790,Z790⟩,⟨(R u93 Z1533 93),Z5354,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2459 u47 47) u64 64),Z6744,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3528,(R Z7740 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z161,Z3774,Z161,Z161⟩,⟨Z1102,(R (R Z4829 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1830,Z5964,Z1830,Z1830⟩,⟨Z2743,(R (R Z7002 u44 44) u108 108),Z2743,Z2743⟩⟩,⟨⟨Z459,(R (R Z4011 u8 8) u72 72),Z459,Z459⟩,⟨Z1343,Z4980,Z1343,Z1343⟩,⟨(R (R u39 Z1999 39) u47 47),Z6278,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2979,(R Z7331 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z571,(R Z4231 u79 79),Z571,Z571⟩,⟨Z1444,(R Z5208 u79 79),Z1444,Z1444⟩,⟨(R u45 Z2298 45),(R (R Z6576 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3331,(R Z7521 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z907,(R (R Z4741 u8 8) u72 72),Z907,Z907⟩,⟨(R u93 Z1581 93),Z5434,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6803,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3575,Z7770,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7811 u64 64),(R u65 Z31 65)⟩,⟨Z983,(R (R (R Z4769 u8 8) u72 72) u79 79),Z983,Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R Z1169 u24 24),(R (R Z4862 u8 8) u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1870 u108 108),Z6050,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2787,(R (R Z7081 u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z496,(R (R Z4044 u8 8) u72 72),Z496,Z496⟩,⟨Z1380,(R Z5060 u79 79),Z1380,Z1380⟩,⟨(R u109 Z2115 109),(R (R Z6374 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7415 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4442,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1486 93),(R Z5251 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R (R Z6632 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,(R (R Z7598 u44 44) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1011 u24 24),(R (R Z4789 u8 8) u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1752,Z5618,Z1752,Z1752⟩,⟨(R u49 Z2588 49),(R Z6873 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z290,(R (R Z3978 u8 8) u72 72),Z290,Z290⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4912,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1947,Z6128,Z1947,Z1947⟩,⟨(R u120 Z2878 120),(R (R Z7155 u44 44) u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z517,(R Z4123 u79 79),Z517,Z517⟩,⟨Z1407,Z5097,Z1407,Z1407⟩,⟨Z2172,(R (R Z6424 u44 44) u108 108),Z2172,Z2172⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7454 u44 44) u80 80) u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z722,Z4531,Z722,Z722⟩,⟨(R u29 Z1504 29),Z5316,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),Z6677,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3469,Z7707,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1035,(R (R Z4813 u8 8) u72 72),Z1035,Z1035⟩,⟨(R Z1812 u103 103),Z5733,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u60 Z2648 60),Z6960,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z3998 u8 8) u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1309,Z4940,Z1309,Z1309⟩,⟨Z1973,Z6204,Z1973,Z1973⟩,⟨Z2942,(R (R Z7258 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z558,(R Z4195 u79 79),Z558,Z558⟩,⟨Z1425,Z5142,Z1425,Z1425⟩,⟨(R (R Z2214 u44 44) u47 47),Z6540,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u120 Z3305 120),(R (R Z7485 u64 64) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4668,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5373,Z1553,Z1553⟩,⟨(R Z2482 u108 108),(R (R Z6772 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3540,(R Z7747 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z165,Z3800,Z165,Z165⟩,⟨(R Z1117 u24 24),(R (R Z4836 u8 8) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1839 u44 44),Z5980,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2754,(R (R Z7016 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z470,(R (R Z4015 u8 8) u72 72),Z470,Z470⟩,⟨Z1347,Z4996,Z1347,Z1347⟩,⟨(R u39 Z2031 39),(R Z6306 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2993 u124 124),(R (R Z7355 u44 44) u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z579,Z4280,Z579,Z579⟩,⟨Z1453,(R Z5215 u79 79),Z1453,Z1453⟩,⟨(R u45 Z2308 45),Z6586,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3339,(R (R Z7546 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z930,(R (R Z4746 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1627 u24 24),Z5445,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2515 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3596,(R (R Z7777 u44 44) u108 108),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31325 ok31325)
