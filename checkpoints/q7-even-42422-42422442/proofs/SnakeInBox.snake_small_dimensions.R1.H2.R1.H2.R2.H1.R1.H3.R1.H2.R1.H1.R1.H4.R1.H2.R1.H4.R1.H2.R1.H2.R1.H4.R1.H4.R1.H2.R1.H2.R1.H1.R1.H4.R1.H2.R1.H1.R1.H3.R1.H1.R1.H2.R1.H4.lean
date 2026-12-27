import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s39122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 8781713103371979554824) (lf 57349)) (node (lf 55528894341157) (lf 1144021519413788718) (lf 1153051258119880742) (lf 55528894341157)) (node (lf 1581121) (lf 918833285130780712) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 1071941932995690510) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7305658333200028598407) (lf 3424597) (lf 675621313871790100) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 963880277192015907) (lf 8781713142954398154832) (lf 11611234469)) (node (lf 48933703852101) (lf 7896125292435443646508) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 15838961772) (lf 7986798663) (lf 7986798663))) (node (node (lf 114358739894408) (lf 3408255) (lf 1153051257046138902) (lf 114358739894408)) (node (lf 103916265447589) (lf 7527046284777389129752) (lf 103916265447589) (lf 103916265447589)) (node (lf 5033746447) (lf 7896161325630509187124) (lf 5033746447) (lf 5033746447)) (node (lf 202317522370640) (lf 1044942876092203076) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 819738705199775878) (lf 963856087935901724) (lf 134155988795496) (lf 819738705199775878)) (node (lf 12416639129) (lf 9371720694350722990108) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 698140414741495816) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089087) (lf 82472499068936) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3408175) (lf 8707601870102859120652) (lf 1204363)) (node (lf 30239724199943) (lf 1008905279020490804) (lf 1062950674377670712) (lf 30239724199943)) (node (lf 680003) (lf 1144019866924613672) (lf 680003) (lf 680003)) (node (lf 942183) (lf 891797948303196180) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 3490139) (lf 936830092259754004) (lf 1138699)) (node (lf 11142328850567594852366) (lf 1008918473160097859) (lf 9003083094431732973676) (lf 11142328850567594852366)) (node (lf 128107132035269) (lf 9371756733043346669614) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 891802896575283236) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 15944596496389) (lf 819738699561877528) (lf 114360350015526) (lf 15944596496389)) (node (lf 31339772796967) (lf 7527082313574408159256) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 9371846809433940754486) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662549) (lf 1130534361642156102) (lf 16443662549) (lf 16443662549))) (node (node (lf 48932092846089) (lf 98960543219752) (lf 8707610890496253411364) (lf 48932092846089)) (node (lf 2056381) (lf 9371756723147742019612) (lf 2056381) (lf 2056381)) (node (lf 53332287332377) (lf 85221278679048) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304291655872) (lf 135249057988616) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 7305586271203111387150) (lf 4630814725)) (node (lf 22542605918217) (lf 963877534855512118) (lf 8560226106682844512324) (lf 22542605918217)) (node (lf 117111478853765) (lf 7084333445201925619756) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 16845553686) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 3309929) (lf 135249997512726) (lf 95118293049483)) (node (lf 1581231) (lf 1008923977362178134) (lf 1581231) (lf 1581231)) (node (lf 1053954476615417994) (lf 8265042160611307880494) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 892973) (lf 1130512369261789222) (lf 892973) (lf 892973))) (node (node (lf 99516339658901) (lf 963877532842246168) (lf 135252279214136) (lf 99516339658901)) (node (lf 101717107859607) (lf 7822320290746845429784) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 8265060184905422045248) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 138004279394392) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269907) (lf 139648916504616) (lf 8707908128071660404772) (lf 1269907)) (node (lf 532541) (lf 9371846795140289593372) (lf 532541) (lf 532541)) (node (lf 1827019) (lf 1130485979237498892) (lf 1827019) (lf 1827019)) (node (lf 3383707) (lf 1153012773199069192) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 8781388847497343172622) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 954870336271843392) (lf 9076734941847163109446) (lf 90068884478223274941366282)) (node (lf 1035945575462789314) (lf 7527091331768779194412) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241477) (lf 11007123492) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154239499) (lf 3252619) (lf 8707691947592964833302) (lf 3154239499)) (node (lf 64324987412517) (lf 8264843990133075312664) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510062301381) (lf 8264961099116549947444) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 936849887965347896) (lf 8523735087) (lf 8523735087))) (node (node (lf 3691192343) (lf 878300893853155356) (lf 134153707094086) (lf 3691192343)) (node (lf 31339772813353) (lf 864776894657396764) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653364884) (lf 9371909869724328706120) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443580601) (lf 1130537662861443182) (lf 16443580601) (lf 16443580601))) (node (node (lf 19193643030) (lf 1008900880973791267) (lf 8781532975879558823974) (lf 19193643030)) (node (lf 4362592303) (lf 918828887084204072) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 1107970729880502284) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 8560181037701221892104) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 1153055654153191432) (lf 286739)) (node (lf 88255274414894044026257412) (lf 864790095440904244) (lf 8707746009480191049784) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 1144013269854748712) (lf 175926223028284) (lf 175926223028284)) (node (lf 141302345490641) (lf 140747891392526) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9740205152082650513412) (lf 3424599) (lf 101165002326036) (lf 9740205152082650513412)) (node (lf 11611185293) (lf 1008916274136809539) (lf 1153055658985029712) (lf 11611185293)) (node (lf 48933166948361) (lf 8265096202707324796972) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 16375832692) (lf 16577798375) (lf 16577798375))) (node (node (lf 10109185075051545919507) (lf 3539327) (lf 108862657576996) (lf 10109185075051545919507)) (node (lf 134702591025317) (lf 9371720692151699734552) (lf 134702591025317) (lf 134702591025317)) (node (lf 1504262754050588686) (lf 9371909858729212428340) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7852679251) (lf 1130534361507938372) (lf 7852679251) (lf 7852679251))) (node (node (lf 963870386017198214) (lf 1008895937198424092) (lf 134156257230956) (lf 963870386017198214)) (node (lf 12953526425) (lf 7379481341585722294300) (lf 12953526425) (lf 12953526425)) (node (lf 999917328870719638) (lf 738675560167014408) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1720444884563640382) (lf 8559964864919107715080) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597587) (lf 3391797) (lf 7674674273965792755724) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1144013269854871604) (lf 8707908139066776682552) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 1008916274136809512) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 137998642118676) (lf 1892581) (lf 1892581))) (node (node (lf 2885804043) (lf 3408225) (lf 1153055654958497812) (lf 2885804043)) (node (lf 16040452267) (lf 1144026468625399884) (lf 16040452267) (lf 16040452267)) (node (lf 1044949476249747652) (lf 7822239238048180518958) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925227) (lf 1044925283906158628) (lf 1925227) (lf 1925227))) (node (node (lf 29139004465157) (lf 878307490654584856) (lf 130853024677926) (lf 29139004465157)) (node (lf 65424767508503) (lf 7084369463003828371480) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 7896161326730020814902) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443416757) (lf 140750777180230) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330573028832560971784) (lf 105564055535656) (lf 8560118002699601379364) (lf 10330573028832560971784)) (node (lf 2056383) (lf 8264961085922410414108) (lf 2056383) (lf 2056383)) (node (lf 12691792317210438565912) (lf 1130533257969762312) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3219847) (lf 738665111585325064) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 91268994875406) (lf 13221568645)) (node (lf 57727112241161) (lf 1144014371850010678) (lf 1062957271447437380) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 7895990184446622285868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 1130511268676403222) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988677) (lf 3408241) (lf 738672808166719510) (lf 11610988677)) (node (lf 3691421747) (lf 1144031966183538774) (lf 3691421747) (lf 3691421747)) (node (lf 44535388872717) (lf 8265060175009817395246) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 1044926383417786406) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136316053) (lf 1143997876691820568) (lf 13154058308) (lf 117110136316053)) (node (lf 135801968418983) (lf 7896125281440327368728) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610133) (lf 9371900858127027437632) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310323415) (lf 134150821412952) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1279072875734867980) (lf 810742495423397932) (lf 9003074047650059616292) (lf 1279072875734867980)) (node (lf 4094009373) (lf 9371864809538799108124) (lf 4094009373) (lf 4094009373)) (node (lf 2056403) (lf 1130504670935449612) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 8560117987306438590472) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 1153029266276384782) (lf 4764917767)) (node (lf 11745452171) (lf 1008911880586788928) (lf 140750776631366) (lf 11745452171)) (node (lf 1035945575395639430) (lf 7379562415175108132908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 12349300792) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222795) (lf 3449251) (lf 891795195497594902) (lf 11745222795)) (node (lf 64325255864357) (lf 810731499300388888) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886822541) (lf 7822284277342989189172) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 1044936279022436408) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838659603) (lf 864776894657355804) (lf 127557308317776) (lf 5838659603)) (node (lf 31339772715033) (lf 963856087935942684) (lf 31339772715033) (lf 31339772715033)) (node (lf 1761367) (lf 9371900864724097204300) (lf 1761367) (lf 1761367)) (node (lf 140753999134904) (lf 1130538762775740532) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 319523) (lf 1144008874291871788) (lf 1153030367398641702) (lf 319523)) (node (lf 516151) (lf 1144008871808172072) (lf 516151) (lf 516151)) (node (lf 15101305045) (lf 738675560569667598) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 8560226073697495678984) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 101164465455116) (lf 1138821)) (node (lf 1026915284114751620) (lf 900827139937992756) (lf 8707755016679445807160) (lf 1026915284114751620)) (node (lf 17248559295) (lf 954863182198259752) (lf 17248559295) (lf 17248559295)) (node (lf 140752589668572) (lf 738675560972320788) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10268778631) (lf 3211609) (lf 9932832788) (lf 10268778631)) (node (lf 15906218125) (lf 1144024264971190339) (lf 1099008059235991640) (lf 15906218125)) (node (lf 57729796874249) (lf 9371954890327439704108) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 2097307) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 89620398538776) (lf 129753378816036) (lf 12013723795)) (node (lf 134702322458773) (lf 7379481339386699038744) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223437) (lf 7822284278442500816950) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 1130538759554515012) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301653) (lf 1144000075715338268) (lf 135255903092846) (lf 31337759301653)) (node (lf 516147) (lf 8264925057125391384604) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 828747552714588168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106302) (lf 101164197019656) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 936825694213242892) (lf 1409359877)) (node (lf 127005875364007) (lf 900819985864613942) (lf 9076870042139403075640) (lf 127005875364007)) (node (lf 46734412128261) (lf 1008918473160097832) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 1071941933398343700) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932939) (lf 3539297) (lf 107762206408726) (lf 42333143932939)) (node (lf 12819226767) (lf 963886881576763476) (lf 12819226767) (lf 12819226767)) (node (lf 1044949476249731208) (lf 7379562416274619760686) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 1130537657895387172) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840614172431630340) (lf 918823944382414872) (lf 107764488110136) (lf 83418980840614172431630340)) (node (lf 93694038668630720082395158) (lf 7896026202248525037592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704933395) (lf 9371954895824997842998) (lf 5704933395) (lf 5704933395)) (node (lf 69826975260727) (lf 1130531063778312272) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 101715094446217) (lf 112155286634531) (lf 1153029267752779812) (lf 101715094446217)) (node (lf 1400987) (lf 7822284264148849655836) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 1130537656016338952) (lf 761931) (lf 761931)) (node (lf 3318163) (lf 1153011673687425032) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 114358739402766) (lf 11074183301)) (node (lf 57728185999369) (lf 900825489529700416) (lf 8781713136357328388164) (lf 57728185999369)) (node (lf 1630279) (lf 7379508371979579588652) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 137998776336406) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758734477) (lf 3178869) (lf 1153011674626949142) (lf 13758734477)) (node (lf 12148170899) (lf 702645107438092312) (lf 12148170899) (lf 12148170899)) (node (lf 100344237589254090412032012) (lf 9371900848231422787630) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833036972) (lf 1130534359494672422) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117110136283269) (lf 107212853018652) (lf 134153572876356) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 8265096191712208519192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 7822338331533634011208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249001717) (lf 1071984265065775208) (lf 17249001717) (lf 17249001717))) (node (node (lf 846763051944411276) (lf 864785697394393132) (lf 1153056755543883812) (lf 846763051944411276)) (node (lf 12953559213) (lf 8265105201110486532124) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 85221547114508) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244301) (lf 1153022668803866632) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 1107963581578280974) (lf 11208302727)) (node (lf 1417261) (lf 1144019869408149568) (lf 1153052359779008582) (lf 1417261)) (node (lf 57729259987013) (lf 8265006130714777223212) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 13288824902) (lf 1892455) (lf 1892455))) (node (node (lf 1171597) (lf 3391869) (lf 1044917583902081046) (lf 1171597)) (node (lf 93091568025198314593337380) (lf 918817891967893528) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132620) (lf 7527172400960118521908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017663150) (lf 1130534360702631992) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 84023517546404981246148614) (lf 900805692213452828) (lf 15570108504) (lf 84023517546404981246148614)) (node (lf 35737953443865) (lf 6641602571436743295004) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426915254295) (lf 9371909876321398472788) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089211) (lf 76974940848136) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 864786790262095907) (lf 1071947978161979430) (lf 1368227)) (node (lf 1040447) (lf 918829986595848232) (lf 1040447) (lf 1040447)) (node (lf 14832803997) (lf 1130504671069667342) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 1044909887320686600) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 127552744914956) (lf 1138823)) (node (lf 30239724216359) (lf 954862082686738484) (lf 8560226100085774745656) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 918839882200645672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 828747553519894548) (lf 843877) (lf 843877))) (node (node (lf 13490004101) (lf 3359067) (lf 134150351650836) (lf 13490004101)) (node (lf 25841409253391) (lf 954875284275494988) (lf 8781713156148537688168) (lf 25841409253391)) (node (lf 110514274869385) (lf 7527082325669036064814) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 828752501791981604) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 783715955561054232) (lf 17181212708) (lf 1220629)) (node (lf 9002839869819446395028) (lf 8264925054926368129048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794705) (lf 7527172402059630149686) (lf 794705) (lf 794705)) (node (lf 7852679253) (lf 1044943975603830854) (lf 7852679253) (lf 7852679253))) (node (node (lf 48932092846103) (lf 95660598951971) (lf 17181884534) (lf 48932092846103)) (node (lf 1564861) (lf 7527082315773431414812) (lf 1564861) (lf 1564861)) (node (lf 53332287348809) (lf 891797947497889800) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249067233) (lf 127552476479496) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483134469) (lf 3309881) (lf 9003074034455920082956) (lf 2483134469)) (node (lf 1035923583015338118) (lf 954863187500105782) (lf 8560181070686570725444) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 1144031961552699432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1107970730417373204) (lf 1892515) (lf 1892515))) (node (node (lf 9887797121270128132100) (lf 3309923) (lf 127553416003606) (lf 9887797121270128132100)) (node (lf 131403384938639) (lf 1144030862041055299) (lf 131403384938639) (lf 131403384938639)) (node (lf 614411) (lf 8265006131814288850990) (lf 614411) (lf 614411)) (node (lf 893035) (lf 1130504672680280102) (lf 893035) (lf 893035))) (node (node (lf 99516339626131) (lf 954846689523949592) (lf 127555697705016) (lf 99516339626131)) (node (lf 135802102669491) (lf 7822284261949826400280) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309215443) (lf 8265042170506912530496) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 1130538760359821392) (lf 16577880279) (lf 16577880279))) (node (node (lf 828746454143238280) (lf 117660831105064) (lf 1153030367264423972) (lf 828746454143238280)) (node (lf 1548349) (lf 7527172387765978988572) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 140754333794312) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 8560036922513145774088) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3227973) (lf 130851414065166) (lf 1105927)) (node (lf 3020251147) (lf 918839882200670272) (lf 936857580050448454) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 8264952087519248678956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 1071941933532561430) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980775231620) (lf 3309941) (lf 8560036930209727168534) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 7084252369413516525592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114897932) (lf 7084369478396991160372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735147) (lf 882806692436803640) (lf 8523735147) (lf 8523735147))) (node (node (lf 7822230218758660702340) (lf 783715955829489692) (lf 13288276038) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 9371954879332323426328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 7896161336625625464904) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249001657) (lf 1130538761970434152) (lf 17249001657) (lf 17249001657))) (node (node (lf 8117414155484147122316) (lf 954857684640038947) (lf 8560118003799113007142) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 810742494416699432) (lf 12684992669) (lf 12684992669)) (node (lf 794717) (lf 1130533258238197772) (lf 794717) (lf 794717)) (node (lf 3277077) (lf 8707745983091911983112) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 9003083042754686468110) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 918844288233209928) (lf 1107999865461997648) (lf 11068532865973856059428)) (node (lf 44535120453641) (lf 7896107278036934131756) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 1269848) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155209) (lf 3506557) (lf 8707908120375079010326) (lf 1155209)) (node (lf 101716973740197) (lf 1143997876691861528) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449747527) (lf 7822338320538517733428) (lf 7449747527) (lf 7449747527)) (node (lf 7449944145) (lf 1130512371275055172) (lf 7449944145) (lf 7449944145))) (node (node (lf 118207768879239) (lf 918841536836894748) (lf 16509747288) (lf 118207768879239)) (node (lf 101717107974297) (lf 7527046286976412385308) (lf 101717107974297) (lf 101717107974297)) (node (lf 12617969311018801217558) (lf 698136016694919176) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 208914994790460) (lf 81372987424776) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 29140078370853) (lf 1008901980485607470) (lf 8781695105466144456742) (lf 29140078370853)) (node (lf 12819292335) (lf 1144009971319816232) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 137998239465486) (lf 17114603743) (lf 17114603743)) (node (lf 3473695) (lf 8707908112678497615880) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 9003074032256896827400) (lf 155655)) (node (lf 88255274414894044227608610) (lf 819754099167117364) (lf 1153052357631524902) (lf 88255274414894044227608610)) (node (lf 1441187619047702584) (lf 954862082686615592) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802136) (lf 1130534357884059662) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1122313) (lf 3539285) (lf 8707538824106122330132) (lf 1122313)) (node (lf 11611234445) (lf 963880277192015939) (lf 9003074071839315427408) (lf 11611234445)) (node (lf 57729796874309) (lf 8265060173910305767468) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 16846258284) (lf 7986798631) (lf 7986798631))) (node (node (lf 1204243) (lf 3441023) (lf 91270471270436) (lf 1204243)) (node (lf 103916265447573) (lf 7822194189957278826520) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449665551) (lf 8265096207105371308084) (lf 7449665551) (lf 7449665551)) (node (lf 202317522337872) (lf 1130531062973005892) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 963853893275631750) (lf 963859940924637212) (lf 135255500439656) (lf 963853893275631750)) (node (lf 106115288703129) (lf 6641611578635998052380) (lf 106115288703129) (lf 106115288703129)) (node (lf 122609976533143) (lf 1130485978969063432) (lf 122609976533143) (lf 122609976533143)) (node (lf 210015244697710) (lf 6789077433839769534472) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 1335435) (lf 3457327) (lf 1153011673955860492) (lf 1335435)) (node (lf 56628540203047) (lf 1008913530995081268) (lf 1098979471933505592) (lf 56628540203047)) (node (lf 1614019) (lf 918844280247222312) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 1130512368053829652) (lf 843843) (lf 843843))) (node (node (lf 1006739467) (lf 3539291) (lf 1062930883168370708) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 1008918479804039244) (lf 1153052362329145452) (lf 11142328850567594819598)) (node (lf 114912455598217) (lf 7084369475098456277038) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 1130512369127571492) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004497941) (lf 878301993096364056) (lf 11140792358) (lf 29139004497941)) (node (lf 34638441930791) (lf 7896017195049270280216) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432137) (lf 7822338321638029361206) (lf 14027432137) (lf 14027432137)) (node (lf 16443662517) (lf 1130537660177088582) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330428896601853558792) (lf 107214463729704) (lf 9002758795676143108132) (lf 10330428896601853558792)) (node (lf 1564851) (lf 7084369465202851627036) (lf 1564851) (lf 1564851)) (node (lf 48933972287513) (lf 137997836812296) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 17180983304) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 675618015336906766) (lf 9463472261)) (node (lf 57727112241189) (lf 1008906383028650038) (lf 8707800059272789360708) (lf 57727112241189)) (node (lf 125908377247941) (lf 7379481350381815316524) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 738675561106538518) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093899) (lf 3342697) (lf 17181098006) (lf 112710479093899)) (node (lf 1581229) (lf 1144031961552699427) (lf 1581229) (lf 1581229)) (node (lf 1679437) (lf 9371846805035894243374) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1130517866820010022) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525703317) (lf 1008895936929988632) (lf 17181376568) (lf 117108525703317)) (node (lf 135802102669479) (lf 8265042148516679974936) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158293) (lf 9371864829330008408128) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 138004547862616) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 139651063988264) (lf 9003056033251550101540) (lf 1269899)) (node (lf 4094074925) (lf 7822338307344378200092) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 10403020812) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 7305739390291907379208) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 1153011674090078222) (lf 1543626759)) (node (lf 11745468587) (lf 963875879145463872) (lf 1153035867104346182) (lf 11745468587)) (node (lf 963880284776317062) (lf 7896026213243641315372) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 16845668388) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154239495) (lf 3277175) (lf 8781478923887937257494) (lf 3154239495)) (node (lf 64324987412501) (lf 9371648634557661675544) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306155323589) (lf 9371765743541136310324) (lf 130306155323589) (lf 130306155323589)) (node (lf 909359) (lf 1130517868027969592) (lf 909359) (lf 909359))) (node (node (lf 5838675991) (lf 819744752848519196) (lf 135253218738246) (lf 5838675991)) (node (lf 31339772813337) (lf 900805692213231644) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098995421161226388) (lf 9371954905720602493000) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248886969) (lf 1108016360619688046) (lf 17248886969) (lf 17248886969))) (node (node (lf 19193643022) (lf 1008900885470511148) (lf 1153029267886997542) (lf 19193643022)) (node (lf 532543) (lf 954857684640038952) (lf 532543) (lf 532543)) (node (lf 761933) (lf 698139315632504846) (lf 761933) (lf 761933)) (node (lf 3408153) (lf 8707754990291166740488) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 82472767504396) (lf 548883)) (node (lf 125906229502117) (lf 878307492533633076) (lf 9002893914660080746552) (lf 125906229502117)) (node (lf 175926223028280) (lf 864791188308672552) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345474257) (lf 698140415546802196) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 79791760605869319544422404) (lf 3473751) (lf 107762072190996) (lf 79791760605869319544422404)) (node (lf 15906218149) (lf 1008916280780783688) (lf 1062977062656868440) (lf 15906218149)) (node (lf 57729259970569) (lf 9371900847131911159852) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 16846323828) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 734172511369134104) (lf 114360215797796) (lf 10134659219)) (node (lf 134702591025301) (lf 6641611576436974796824) (lf 134702591025301) (lf 134702591025301)) (node (lf 1504262754050555918) (lf 9371954894725486215220) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16577896691) (lf 1098986071620747332) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 1008892084880957468) (lf 135255768875116) (lf 963870385950048390)) (node (lf 864792845495992472) (lf 7527055294175667142684) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108007568553951382) (lf 1130493675550572552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304358953199) (lf 8707538817509052563464) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 8707691942095406694412) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1144021519816441908) (lf 1153049060304551992) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1144024264971190312) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1044920335634071572) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3440993) (lf 90170020102166) (lf 9597722763)) (node (lf 12819226791) (lf 963886874261880867) (lf 12819226791) (lf 12819226791)) (node (lf 936859236700815496) (lf 7896026214343152943150) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 1130533259848810532) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509573) (lf 900803493189935128) (lf 134151559610406) (lf 46731190509573)) (node (lf 65424633258023) (lf 7379517368183718068248) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 8265096208204882935862) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 140754334302278) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 84122774184073) (lf 109962102112296) (lf 8707691955289546227748) (lf 84122774184073)) (node (lf 1466539) (lf 9371765730346996776988) (lf 1466539) (lf 1466539)) (node (lf 12691760790363645214744) (lf 1071941932593037320) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260675) (lf 8560027915313891016712) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 101164599672846) (lf 10000375941)) (node (lf 31338833158153) (lf 1144014369366499382) (lf 1071964470836396100) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 8264925065921484406828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 891797948437413910) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758472325) (lf 3457393) (lf 8560027923010472411158) (lf 13758472325)) (node (lf 3557187603) (lf 1144037459110920227) (lf 3557187603) (lf 3557187603)) (node (lf 59928820162573) (lf 9371864819434403758126) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233612) (lf 1130531060959739942) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 99516339626117) (lf 1144003925751349272) (lf 127556503011396) (lf 99516339626117)) (node (lf 105015642742935) (lf 8265060162915189489688) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 8265105220901695832128) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310323383) (lf 138005084799064) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164998020038557708) (lf 878300894926897196) (lf 1153051257985663012) (lf 10478164998020038557708)) (node (lf 499757) (lf 7896161312436369653788) (lf 499757) (lf 499757)) (node (lf 1728667) (lf 882790748511567884) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 8707691939896383438856) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 891790797451083790) (lf 4765048839)) (node (lf 15772016811) (lf 1008911876090257472) (lf 8707908146763358076998) (lf 15772016811)) (node (lf 1646665) (lf 7527136367765052981292) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 16845832248) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 3187075) (lf 8560181045397803286550) (lf 11745222791)) (node (lf 64325255864341) (lf 819738698689347608) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132676) (lf 7896071253637961613364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663206) (lf 1130531062167699512) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3691175943) (lf 864780749122306076) (lf 129756331606096) (lf 3691175943)) (node (lf 35737953542185) (lf 1008892084880736284) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106587207) (lf 9371909871923351961676) (lf 48934106587207) (lf 48934106587207)) (node (lf 135256306679992) (lf 140754334679156) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 352291) (lf 810743593928343587) (lf 8560226090190170095654) (lf 352291)) (node (lf 8523341879) (lf 819750793317302312) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 1130493675953225742) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 8707800026287440527368) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 107761535320076) (lf 1204357)) (node (lf 1026919682161262724) (lf 918833290969448500) (lf 9002902921859335503928) (lf 1026919682161262724)) (node (lf 12953559225) (lf 963870381587218472) (lf 12953559225) (lf 12953559225)) (node (lf 1153045214564942032) (lf 1130493676355878932) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13490004103) (lf 3277145) (lf 127553281785876) (lf 13490004103)) (node (lf 130303739076749) (lf 1144024269602144328) (lf 140753326932056) (lf 130303739076749)) (node (lf 57730333745161) (lf 6715425586424339398702) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 2097403) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 774702701744513048) (lf 130852890460196) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 7527055291976643887128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 663629) (lf 7896071254737473241142) (lf 663629) (lf 663629)) (node (lf 16309182643) (lf 1130517868967493702) (lf 16309182643) (lf 16309182643))) (node (node (lf 48929945346069) (lf 1144021518205829148) (lf 17181818990) (lf 48929945346069)) (node (lf 516139) (lf 9371729701549977747484) (lf 516139) (lf 516139)) (node (lf 53332287348821) (lf 1130504670667014152) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099733975230) (lf 107761266884616) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483101701) (lf 3178809) (lf 8707800028486463782924) (lf 2483101701)) (node (lf 127005875298439) (lf 900827140072210486) (lf 1153052358839484472) (lf 127005875298439)) (node (lf 97926090784102505085681668) (lf 1144026463994478632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 1130534358286712852) (lf 1925351) (lf 1925351))) (node (node (lf 42333143932933) (lf 3162467) (lf 108861718052886) (lf 42333143932933)) (node (lf 16040583343) (lf 1008922871206674499) (lf 16040583343) (lf 16040583343)) (node (lf 1663051) (lf 7527136368864564609070) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1130538757407031332) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657363) (lf 918817891968114712) (lf 108863999754296) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 8264961083723387158552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150867) (lf 7527172407557188288576) (lf 14430150867) (lf 14430150867)) (node (lf 69826975031351) (lf 1130533262801600592) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 828746454143238280) (lf 112163272884264) (lf 891802892078989348) (lf 828746454143238280)) (node (lf 2056363) (lf 7896071240443822080028) (lf 2056363) (lf 2056363)) (node (lf 190221686292554) (lf 1107970729612066824) (lf 190221686292554) (lf 190221686292554)) (node (lf 3326211) (lf 6789149491433807593480) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 9530179598) (lf 13221666949)) (node (lf 10920940896786378440740) (lf 900825483422752832) (lf 1153051260133146692) (lf 10920940896786378440740)) (node (lf 5839069255) (lf 7527082324569524437036) (lf 5839069255) (lf 5839069255)) (node (lf 7315693637) (lf 1044920335768289302) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3195253) (lf 6789149499130388987926) (lf 95118293049477)) (node (lf 16308936883) (lf 6346382606463792283672) (lf 16308936883) (lf 16308936883)) (node (lf 100344827885064449117683724) (lf 8265105211006091182126) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 1130537658029604902) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6641530511650192507012) (lf 774708756574732316) (lf 135253084520516) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 9371900836136794882072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726246480931749908) (lf 7896125307828606435400) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896681) (lf 1130534363923857512) (lf 16577896681) (lf 16577896681))) (node (node (lf 990878240020267148) (lf 900814488306286627) (lf 7305739406784581795878) (lf 990878240020267148)) (node (lf 12953559197) (lf 9371909845535072895004) (lf 12953559197) (lf 12953559197)) (node (lf 1810525) (lf 137998105247756) (lf 1810525) (lf 1810525)) (node (lf 3522835) (lf 7674728314962298044424) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 1153049057485979662) (lf 13355786375)) (node (lf 24741897609229) (lf 1144019866924638272) (lf 1153055658313941062) (lf 24741897609229)) (node (lf 40136939708425) (lf 9371810775139363586092) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 16845946950) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171593) (lf 3416479) (lf 1062931982679998486) (lf 1171593)) (node (lf 93091568025198314593337364) (lf 954846689523728408) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 7822320306140008218676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017630382) (lf 1130537659237564472) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 100615582834835) (lf 900827138327379996) (lf 15838576728) (lf 100615582834835)) (node (lf 11511025036863824265240) (lf 6715389547731715719196) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 65426781003799) (lf 9371954912317672259668) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056435) (lf 8707493781512778776584) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 864786796906020910) (lf 1107976775717814310) (lf 1400995)) (node (lf 12953575607) (lf 954858784151683112) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 882790748645785614) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 1062924286098604040) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 129751768203276) (lf 1204359)) (node (lf 25841275035655) (lf 963869287243235380) (lf 8707800052675719594040) (lf 25841275035655)) (node (lf 565315) (lf 954868679756480552) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1130504671472320532) (lf 942181) (lf 942181))) (node (node (lf 110511187370117) (lf 3391835) (lf 135249863294996) (lf 110511187370117)) (node (lf 61026049777679) (lf 963882476215304259) (lf 1153051262549065832) (lf 61026049777679)) (node (lf 128107132035271) (lf 7822230230848925761582) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 1130504672546062372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944596496403) (lf 783709902542848024) (lf 101166210285606) (lf 15944596496403)) (node (lf 9002857884217955877012) (lf 9371729699350954491928) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436448841) (lf 7822320307239519846454) (lf 5436448841) (lf 5436448841)) (node (lf 7852679221) (lf 1130531063107223622) (lf 7852679221) (lf 7852679221))) (node (node (lf 31337759285257) (lf 95668450738216) (lf 6789149506826970382372) (lf 31337759285257)) (node (lf 1548467) (lf 7822230220953321111580) (lf 1548467) (lf 1548467)) (node (lf 53332287348761) (lf 1130512367248523272) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249067201) (lf 129751499767816) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 1153051256375050252) (lf 4630618117)) (node (lf 1035927981061849222) (lf 954863182198366262) (lf 8707755023276515573828) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 1144037459110920232) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1130538756333289492) (lf 1990891) (lf 1990891))) (node (node (lf 10537246859) (lf 3178857) (lf 129752439291926) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 1144030866671910996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 9371810776238875213870) (lf 15772262603) (lf 15772262603)) (node (lf 893029) (lf 882796796832153638) (lf 893029) (lf 893029))) (node (node (lf 117108525670547) (lf 954870333587488792) (lf 129754720993336) (lf 117108525670547)) (node (lf 105015777091751) (lf 7896071238244798824472) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 9371846814931498893376) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 140751448268880) (lf 16577880247) (lf 16577880247))) (node (node (lf 101165338640520) (lf 123156241842216) (lf 1062939679261392932) (lf 101165338640520)) (node (lf 4362575925) (lf 7822320292945868685340) (lf 4362575925) (lf 4362575925)) (node (lf 2056413) (lf 1130481581190922252) (lf 2056413) (lf 2056413)) (node (lf 3482023) (lf 8707610875103090622472) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 135249460641806) (lf 1006706695)) (node (lf 7181017131) (lf 918841539252813888) (lf 8560226107782356140102) (lf 7181017131)) (node (lf 127008023060679) (lf 9371756731943835041836) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 1098963531296833558) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3342709) (lf 8707610882799672016918) (lf 1171471)) (node (lf 1482805) (lf 7379400274593406222360) (lf 1482805) (lf 1482805)) (node (lf 114912724082885) (lf 7379517383576880857140) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 1130511270958104632) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822230220957683957892) (lf 783712101566103580) (lf 127556637229126) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 774704900767809564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 8265096218100487585864) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798329) (lf 140754334580840) (lf 16577798329) (lf 16577798329))) (node (node (lf 4228046863) (lf 954857689941966892) (lf 8707691956389057855526) (lf 4228046863)) (node (lf 864795044384964764) (lf 819749693805658152) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510321693) (lf 1130534357749841932) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 1153029265873731592) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 1153052356020912142) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 954873083104755784) (lf 140751447720016) (lf 11068532857727317475340)) (node (lf 57730333745223) (lf 8265042159511796252716) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 2056280) (lf 7986864231) (lf 7986864231))) (node (node (lf 14026907785) (lf 3539325) (lf 9076843001849941131286) (lf 14026907785)) (node (lf 101716973740181) (lf 6420241640352802766872) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436399631) (lf 7896125296833490157620) (lf 5436399631) (lf 5436399631)) (node (lf 7315726417) (lf 1130517868833275972) (lf 7315726417) (lf 7315726417))) (node (node (lf 118209782161559) (lf 954852741669879836) (lf 2097240) (lf 118209782161559)) (node (lf 12416639157) (lf 7822194192156302082076) (lf 12416639157) (lf 12416639157)) (node (lf 12618104419557713788950) (lf 1130481580922486792) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 208914994659388) (lf 666607517547266056) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 24741763391493) (lf 1008913530592428078) (lf 9003056034351061729318) (lf 24741763391493)) (node (lf 17114325175) (lf 819754091852234792) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 1044920335231418382) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 8781695088973470040072) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548871) (lf 3309861) (lf 1153051256106614792) (lf 548871)) (node (lf 88255274378863047984037892) (lf 819754092724666420) (lf 1153055656166457382) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 963869282075574312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802128) (lf 1098963530759962638) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 40134926082057) (lf 3359063) (lf 90169885884436) (lf 40134926082057)) (node (lf 15906218155) (lf 963880284506996808) (lf 1153051260938453072) (lf 15906218155)) (node (lf 44535120437257) (lf 9371864818334892130348) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 15973179502) (lf 6912794663) (lf 6912794663))) (node (node (lf 1543675923) (lf 3473791) (lf 101166076067876) (lf 1543675923)) (node (lf 134702859493557) (lf 7895981166252251250712) (lf 134702859493557) (lf 134702859493557)) (node (lf 1504262754050588742) (lf 9371900851529957670964) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 202317388120144) (lf 1130533261996294212) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 963870386017198226) (lf 963856087936163868) (lf 17181769832) (lf 963870386017198226)) (node (lf 12953526453) (lf 6715398554930970476572) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 10402988040) (lf 135804116066455) (lf 135804116066455)) (node (lf 210015244697662) (lf 7305586267904576503816) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 1597579) (lf 3506479) (lf 8707610877302113878028) (lf 1597579)) (node (lf 56628003266567) (lf 1144013269854748707) (lf 1107986671322464312) (lf 56628003266567)) (node (lf 1630403) (lf 954873077803057192) (lf 1630403) (lf 1630403)) (node (lf 942147) (lf 1130517865612050452) (lf 942147) (lf 942147))) (node (node (lf 2885787659) (lf 3318163) (lf 140747421188116) (lf 2885787659)) (node (lf 11745452199) (lf 1144026466477916236) (lf 1153055660864077932) (lf 11745452199)) (node (lf 128106595131529) (lf 7379517380278345973806) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 90170356072484) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190542357) (lf 864780748853870616) (lf 127554489745446) (lf 46731190542357)) (node (lf 31339772698647) (lf 8264952076524132401176) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206733) (lf 7896125297933001785398) (lf 15101206733) (lf 15101206733)) (node (lf 16443547861) (lf 1107994370387132486) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573028832560988180) (lf 100066497314856) (lf 1153012775078117412) (lf 10330573028832560988180)) (node (lf 1564843) (lf 7379517370382741323804) (lf 1564843) (lf 1564843)) (node (lf 53332287234073) (lf 1044920334828765192) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 9076473702282449567758) (lf 10000343173)) (node (lf 31338833174537) (lf 1008906378532118582) (lf 1153035866970128452) (lf 31338833174537)) (node (lf 117111747289221) (lf 7527055302971760164908) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1130493676490096662) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835723) (lf 3285391) (lf 6789140491931134230550) (lf 112711552835723)) (node (lf 12886327468) (lf 1144031964036055126) (lf 12886327468) (lf 12886327468)) (node (lf 42336231399437) (lf 7822338317239982850094) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 91269867700262) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516071190661) (lf 1008889885857701912) (lf 108864805060676) (lf 99516071190661)) (node (lf 135802102669463) (lf 9371846792941266337816) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610181) (lf 7896161332227578953792) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577650871) (lf 130852286480472) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 783720896249823267) (lf 1153049058962374692) (lf 1286173)) (node (lf 4094074909) (lf 7896125283639350624284) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 738675560435449868) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 7674674271766769500168) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 9076626824669780443150) (lf 2617368583)) (node (lf 11611234443) (lf 963877535526600768) (lf 1044943972181147718) (lf 11611234443)) (node (lf 1035937878814244998) (lf 8264961094718503436332) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 11141341222) (lf 16443613413) (lf 16443613413))) (node (node (lf 122887) (lf 3309943) (lf 1153029266813255702) (lf 122887)) (node (lf 33538930286629) (lf 774702701744554008) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912724033677) (lf 7379562419573154644020) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 101165472350264) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447000599) (lf 819740898585133084) (lf 17181491270) (lf 47832447000599)) (node (lf 35737953558569) (lf 918820090991149084) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 7896161338824648720460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753999134952) (lf 1130538762373087342) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 157234323701774) (lf 1008900880973979692) (lf 891803991590617126) (lf 157234323701774)) (node (lf 8523358271) (lf 963864884028997672) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 698140415144149006) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 1153030365385375752) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 90169349013516) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 900818892459933748) (lf 1153029269094957112) (lf 810742502000967812)) (node (lf 175926223011896) (lf 900819985864507432) (lf 175926223011896) (lf 175926223011896)) (node (lf 1153045214564942032) (lf 10403086356) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205152083657170950) (lf 3490135) (lf 108861583835156) (lf 9740205152083657170950)) (node (lf 12684992653) (lf 1144024264971190307) (lf 1071984262045827160) (lf 12684992653)) (node (lf 57730333810761) (lf 8265105209906579554348) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 16510050422) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 702645109250031640) (lf 11006574628) (lf 12013707411)) (node (lf 103915996881045) (lf 6715398552731947221016) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 7379562420672666271798) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 1130537660042870852) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 1008913529384468508) (lf 17181802604) (lf 1253401)) (node (lf 516157) (lf 7822203199355556839452) (lf 516157) (lf 516157)) (node (lf 1108003719927611542) (lf 747682759421771784) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358887647) (lf 90169080578056) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1089541) (lf 3522869) (lf 882782498684698636) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 864791188510081078) (lf 8781713129760258621496) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 954875276826345512) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1130531059751780372) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 91269531746326) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 963886879429279828) (lf 11745419407) (lf 11745419407)) (node (lf 1044945627757707400) (lf 8264961095818015064110) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 1071946881670430756) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 900809545872900120) (lf 135251071254566) (lf 46732801187861)) (node (lf 65424633258007) (lf 7527091320773662916632) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839167571) (lf 8265105215404137693238) (lf 5839167571) (lf 5839167571)) (node (lf 1103514964915290292) (lf 138002668650576) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094462613) (lf 109955995164712) (lf 8781478931584518651940) (lf 101715094462613)) (node (lf 1466523) (lf 7379562406379015110684) (lf 1466523) (lf 1466523)) (node (lf 12691792317210438467608) (lf 1130534357481406472) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3285391) (lf 8707601867903835865096) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 107761669537806) (lf 11074117765)) (node (lf 57728185999397) (lf 1144021519950659638) (lf 140750642413636) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 9371729710346070769708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1130517865746268182) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611119757) (lf 3482023) (lf 8707601875600417259542) (lf 11611119757)) (node (lf 7717953587) (lf 1144037459110920259) (lf 7717953587) (lf 7717953587)) (node (lf 59928551661581) (lf 7896161322331974303790) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233580) (lf 1130533259983028262) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117108525670533) (lf 1143997876692082712) (lf 129755526299716) (lf 117108525670533)) (node (lf 135802505322647) (lf 9371864807339775852568) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726248130400632900) (lf 9371909865326282195008) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310192311) (lf 138005219033176) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 103914386137229) (lf 819749701120606252) (lf 1153052357497307172) (lf 103914386137229)) (node (lf 499741) (lf 8265096193911231774748) (lf 499741) (lf 499741)) (node (lf 2056395) (lf 1130512367516958732) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 8781478916191355863048) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9076689875064563744782) (lf 9597689991)) (node (lf 15771984011) (lf 1008913531800387648) (lf 9076843028238220197958) (lf 15771984011)) (node (lf 44535120453701) (lf 7822284272944942678060) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 13154607172) (lf 16443547813) (lf 16443547813))) (node (node (lf 95667109314694) (lf 3219847) (lf 936831191771381782) (lf 95667109314694)) (node (lf 64324987297813) (lf 864774695634141208) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117504253868195217548) (lf 8265006135112823734324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 1130533261190987832) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5838659591) (lf 864776894858919964) (lf 130855843250256) (lf 5838659591)) (node (lf 35737953542169) (lf 1144000075715117084) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254343) (lf 9371954907919625748556) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753999036600) (lf 140753998405750) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 417827) (lf 819750793317302307) (lf 8707800042780114944038) (lf 417827)) (node (lf 516143) (lf 864786790262095912) (lf 516143) (lf 516143)) (node (lf 15101304989) (lf 747682759824424974) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 8781587002582412951560) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 108861046964236) (lf 1335429)) (node (lf 8412526040113556504708) (lf 918841538447507508) (lf 9076689898154307928120) (lf 8412526040113556504708)) (node (lf 17248559293) (lf 1008906378532012072) (lf 17248559293) (lf 17248559293)) (node (lf 140752589668560) (lf 747682760227078164) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110511187370119) (lf 3293529) (lf 129752305074196) (lf 110511187370119)) (node (lf 8707709974640019669132) (lf 954875282128011340) (lf 140753461166168) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 7084360467899201519662) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 747687708499165220) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161436819) (lf 774708756306296856) (lf 134151425392676) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 7822203197156533583896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223433) (lf 8265006136212335362102) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 108862053744710) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301641) (lf 94568939094056) (lf 135256305746036) (lf 31337759301641)) (node (lf 417835) (lf 7084360458003596869660) (lf 417835) (lf 417835)) (node (lf 48934106603593) (lf 882790748243132424) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445881521099197104318) (lf 108860778528776) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630585349) (lf 3211577) (lf 1062926485121859596) (lf 4630585349)) (node (lf 819750800901554310) (lf 918834384642531382) (lf 1153055657374416952) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 1008922871206674472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1098963531162615828) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3195235) (lf 114359276273686) (lf 42334217805837)) (node (lf 16040452239) (lf 1008922877850550356) (lf 16040452239) (lf 16040452239)) (node (lf 630859) (lf 7822284274044454305838) (lf 630859) (lf 630859)) (node (lf 9224444023324234301610) (lf 140748495478820) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 918841536568459288) (lf 114361557975096) (lf 99516071190675)) (node (lf 101717107957927) (lf 7379562404179991855128) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309199059) (lf 7822320312737077985344) (lf 16309199059) (lf 16309199059)) (node (lf 13798732086116386390102) (lf 1130534362313244752) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 84122707067016) (lf 116559171977256) (lf 8707755005684329529380) (lf 84122707067016)) (node (lf 2056347) (lf 8265006121918684200988) (lf 2056347) (lf 2056347)) (node (lf 1827037) (lf 1130538755527983112) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 7674593206973476683784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 127552879132686) (lf 13221798021)) (node (lf 1400875) (lf 900827140743299136) (lf 1153052359644790852) (lf 1400875)) (node (lf 6912925767) (lf 7822230229749414133804) (lf 6912925767) (lf 6912925767)) (node (lf 7315693605) (lf 1130531059885998102) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 3228021) (lf 7305658333195195957270) (lf 112710479093893)) (node (lf 12282388627) (lf 6420169582758764707864) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114947084) (lf 9371909855430677545006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307430383788) (lf 1130538757541249062) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7822122132367603810436) (lf 774704902311346204) (lf 17181474884) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 8265105198911463276568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 8265060189303468556360) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896633) (lf 1130537662458789992) (lf 16577896633) (lf 16577896633))) (node (node (lf 990895282651873428) (lf 918828892922937388) (lf 7674674288259443916838) (lf 990895282651873428)) (node (lf 12685058221) (lf 9371954881531346681884) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 1044920335097200652) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 882780299661443080) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3539277) (lf 8781713106670514438158) (lf 10134610055)) (node (lf 59926403964941) (lf 1144021520621748288) (lf 1044949469739286608) (lf 59926403964941)) (node (lf 48933703852103) (lf 7527172396562072010796) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 13959913552) (lf 7986815079) (lf 7986815079))) (node (node (lf 14026924169) (lf 3441021) (lf 1071939182068957206) (lf 14026924169)) (node (lf 93091568025196665124454420) (lf 963853888912687128) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707854109071898083468) (lf 7896107282434980642868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976937) (lf 1130538758749208632) (lf 7449976937) (lf 7449976937))) (node (node (lf 118207768879251) (lf 918823944650850332) (lf 15972810840) (lf 118207768879251)) (node (lf 11511056563710483300376) (lf 7084324429206577840156) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 65426780905495) (lf 698134917183275016) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 78074452492296) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 954858784151683107) (lf 140748629147686) (lf 1466531)) (node (lf 12953575599) (lf 963865983540641832) (lf 12953575599) (lf 12953575599)) (node (lf 1008927826794610844) (lf 891797947900542990) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3408159) (lf 1071931485487562760) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 130851279847436) (lf 1335431)) (node (lf 56628003282983) (lf 963869282075697204) (lf 9076734934150581715000) (lf 56628003282983)) (node (lf 581699) (lf 963875879145439272) (lf 581699) (lf 581699)) (node (lf 827459) (lf 882790749048438804) (lf 827459) (lf 827459))) (node (node (lf 13490135177) (lf 3440987) (lf 17181081620) (lf 13490135177)) (node (lf 11142328850567594852390) (lf 963882483530252364) (lf 9076870068527682142312) (lf 11142328850567594852390)) (node (lf 114912455614601) (lf 7896017207143898185774) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 882795697320525860) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465171) (lf 810737553325326360) (lf 107763280150566) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 6715425574329711493144) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223437) (lf 7896107283534492270646) (lf 6510223437) (lf 6510223437)) (node (lf 7852433461) (lf 1130533262130511942) (lf 7852433461) (lf 7852433461))) (node (node (lf 48929945329673) (lf 107214061027368) (lf 747687704002871332) (lf 48929945329673)) (node (lf 1548459) (lf 7896017197248293535772) (lf 1548459) (lf 1548459)) (node (lf 48934106505241) (lf 936833943771676680) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304358772929) (lf 130851011411976) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 82472901722126) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 954870335600754742) (lf 1153030369411907652) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 6641611587432091074604) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 140754333892628) (lf 1925315) (lf 1925315))) (node (node (lf 11610988683) (lf 3211625) (lf 130851950936086) (lf 11610988683)) (node (lf 12953444525) (lf 1008923975214694486) (lf 12953444525) (lf 12953444525)) (node (lf 13758980235) (lf 7527172397661583638574) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 1130511269750145062) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136283283) (lf 963859940656201752) (lf 130854232637496) (lf 117110136283283)) (node (lf 105015777091735) (lf 8265006119719660945432) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 7822338327135587500096) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 140754334384208) (lf 17114783959) (lf 17114783959))) (node (node (lf 101165338624136) (lf 123151745310760) (lf 1107975676206186532) (lf 101165338624136)) (node (lf 4362575917) (lf 7896107269240841109532) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 698139315498287116) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 8781397851398063046664) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 17181032462) (lf 1543577607)) (node (lf 3154468875) (lf 954868685058244672) (lf 8707800060372300988486) (lf 3154468875)) (node (lf 118210990497927) (lf 7084369473998944649260) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 1130537656955863062) (lf 15906709733) (lf 15906709733))) (node (node (lf 3154239499) (lf 3162487) (lf 7305739397988488773654) (lf 3154239499)) (node (lf 31339638579237) (lf 7822122132363240767512) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886871749) (lf 7527091336166825705524) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927727) (lf 891813891691561016) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822230220957885309060) (lf 810737553593761820) (lf 129755660517446) (lf 7822230220957885309060)) (node (lf 1515577) (lf 810733698323644444) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364932) (lf 9371900862525073948744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248985321) (lf 1130534364192292972) (lf 17248985321) (lf 17248985321))) (node (node (lf 157234323701774) (lf 963864884028997667) (lf 8781478932684030279718) (lf 157234323701774)) (node (lf 1564735) (lf 864785690750451752) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1098963530625744908) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 7674737322161552801800) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 82473304375316) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 954873077803057219) (lf 8707908152260916215888) (lf 11068532865973856059404)) (node (lf 48933166964745) (lf 9371846803936382615596) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 15570526312) (lf 7449927751) (lf 7449927751))) (node (node (lf 1712269) (lf 3359103) (lf 1153049058022850582) (lf 1712269)) (node (lf 99517816152213) (lf 7084324427007554584600) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449747471) (lf 8265060178308352278580) (lf 7449747471) (lf 7449747471)) (node (lf 202317522370664) (lf 107762542116932) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 118209782145171) (lf 954848888547205148) (lf 129757942218856) (lf 118209782145171)) (node (lf 106115288719513) (lf 7895981168451274506268) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164807) (lf 698139315229851656) (lf 135804116164807) (lf 135804116164807)) (node (lf 208914457788476) (lf 9002677715489687502856) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 55528357437477) (lf 1144009973803499566) (lf 1153049059096592422) (lf 55528357437477)) (node (lf 17114325167) (lf 864790088797028392) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 1130531059349127182) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 9003056017858387312648) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548875) (lf 3326245) (lf 1153052355618258952) (lf 548875)) (node (lf 88255274414891845003001860) (lf 864790088797028387) (lf 7674728341350577111096) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 1008905279020367912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556769360) (lf 1107970730014720014) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 9740205143286557491204) (lf 3408215) (lf 91269397528596) (lf 9740205143286557491204)) (node (lf 12684992677) (lf 1008916274136809507) (lf 1153052360450097232) (lf 12684992677)) (node (lf 57730333745221) (lf 7896161321232462676012) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 16846274670) (lf 16040927463) (lf 16040927463))) (node (node (lf 5570224147) (lf 3506559) (lf 107763145932836) (lf 5570224147)) (node (lf 101716973625493) (lf 8264916047727113371672) (lf 101716973625493) (lf 101716973625493)) (node (lf 1504246260973486094) (lf 8265105214304626065460) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7986913395) (lf 1071964473856475204) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026202252887867526) (lf 963877533110681628) (lf 130857722298476) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 7084333436405832597532) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951430) (lf 16845438984) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 210015244632126) (lf 675614716802023432) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 1335443) (lf 3522863) (lf 7231952416195958210572) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1144013272338382900) (lf 140749837107256) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 963880277192015912) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 85222083985428) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033271307) (lf 3375457) (lf 1153051256911921172) (lf 5033271307)) (node (lf 11745452175) (lf 1144026463994478659) (lf 1153055660998295662) (lf 11745452175)) (node (lf 128107132035209) (lf 7527091332868290822190) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 137999715860516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46732801155093) (lf 864774695835664408) (lf 129753513033766) (lf 46732801155093)) (node (lf 65424767508519) (lf 9371756720948718764056) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206729) (lf 8265060179407863906358) (lf 15101206729) (lf 15101206729)) (node (lf 16443547829) (lf 1130538759688732742) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330573028832560988168) (lf 105557411561507) (lf 828752497295687716) (lf 10330573028832560988168)) (node (lf 1564827) (lf 7896026204447548293148) (lf 1564827) (lf 1564827)) (node (lf 12691792317210438565960) (lf 1130531058946473992) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195139) (lf 6789140484234552836104) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 90169483231246) (lf 11074084997)) (node (lf 57728185999399) (lf 1008913531129298998) (lf 1044942872669519940) (lf 57728185999399)) (node (lf 8412670172896167502018) (lf 7822203208151649861676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 882790749182656534) (lf 1876069) (lf 1876069))) (node (node (lf 10537246853) (lf 3375473) (lf 7305649325995941199894) (lf 10537246853)) (node (lf 1466419) (lf 1144031961552699459) (lf 1466419) (lf 1466419)) (node (lf 59928820162629) (lf 7896125293534955274286) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 137999850078246) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235077) (lf 1008913529116033048) (lf 114362363281476) (lf 117108257235077)) (node (lf 100617327796375) (lf 7822338305145354944536) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972254741) (lf 8265096213702441074752) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310421687) (lf 138004682096728) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1279072875734867988) (lf 810742494416699427) (lf 8781713118765142343716) (lf 1279072875734867988)) (node (lf 499765) (lf 8265060165114212745244) (lf 499765) (lf 499765)) (node (lf 1728715) (lf 1130494775330652172) (lf 1728715) (lf 1728715)) (node (lf 3260681) (lf 828737104132898824) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 1153022669206519822) (lf 2617434119)) (node (lf 15772000427) (lf 1008911876090232867) (lf 1062958370959065158) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 9371765739143089799212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 16845684774) (lf 15906676933) (lf 15906676933))) (node (node (lf 385039) (lf 3342711) (lf 7674737329858134196246) (lf 385039)) (node (lf 31339638464533) (lf 783709901133512728) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629957) (lf 7527136372163099492404) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 138001058037816) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691175955) (lf 878301993364799516) (lf 13959364688) (lf 3691175955)) (node (lf 35737953558553) (lf 954848888546983964) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269653250196) (lf 8265096220299510841420) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153056760913526968) (lf 140754334629998) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 303139) (lf 1008913530458210348) (lf 9076689888258703278118) (lf 303139)) (node (lf 4228309039) (lf 1008900880973791272) (lf 4228309039) (lf 4228309039)) (node (lf 761885) (lf 16845488142) (lf 761885) (lf 761885)) (node (lf 3375389) (lf 936823495189987336) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 91268860657676) (lf 1106053)) (node (lf 1026919682631049378) (lf 900818886352986164) (lf 891813887195267128) (lf 1026919682631049378)) (node (lf 12953575609) (lf 918834384642424872) (lf 12953575609) (lf 12953575609)) (node (lf 123709958095056) (lf 16845537300) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9740205152083657170948) (lf 3178841) (lf 114359142055956) (lf 9740205152083657170948)) (node (lf 15906349229) (lf 1144024267454660680) (lf 1071986461069115480) (lf 15906349229)) (node (lf 48933703852041) (lf 9371909854331165917228) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 16846340214) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 878287699444989976) (lf 127554355527716) (lf 14161191059)) (node (lf 134702859460757) (lf 7084333434206809341976) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436448841) (lf 7527136373262611120182) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 1107993270875504708) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 1144003926019784732) (lf 134156391448686) (lf 13745439023113)) (node (lf 499755) (lf 7895990175650529263644) (lf 499755) (lf 499755)) (node (lf 1108007568553853078) (lf 1130494775062216712) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099734106334) (lf 91268592222216) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 872488965) (lf 3359031) (lf 8707745985290935238668) (lf 872488965)) (node (lf 100617059360903) (lf 878307492667850806) (lf 1153051259327840312) (lf 100617059360903)) (node (lf 55531042086981) (lf 963882476215304232) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 1130533258775068692) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3514795) (lf 101165136543766) (lf 1155085)) (node (lf 16040452263) (lf 963886874261880899) (lf 16040452263) (lf 16040452263)) (node (lf 1044949476249747592) (lf 9371765740242601426990) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 1130534359360454692) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980732527781374738436) (lf 900803493190197272) (lf 17181229094) (lf 83418980732527781374738436)) (node (lf 65424633159703) (lf 7822239225953552613400) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718215763) (lf 9371909859828724056118) (lf 7718215763) (lf 7718215763)) (node (lf 2023543) (lf 1044949473161969744) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 109964249595944) (lf 1153022670682914852) (lf 101715094462601)) (node (lf 2056371) (lf 7527136358968959959068) (lf 2056371) (lf 2056371)) (node (lf 12691792317210304249880) (lf 1098963530357309448) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293443) (lf 9002749773083725561864) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 108861181181966) (lf 13221601413)) (node (lf 57727112224777) (lf 900825483422728227) (lf 8707908145663846449220) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 7084360466799689891884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 85222218203158) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758603405) (lf 3506545) (lf 9076536757075279380502) (lf 13758603405)) (node (lf 12282405043) (lf 1144037463741677664) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947140) (lf 8265096203806836424750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 1071947981182058534) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136348821) (lf 89620666974236) (lf 130855037943876) (lf 117110136348821)) (node (lf 135801968320663) (lf 7896161310237346398232) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762089264516544363790356) (lf 9371954901322555981888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372058511608756486326) (lf 1130533264412213352) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 121506572181645) (lf 864785690750451747) (lf 1153055656032239652) (lf 121506572181645)) (node (lf 12953559221) (lf 9371900838335818137628) (lf 12953559221) (lf 12953559221)) (node (lf 1663131) (lf 1130517865075179532) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 9076626821371245559816) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3440973) (lf 8781587005880947834894) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 1144019866924613667) (lf 1153051260267364422) (lf 8633859947400709554314)) (node (lf 48933166964805) (lf 7896071249239915102252) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 16845930564) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722761) (lf 3375485) (lf 9076734915458884042774) (lf 9597722761)) (node (lf 93089501971846011145191444) (lf 900803493189976088) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707800064226900869260) (lf 9371810779537410097204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 1071957876786708536) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5838921751) (lf 878307490923020316) (lf 135253889826896) (lf 5838921751)) (node (lf 31339638497305) (lf 6420241642551826022428) (lf 31339638497305) (lf 31339638497305)) (node (lf 48934106488855) (lf 8265105231896812109908) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753864818872) (lf 140754334695542) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1351843) (lf 819750800632234030) (lf 1153035864956862502) (lf 1351843)) (node (lf 8523341871) (lf 900815587817930792) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 828747553117241358) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 1153035862943596552) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 114358605185036) (lf 1597573)) (node (lf 1368103) (lf 954862087988478004) (lf 1153030368606601272) (lf 1368103)) (node (lf 17248559289) (lf 900825483422728232) (lf 17248559289) (lf 17248559289)) (node (lf 140752589652176) (lf 1130494775867523092) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 10268778629) (lf 3342681) (lf 130851816718356) (lf 10268778629)) (node (lf 1433647) (lf 954875276826345539) (lf 140753863868504) (lf 1433647)) (node (lf 128106595147973) (lf 7379508373079091216430) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1130494776941264932) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 783709901133471768) (lf 135250937036836) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 7895990173451506008088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 663625) (lf 9371810780636921724982) (lf 663625) (lf 663625)) (node (lf 2007157) (lf 138001997561926) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346057) (lf 107213926793256) (lf 17181868148) (lf 48929945346057)) (node (lf 1414164371881738282) (lf 7379508363183486566428) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 48934106603545) (lf 1130511267736879112) (lf 48934106603545) (lf 48934106603545)) (node (lf 9408965512754617893054) (lf 9127526408) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 8707908114877520871436) (lf 1409392645)) (node (lf 1035927981531652258) (lf 918841538581725238) (lf 891820484265033796) (lf 1035927981531652258)) (node (lf 97926681115941660810297348) (lf 1008923970718318632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1130537656821645332) (lf 1892547) (lf 1892547))) (node (node (lf 9887797112474035109892) (lf 3228003) (lf 10067050518) (lf 9887797112474035109892)) (node (lf 131403384971431) (lf 1144030864524427348) (lf 131403384971431) (lf 131403384971431)) (node (lf 876619) (lf 7896071250339426730030) (lf 876619) (lf 876619)) (node (lf 1941613) (lf 828753601303609382) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 954852741401444376) (lf 12348751928) (lf 117108257235091)) (node (lf 101717107957911) (lf 7527136356769936703512) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 7896107289032050409536) (lf 14295916691) (lf 14295916691)) (node (lf 13798700558169410289718) (lf 1130537660848177232) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 101165338640532) (lf 116561319460904) (lf 9076689887159191650340) (lf 101165338640532)) (node (lf 9224227824150015983770) (lf 9371810766343270563868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810643) (lf 140747891343368) (lf 1810643) (lf 1810643)) (node (lf 3416479) (lf 747672310840082440) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 129751902421006) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 918839888039215168) (lf 1153055658179723332) (lf 3154485291)) (node (lf 5839052807) (lf 7896017206044386557996) (lf 5839052807) (lf 5839052807)) (node (lf 7852564549) (lf 1130533258909286422) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3277173) (lf 747680007421476886) (lf 112711552966797)) (node (lf 16308953267) (lf 6715317487938654404632) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939107644646129676) (lf 9371954891426951331886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 140748629696550) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 878296495806578716) (lf 114362497499206) (lf 7822230220957885309074)) (node (lf 9076626847213796245654) (lf 9371909843336049639448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 9371864833728054919240) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001705) (lf 1108013062084804712) (lf 17249001705) (lf 17249001705))) (node (node (lf 990895282651873420) (lf 918841537910636588) (lf 828753596807315494) (lf 990895282651873420)) (node (lf 12685058205) (lf 783720896249823272) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 1130531059214909452) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 8560172030501967134728) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 1153051256509267982) (lf 11208351879)) (node (lf 59926403915789) (lf 918844280247222339) (lf 1062963868517204048) (lf 59926403915789)) (node (lf 57729796874311) (lf 7822320301741961707564) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 16846028880) (lf 7047274567) (lf 7047274567))) (node (node (lf 1712271) (lf 3473789) (lf 140747555405846) (lf 1712271)) (node (lf 93091568025198314593222676) (lf 1008889885857480728) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436432399) (lf 9371846808334429126708) (lf 5436432399) (lf 5436432399)) (node (lf 7449976913) (lf 891820488761327684) (lf 7449976913) (lf 7449976913))) (node (node (lf 100615582834823) (lf 918820090991370268) (lf 16375513176) (lf 100615582834823)) (node (lf 106115288719541) (lf 7379472334386467536924) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104419557713788998) (lf 1130480481410842632) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 208914994790492) (lf 5534689829625983565832) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1351717) (lf 1008901984982138926) (lf 8707908129171172032550) (lf 1351717)) (node (lf 17114341567) (lf 1008901980485435432) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 85221681332238) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 140746615881736) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 135249326424076) (lf 1597575)) (node (lf 56628540153895) (lf 1008905279020367907) (lf 1153035866164822072) (lf 56628540153895)) (node (lf 614467) (lf 1008911876090232872) (lf 614467) (lf 614467)) (node (lf 827427) (lf 1130511268542185492) (lf 827427) (lf 827427))) (node (node (lf 900803497552822404) (lf 3473755) (lf 1153022669609173012) (lf 900803497552822404)) (node (lf 11142328842320922066958) (lf 1008918477656555596) (lf 1153052362060709992) (lf 11142328842320922066958)) (node (lf 128106595147913) (lf 8264952088618760306734) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047028777) (lf 1130511269615927332) (lf 7047028777) (lf 7047028777))) (node (node (lf 46731190509587) (lf 819744752580083736) (lf 108862791794726) (lf 46731190509587)) (node (lf 1499191) (lf 7084360455804573614104) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 8265042165009354391606) (lf 6510223433) (lf 6510223433)) (node (lf 13724904574675183108148) (lf 1071965573368102982) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48932092846101) (lf 98966985670696) (lf 8560036937906308562980) (lf 48932092846101)) (node (lf 1548443) (lf 8264952078723155656732) (lf 1548443) (lf 1548443)) (node (lf 53332287332425) (lf 1130517864806744072) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 134149546344456) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 6789077437138304417806) (lf 4630683653)) (node (lf 31338833174565) (lf 963870386754863158) (lf 936856480538820676) (lf 31338833174565)) (node (lf 112713432342661) (lf 6715398563727063498796) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 10403102742) (lf 1925283) (lf 1925283))) (node (node (lf 13758472331) (lf 3260777) (lf 134150485868566) (lf 13758472331)) (node (lf 1433773) (lf 1008923970718318659) (lf 1433773) (lf 1433773)) (node (lf 15772246155) (lf 7896107279136445759534) (lf 15772246155) (lf 15772246155)) (node (lf 893005) (lf 891803996086911014) (lf 893005) (lf 893005))) (node (node (lf 86321931657349) (lf 963853888912908312) (lf 134152767569976) (lf 86321931657349)) (node (lf 135802505339063) (lf 9371810764144247308312) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972369477) (lf 7896125303430559924288) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783927) (lf 127553751547992) (lf 17114783927) (lf 17114783927))) (node (node (lf 1286299) (lf 123158389325864) (lf 140748494929956) (lf 1286299)) (node (lf 4362575901) (lf 8265042150715703230492) (lf 4362575901) (lf 4362575901)) (node (lf 1827027) (lf 1130484879725854732) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 9002758780282980319240) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 8560027918612425900046) (lf 2617319431)) (node (lf 7181033515) (lf 954868679756505152) (lf 8781587036667273412678) (lf 7181033515)) (node (lf 127007083520135) (lf 7379517379178834346028) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443580645) (lf 1107970730551590934) (lf 16443580645) (lf 16443580645))) (node (node (lf 122891) (lf 3211639) (lf 828744800714293270) (lf 122891)) (node (lf 64325255864371) (lf 7895909108658213191704) (lf 64325255864371) (lf 64325255864371)) (node (lf 112713566560397) (lf 7822239241346715402292) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040495) (lf 1130512370469748792) (lf 1040495) (lf 1040495))) (node (node (lf 1237015) (lf 810733699330375708) (lf 130855172161606) (lf 1237015)) (node (lf 35737953558581) (lf 819740897712603164) (lf 35737953558581) (lf 35737953558581)) (node (lf 990909030104334484) (lf 8265105225299742343240) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248985273) (lf 1130537662727225452) (lf 17248985273) (lf 17248985273))) (node (node (lf 19193315342) (lf 963864884029186092) (lf 1153022670817132582) (lf 19193315342)) (node (lf 4362592311) (lf 900814488306286632) (lf 4362592311) (lf 4362592311)) (node (lf 761941) (lf 1130537656284774412) (lf 761941) (lf 761941)) (node (lf 3326231) (lf 891787498916200456) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 6789077440436839301140) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 954873085252239432) (lf 8781695128555888640080) (lf 11068532865973856010252)) (node (lf 57729259986953) (lf 7822338316140471222316) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 16846225512) (lf 7449927719) (lf 7449927719))) (node (node (lf 1712265) (lf 3383707) (lf 9003074039953478221846) (lf 1712265)) (node (lf 134702322573461) (lf 7379472332187444281368) (lf 134702322573461) (lf 134702322573461)) (node (lf 7449698375) (lf 9371864822732938641460) (lf 7449698375) (lf 7449698375)) (node (lf 1657385143260479568) (lf 138001863344196) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 118209782145159) (lf 954870333855924252) (lf 130857453863016) (lf 118209782145159)) (node (lf 12953526455) (lf 8264916049926136627228) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 1130484879457419272) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711431637323710524) (lf 1153002877594271752) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 29139809902597) (lf 1144009971319988270) (lf 8781713119864653971494) (lf 29139809902597)) (node (lf 1144019871287656622) (lf 900818886352863272) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1585320401323098192) (lf 1130533258372415502) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178789) (lf 1153049057083326472) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p39122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6260cd81a1212106160c4801b03094e2e39f938aa86350c4a19910f049644e2a19c24f04a24412a18cf991f2209347c6542f9ef23e7c1768f8ca85b07bc026820ca8570f8c9d64b2986de0d841b58b28a85350a48489137032242daa14d4292112066483e5429833e064c85754278216054a36ac5e90c1d1b4636a862b0da1509647b881b919a206a40ec8531039508e33b86a0a843095c150541f8cde0852a0ec27718a923c615088f111e6208219fc75f0c290ce619f8339076d506e1fc8350a833042c0c154178c5218ac376540f8cce13a436a48c3908a230a40cd40f10315056333931e840b079c01c82770409504e0858158a823053c18b53db872e4f6c477540f91e6240211ec697047950363cf86148c2f108c2f485eb089d185630b85b50c29210e484839710a6210aa05c3332813240c418c8e91061501e2f8840c83af06fc0eb45358a6a1c52a02c86311a723b4469540385f6054aa00c1f304ca00aa9ffc32704554ff600e8644a7f71a4c37753f9855e1bba9fbc41d00d611629fac80311af231446b53f3859e0eda9f8c05302a94fbe0f886930c894fb696f87c2a7d70224400c80127d323b43e253e7a5be22ea9f2c08927c7218447587c2a7c33bcc1738e36a7bf23d4440c8e911014f76024844c8e2319143b987110ba14f6e47f883aa7b3079c9958208a7af0f8420247b791e21edc9eac8a90c054f4e1e08778a7a317643bb4435883610d29e7c8eb10c14f362de85cf09d94f2e1938c0ca793079c10253c7878e1de2386c7730e194f1620d864d090610d29e1c285076d1c3638685d0a7830b9c327803d040d4efe32684870d414ef61b9880911d620ca9ddc10b02a94eb69d68602a77317bc21d84eca76f1dc42fd874d0f254ed61f4816103c14ece1f680e703c54dfe1f0937ea7630f2c362877ca75f18149d6c409274f22b4457884e89b317e49d344d389a616c426c53ab8baa167c2ff53a98bc61afc96853a78ee21e741fb8794a74b1ee43fb415d8c0615240e3415782ae004c0ae53a383de011c336830904251ea602984488f4f00343d487a6a7431ac4260539b80fa4e6a9cfc6050f0e4e7695c88a68fcb23a43f2539b884a161434a8468a7330ff43cb53978cc2111a9cac6630d4d4e4e9b187c6a723193c102538d83e24e329c7c1f10d3208e29c6c34104754e2e1fd8790a71307c43468238a70f17bc27853858e521daa9c1c42509361a2c2335381859e0d4a9bfc3c108114df69b78834912723ac45d47ad8f5a224c2d55361837e4d829bdc10b030d4de61de92b48f2f1dc43cb4837918a20da11ac1f104694dde21181ef00aa00aa9bac5330ba1380e24b936689cf199c273844e8faf4dd43504003800600043eb47b18f622362700ce031c0217429bad36f11794dce337805508954dc6452885c8faf04c43eb85aaa6df23b4400536d8ad216aa9b5c35f15d14da624d93678d164d7a5a0c5471681201e08683b68f6b1ed440340ad838602b29b2c2ab054a0eda9b1c8c511254d862e883a103b1118e2128462a6bf10942325357884a4d5a9a5c02103151fce9a587f2a6bb141c9adc7bb0ff14b66453860490f74b6443d53598d5a1baa9abc69908c94d5634b823aa6a704440c05351821606029a7c5210c1d4d361ec81d490ef21dc9a5c8ff114d4d260a6813b00554d1e09b8147005507562f881d4a68b17bc2af5343884a11a29a0d3310c094cfe212869908d14cbe0df932ea67b07c434c823ca67717ac29084ec8fa323843e8532d837e4cb2992c85b0fb323143ec482d8bd613b23ebd3250fad1efe3df882ca67323b442b53378d3208ea442c8ff11094cd63f488a88f771eec43d533391e62062998d2cd11512236457888c8f731ee4444532f8be64cb61e981d6a65721744528804a65316ac993c857264b23b444847ef8be61fba95bc627256e21523c8c7710f214c8e350932190ae23b445e531f8d5a1b3247ec8fd0e014c7641588e911e94c6e34786eaa63318d431d86eaa62f18a431586eaa62b1ef447c53138dbe4c3438188fd91fa23fc463531182a211142b348cb8f76232a97bc3c925ed4c3e95c88eea61b1b7c3c1530b86b64c261d582baa60f07cc0fa83b6a60b0f9436f9303880e4ac43c352b58dbe4ad2980c80911d6215297fc8490fd323cc3f44813a5da10123d2c7a510260982414c8f310514bf621384290ba14b3e9678704a5f7046438b8560a5f31094348807d08c94bde2f386c10ef94bd616792f384c64bc61ea83b6a5df179c0e352eda59a2122975c3d702821032974c1d703a60f5c0ac52e78bce1dea972c14903794b8e335844ca5c31ffc96fc8eb10114b7607392dc8de74ac420546f18de218cc37952dd8dc6416296dc40510a31efc42848278f7e209a459c7a51166189a96cc8cd12094b5e0bb81ba90472334411481f91fe207a96ac10b00554b4e2998560a5a31c043be92cf91924b3647988f0a5970f8c964c409258f078c962c847258723fc3f952c18dbe4afe1f88787257b078c95dc9070ff722bc3fd52b991fe23f23e0c8fd120a1f043dd88ef10f61df42d88508a56f23ac45952b587ca1e1c959c409256323f447f88468fdf06fc06b83d903ad1ef63de87eea55f146430241d5837e050c0ea440d837e0752205c40d071a102a956c5db077e071a955c3e303c14aa61b383df0815) (ReplayFast.packedGroup 6 0x4ba2474c67927fd238e02f93bc91c301aca5648cd848e51b2462c42329e522e623d94ca8fbf0c9c3ef461980ce186245bc42328b922be0359496915b1074a2c48a580d652da451c10d280522860f39390913f17bc988420383ce080a104c1e70411081e0f382068867106c2194439883610e2116c1e90459089e0f4822688b3107422c422983d208a2429c48729c9042642981088ffb214c3fe47f190a61fc240ac8af102921f645788ac90e722bc43e4845915e21ca3d9c8450f651f2e42287ca8f5f22943d74895914a2252433c8a510cd21c6466887090232334408482b91d220aa3e9c8f30fa51eae47987aa90db23cc436483d91fe20f2417c8ff105d227646288e284c3238413047cf91da1f3a3d1c8eb0f45189e45c8626913722dc31345b3914616ca44cc89d0b6520fe44f85b2907b22642d94815914216ca3e9c89b0b650e5e41f83968f5720f41cb4261902a0982084c7d3021100363d5800c8f471e8c00647af8f5e00323d9c7b3001952ae0df94aaa9eb1a44230547780d651da1acc42506b1524e23e9492a88f1094a23541f83de507a29ac7730a69081632a8204a743109c9d053c1849a4f023d4c4230f51139e21184e6a72f108c9cb538d80f64e3208bc1c1022d1c563b9871484df07cc137478f8ee21e3a3c9c7710f251e563b88794847307c411c423783e208da260c427098107460df81d083a706fc0e941d9837e076210ac1ef0429084e0f78212841f07bc107421183de0842224c4230891113e211844e8d6b1dd435a4467884a119a16cc1f505b108360f7820ca5cf0f34973444b8846112a223c423088d4d5603d93548b0b1a542c2547580f651d2a4dc07729354ede1fd93b6a67b01fc99e537388464dcaa79c4e5089553c61d583a506a553be0158637047153b62998586a9b7121ca6d422b8cf207a49f3822a85ff0bfc1db54678216519aa75c07103e20ab411c532789324d7a2d7d3dd264e16baa74c073268521062d9839710822282a2dc48728b5539e34a935e88d3109423454e5807e516aa71c07311271a449af48098cee20244499422a5eb0fe497a4841915e2102a70c2db02b1203e422880ea943091ca5048618b6e161a404c1e9083a2024430822b08b20c7c2b48186a9bf0cd41db54dd8bf64e62a6dc03f277e4c84a2d53ff848e4ffc9f3d3e70d414d560f8834f26a953660f883430d2e08da11dc1f1047608e419a9364a90707c4a41545b88361934a2d48c380be1a8446194d0a9af4bfc20154cf883a533aa6ac07f267d10de20d8436a9a707a411554a183d219e4a50423d80f607c41a7823ca66f07c499b54d18062067404554cf8ade1162444c5b3111223a444e533786824cdaa66c0792685532e3259422a9071a5ca4154c38d5e1742461c8c30f95237e9f4808a8b0306c4a61457d8b0215f22c2c42500fa161423348b58bde1582448c68b08cb109403984648fbf091402f86831121002633d86ab0e6e237c47388ed108a22d43ef8627001205c2a64c6870d4d531e32b854b0e3d4ef61228327277a4ffaa62c02101d9530e022809ea98317e4309483b91fe20ec1cb54bf820a064c2a3803f026152f60ce85490b5551aea358100a95b15bca5654bb8cba023aa5cc63b0ddd52b620e82450d0a52b4a5bc32528ed186e20d819f0c3552d620d861aa91f1094345849f08c923960f8933691234ffc3838737291e203a42bc74506ad159e0d5809e8ac7158c2db85668c37151c01f85ab1122225447688a510ae239421b861b0e6d5276035949ca9671ec438f54b1820a151c0b885ab0fbe211444b54af8e8a1632226c423089952b6a328458a95717c40e954a98c561bbaa53c5c70b82161aa52c03f0a8e041421b817110aa1f6e47587daa9470ca439b46198c3e1864a50c3250455522e433948b0e6d527e18182fb076d5276a39946527ff07a49ff52b78d564adaa4dc2ad2711526631b86390055525e20e832f28b251dca32d46510cd15f62be85d0a92b05ec0dd549380c251caa48c4970d4d523e42288e6a7870a3c9e1548d91da22d4313548b914a239242ec1f104751ec63d8885ca913234446ec8eb11b911a63a28468a90f4fa4043548583d2017c9ffc68327fd023e35686ce811b0234000808ea9070d0c11d5481883600d421b547f8d5a1bba9bdc1ad26f551f63f487f4a8f709ac1db53e9a7d2215aa3cc03527b951de0f48685045551d6346938ca8e71074340856d08b151c61579388a8df23043505449a77a5122a36c679064a51249f39460a8d70a3414183b6a8d34ce4431546786160562a32c8a51019518e2e084eaa8c3192435053dd8836195c2a284368b1f109424c93dc8b1b16342df858ea6af01fc9ab545f8a66162aa2ec70b0cd61912a2dc547086d4b8e21192e2a8b31a042ba8458a8af508c03094559182022c3e4c8a50f91514e037809e86b31a54039846686af0d5c1d18358a783079c9e0544983d25122a28c2970de1513e009800f030151360078182a89707a4122822927da022aa24c67900ce08aa230c42508c11f7646287dca88f01e4232431d8e7a1cfc0c24319863a0e6c18c544587e2510e3c29441a5760782a1fc5e9287b17dc307533780fe4cdaa1dc1430be21582a1cc5210da950de3138735116a23b446f543587820f2c62754338b7616d41fd879283130624844819d226d)) (q (ReplayFast.packedGroup 6 0xbcc3bd566390621fdab30c66b0895597e3498236acb30f64b2c565da5721e1a441c5f90c1d1efe29b811685ef220c3df82f6acb71b7c3c356598bda5812b2ac3f70f365952b2bd2cf0eed59561e883890831594e0a08316aca3232c381564f8e2e0c5ab26c4b50a11592ea8784f0ac93046418c564782920c5ab22c6e111f91f063e08786ac8723e443e85feac83039c0f2563f80fa4d4247ec8fd0f0d58f69ad8508ac771b0497b9639a84a09e2b1bc3f306fe106295ec3f1257a1e12b1ac69508c115ce07386e50a1221e443f87bb0fa61ff448281e50ae61e22b19c87b0a0958c625a962eac2b5854284531d8246071a179d31d05e558be3c3887b0a1158b6299855cac5702bc0e55629829e1032b13c815120d5896440854cac471ccc3c256218f3e5862b0fc5bf0ab958762fb8610ac370f0c2ee80b5025a072ab0cc5e90c21585e98b94c8ac2b4d6c0f256138d1a08dab08c82710fd583e43887ec911b2234483560d8d2a1192422c84511f1582e336820eac1313042e8560791ee21c426a5605819a075ab01c05329955806028820cabff057c3978354a0433dcc810824b205557f6331820eabf717b499655f9841e0834314800f047157de2f681d6abeb01f423155f387e60df420c55f187f2537c15d55ef80be11f4342808b27c61162af6c1ab28314ca60cf8547007e4ca421b55eb8cc657a60238210abcf541424f817b013d541624f9504a9231984a4855e5ab3a0ba49be55e3833655ec400c80101195786020959d26564f7296ac07525a9577e087802aa98b1a1411453ff80ea53140c543978c9e00cc3e287c326de4b7c450820727fe0f0c12b867900be4ffca6982c907ce0a844118396abbb17e43c955db80f2224aa68c30702ad237e01a81a111be4f72a2dc03129a24fa4a2d55218a965482aecc5690315575e3dd883e857301dc15c55d58f92574e46095d18cf21a82a28d451045152e631a94b8ab9f00c4244955cab9b013410855cb88220edaae4c847081156ce33795b2ab4f0144ad354cf8cb6533aae3c00f04255716337805525e9570e028866d0622084aae0c8870aed56fe02784488b07160c9a155bd8cde015422755bb806a022aadcc02f00b60222adbc10b060e0562adac309042556ce02a844ca8df1f24a3755b185364ffaad7c495118956b633084a1118956ae02a9556a5c7014c97148c5809e2312ad4c4d510e220faac3c6612b0d569e33195a5860e084aad1c07f1c055676174959cab4301f49b3559f8cb610d2ac8c68b2b21567632c8206a9f3196ca7c559b89421a9aaccc4bb0d69565e1678354a6fb4df41b955958cfe08a2ac9c357064a30329f6c67f00be0a6c04493ed0451564624d9446ab1f1a2c353558d80f6555aac5d589047618a4109821105f20a049b283b7067608d2ac4c28706020832ac3c4970895561614083b6ab074f8c043558180e2027aabfc7a32afb1f3405c557b807e0b9c103557980ce0c94a69557791022262abac66d0425558e02084712ac6081aaa4d549117955ce16783f906a955c62da858aaadf18a49af556d81a213baab5c175022d55a603781af013d559e02380712aad55963318210aac74dbc45e9422aac316fc307555f8082196caae82e710be1ed4103555d8a8e10daaadc7290ac5556617393c126fa0dd2aabc68d0cc64bd642e823904264bd410855558cde084aaa9c66f042155461448210aa9f064c432c89d0ade1eb63d68864aa9b011c10647d7a782193c3eb554b807e106c08293bd297d55269b78206aa8f01cca475545828254de1eb94e18be61032a67c041086e081c29e94e0a7ff19e4124822889eb017c12494d089df13bc2dc84f4a19f00fca9b42b985724ffa864d0c90ade433a44ec069299d1cde38393dd0e6e227442d55438c061f4c45455418d2e08e2a9fc7290e4e113aa9ec55b089d54ee31986caa36f1d5c30a50c7a36e431aa9cc7290ab9548e343947ea0bf411ca91905eaa6f151c21951bd85b60e2a82fd1bd20be127c884553587f60eda82fd05f208d545ea39856d2a2d53963f492aca0c30e740eb505fa9ca01cc885953520be1be4a989060a943019ca50553580e6442c27e93430d22444aa99c30b0ab954c63489342aa5f17a42af416982d21e8aa96c199065215c4598552b8bd613aaa94c64d04554efe99c88bd277d549e09e8116aa4b192c35053c580764f12a91c4fb2215548632b8436aa3f058c0b08d1caa3b0e641ad551b809219842255519859e0c52a84c3d3081946f6a849046a19f15d48de50c9a19215b4867551790ca4d8c2d6551585aa045aa89c5f303a554462af85c709d9543e2e0860eaa1b01c4a0151b78ade15c48db550b889611243358560aa13541ca72d4e522154b8e2ad92e2aa0f01cc231550580e64c42a81c68d0d4d540625e80aca9ff3a8475185d0a6170fe498554fd8f5e2032a7dd339086553e62648434a9ef197435354f380de060a9e2c4c927891c2e3b7870b0ed9539627d9108a997199c22554b787f20d4aa58c6870d4e1e6498b54ad817600aaa52d2cd25ed525e2f683d703ad51b63cc8614a8bb0c7c3a754598bda074aa2bc5f90f3217ac309544b8b7e1582a01c2af27ff1a4c11c53bd8fb200329c8c69908cd4c463458466a5d3064ca52415d8bb6057247fc193296123ce02f944a91db11fca2b48eb837e) (q (ReplayFast.packedGroup 6 0x196c07f8e7509923a24104880526e2567c9e2846b0d4e39f2744ce0d0b7a172c16d82ed1d12157c396558fab1e3b121accec506b2563e2e780490b7a010c07f84ed0da138562e285bd0c1d384632e958e969f17142e5815f0b1216f42af8e71169e39e21accec5008601242e785bd01fe026416182bf09da0d6431486ca86b33b1402280470092003c0af839f074e0eb411c94f70d96199418d838b06b61d141ac8e111c293b160af85cf0b7a03fc75d80f31d8a027c07c96df2f0a13b436581c103865e2abc2c5c50b961294bc184990b1207c479d905eadbf07040e1863d0c7e00aa762c07300e23aec07f8ec51cc23cee73282431cf93b169de87632f0a3cea75fc5bd0b961584ade4ea58d1e1bba750c65d0d4e3a7631986cc969f38345a78e6c9c23172c2de855f0b8a057c2c48e111d3a3a845a78ea504863cfa750cf1904863a8274ece9d04863c02708ce2b0486384275dc28b2dbd38562e585bd0abe17140af85891d8a3afc75d8e15169f15bc2a38193169d56d633695b4aec7156cbb157a1a5c24f22bcfc1c1038607c403f802aaf2f196c02093eba7d64f22156c2ad2f2d5e761208088af1f51d434685c50b9601fcbc7579bab6a084c1838560af33003c0765797838601dc07657958bce0f343be5793a7665e469628406a71f01fc9c7578fa686520c2c554919d5a093c7a853bd803a007c343949082634ef4098578d8d2251fabbec6ad0d260e9c1d6865d2efa4fbc39d835491c311f4470578b8c5e18c4015575b8cce0124251975aae9b5d3473657898d1a53dabc3c17b0e8a0d52bc2ce7109f23a12b94c1272e515e0e0e081c30846012401557818cba4c7abbfd4751cb110ce99c87a7023e10cabbec1f1292319741d685cb0d5a19143b0875b0e293b3e34594909bdb3b3c75f85031bd95dee9d392aeaef3151c3d65777aa4251e4713577589c61b42ba2c39f075a57f4ba28051062d5dce1bd83169b8b00cc0178dc4ae3b0144b8e5771802e19129f2c06127ca524abb7c5692ec95db634386eaaed71d5c6db57698926122c77e576780a6509abb2c06108b15d8e188815aaec3108c21284acaa6707040df85bd0b960554a998152aebf199cbad575d8cea1a82badc4e308955d5e030824b2ead5d6612297578342022aa4cc1c103865262baac6330da55d4e1938bfa900320041025751a7b210d2ba7c0a301715d3673884711cf95d2e35f8be0ae935d2402a80491b115d266ca80471d395d1e1a0944ea9df07c4a7757458382070c10881ef0c5e00aaba1c3e3080d5d0639e8586ae7f018433b864d28de02223d6c56d0f5a51caae2c69900fe5712b9ec309041d5cde05a81c8ac1f14442eb80b50392583cb9b573b8cce19942ae46b18eea1ac42e8555b8bb64c720a8c1512ab55c76188971cae73108c21384eaae6f175c26a5735896212ac3459342ae671eec4455731a66a180ab97c0d503b15cb62e385c10b155cae0f1827f8fe6180a13dc27f071e09eab94c5df0e3a1dfc9ef9724ae4f17b430857258a5a165c2a856a78bc6581cb5356cd87e25b32b91c09103795c860a08318ae3f3eb48e0824923415c763368214ae370e5417a571987fa5c5e39e85fb0f255c560a194aaadc30f5cb7053b18bae590c9d85713815e0402b88c81511f25a52b87d6a51a755c36296883cae1759ec3be56e98e9a5ba2b84c1430abd14fe29f883cae0f1b04b4f570582f206eab81c5132d3d5c062f692eaa5634ac43c256ff819e074ab7ed2b12d195bee1fb879d2de55be634b8236adef0e243cf8418ad5f0e24b5756cf87e21cccb6756f58bda1e74b7256f3879e0e0c20c56f180ee08d2b77c2570d8602d413e42a184ae039c15056ed8b0a4e441a9569dad3a23d2b75c6e12dcd5ba60bd8354adcf0fc43c356e58bf21842b71c5250c291f0636f87c0adc305040e856df8cd20842b6ec5e70d825ab43be561587da1b8c25a80e72c295b6e1f682570dc612d4073961185425844284564f8232593ab6cc3c92c361c743f888fb2d4d5b5eafd879f01fa1852b6ac5e30ef95b4e1a0807b26a15b461e78418ad9f05bc3c496cda5760792a60c79d29815b2e41d881704f15b26360968387e25a0ab63d6b905415b161f680e70dc612d42899614ad870e1420c56c180f608d2b5fc1f904ae58eab5ec73f0f255aee0fc83ed04ae1b0413c8817103e039c37182a0ad731fec41256b7ad4e4c540e556b58bd25872a03c3d3280d5ace97b88ef25725ac61f5965aad5f0f4c20c56ad84ae23bc47b881f1036232c14e82792d57090c37e532f819e4cbab54c25704f95a9e36285e30efd5a962fc87990c215a8e2f193b0ad4314642ff44d5896a1352b4fc3e52ce55a0e3be968311dd5a764408550ad3708bca0d56998f5e189ab4bc3e50f095a561e3871d0ef52236446857aad270f6406681d1026604fcb0285b9012200aca0080f301595a4647792b92d195a3e29285eb0c1d02f606480bcad1b0fc4b2d568b86d61012b44d5610ac15a1e29296858bd60344b255683a572596a05ec0bd00555a062e084f0acff13b4b3ec667089959ee40a88f8acf31cbc0af8356acd30b24b345677880a59d6976877cace71b7c47e56718d7e1de2b37c6bf096a59b63be8845908a133aa04c733066650243c2566b896a133ab34c71d05e5599e0a48560accb1afc26742f3878e) (ReplayFast.packedGroup 6 0x1aa4156824b13021d8c2818e08966306fc0e1829101fa12ac02784e901b11ece34682ad0d520c7c472885d046e003c1578ebb0f66235c5988e070a063c92598c6a90d1a0c7c11b82af10ba003c75d87b311ae17142e588e5055a173c2de875b165f26041258de91557140ca7f49819bde140c76e48d79d5a3d8c125875b1ddd1ece156831f11ca1a3411b82af10ba003c75d807b00b25e2423586a90f663d147568e591e3e065ca4980332b051ece346831f10ba01ec47287b30652235c2818def0ec6382246bcedd0ec63ca23d9cde50a06392a354c35911ae1aa4bc48359055a35e42e285cb0f66360403d935528e236ac4c08587093613f46ce49819af21a349a194711b56140c6cc47b38d521a341ac82ad1af21ecc47282371c7e36623d9c35902be0e9c1d6976b06a91aa61ac8da1074e16f41d685cb1b1a1aa46c087b31afa064c4c08d911d2a0d440dc823f064a3aec42997490abe151c59749819b0235f46d081931b1a17141d383ad0b961d6c2c5835b1b660cbc2b881b516611ece1ac86a91b0236346d085c5074e0eb42e589dd1d2a1d6c2c5835b1b661a0c19785710f6632ac9de8dab0f2e1b7c69747b386b21d6c6d98da1005a014c6ca87b315551aa61ac8d8d0d52260474a89dd80a23aea4c0c3591b4207043ad95a7035a36cc6c4868313020c7c4ee8d952a661ecc020800f030615a4555c7610e6e36ba4eec1c1037e014c1bd8152930317142e59351030a01f42c346a986b21aa44298e9511af1d8c6db485380aa3aea354c3591afa36846ca87b30d521d8474a8ebb001e1d4c6c88d8d03820e9c1d683531b66062c19386830ad2186a354c7b306b236846be803f083636340f4865d1b5e195c9ee885510b6235c429875b1b661a0c38394c711660bb43548e751b11214e1ac839f075a3a5418b87d9851657f23d9c3591b4211ac2378e111b31076e74083590382214c6f681f70cd23aec14580512e7a003c016820f05b6076c3d997491b4a36846be8daf0c9a121caae854710b61f649b188d7297e531c6c087071b660d140c0818b031a4db23d9ce7d049239920edce811bda19a4145820f05b6214cb9e8ebb00aa01442b1802d001e01340fb83590b8a172c5a782ad2906162c555898103b637ec6fb8de31c0a37ccbb487b328f126067298e471c16393c72f8e5b0c9a573c2a387072965076e02d81db1e7e3bf47138f492ed2063ca43977683b7076c2b88f571e1e38e432695cf0f674c94a5f41db837e1ecc0f581ed13ba26041e481db2d951ece3d98e391aea37823d9c05b1b9638ac71a8e1d1b7a5da433a94790e6e106c051885f02ce1eca6e5cd751baa37746e5976928f21c1c3d84d75832e016c051954b1e023c2cbb494bd2726021a555c5c50b96162c01697491b4235f46ba8d811af236cc20d94bf0a8e041405180630ae21f5455587a29bdb0d646c283591c1a23fc6f6807f1e3201dc75b4ded90a60d647068b4f1c8623fc75480331e7e065c02e85c50b96520c7ab858b1bda1f0c043846b08fa4e4478c4deda79e524c99f8f18969f07042e285cb00f64d541a093370b0e062a47fc24f1cc1214e1ac8853169e23fc7644b4f9b222d3c6d2485386b23aec1458051005a01546f680f71b0a524402d88531e7e3ba47808e2b0912068404387cb10be433c26186d090a7016cbb482511c323b64772819d290e214a6f6cded001e500c1568ec49bdb37b46d28d8d048e3642762cec51ea2526477082511e5d3d4677782511ea1526627e94919bf609446f74ed785161b4274ace951b12363411f8d909d6b3ad41208ed69d8b36746bc84fd1b5538367628e0d1b493cee3a6835a8f631ec4a634eb79d3252442818dfb049e37a274cc693055e51fa721ce53049e390a71fc2af1c7d39d614586cc9bdb37b473a4e959d32092c1228e949d333adc1208e989d933ba41278e9891ff094447f4ec59d8a3b241208ea89d8b09241278e949ceb3ba41248eb69c7f140c6d54e0d9b1a090c6c44ded84a209147644b4f849a09446c448ff9b4a092c754463b8cd20a4c108435991fe0d6403781c11bda07c49aa868d2a1a5e0c746885d29ee3a14736867b063e11ac24f863b1cf239c40c195ed0ada0634a5a8e0c86b323fc5a783591c7e37b66f68e649c7f3a2402281c1073e06fc1d385bd075a172c0f880710d1a5e0c42e83550ea60c542ae815a969f0d6447f8e3f1bda39940f880710d1a5e0ca7b849f036e2d3a6f6c3591cd208fc6f64cab8382070c51f8a41005523fe1ac8e691cfa09346f643598b8a172c1ac818d036206bc6558e7503e2520cbc1858b1d8a23fc9c8974d1c7e39c473c8e0d1cda3a34034977891ff07c4bc181af036207040e1846b01365264015885d084a0c7c71f8e711c1a01a47368e790ade23fa762c68d0702217273accab06b239d404e8097293253da655c359035e01b40388073195639d679d8ded9d123982655c5c50b9616241d883a7075a4ef43ad82bb06b639d46f68ec51bea3c9478f8f1505360cbc2b88caa9d8b0e9c2e287971d0a140c6fb8e070ade0cbc65586e51a5d39d66f28e4b0a0639621acce8906b2070471f806f030606041a283411cc239d479d4e89808e3aea73ac5c50b9618ec70885868c7717142e5849f0b0d0d66762802d0092011c021804506b218ec31586332b1e09c46e18e611cda)))) (q (q (ReplayFast.packedGroup 6 0x15243bd57778a8a48329e6c5f127995dce2f184cb0ef95daeb7c933d046a01ec2c657699f62090c7ff575f877e4ad23a5c1190e955d66bac837106ce3052baccb3306ca2bda9fad3f50e3d5d5e168810b06255d361e0877aae931d343cb574782be0782ba2c6f123255cf6394814906315cde347874e9e4b0f547928312a7331ba49cc572f815e0a52b94c3a505295ba61f196dfac1e1022b6ac17908ba1632affd2c325724c34aff81e0ada716dc2e384f2ad9707d4a5f565187ca5942903c4cd240d5b1e98a8db6ad0316d4b40569587824ad2b33c77504ce0edab29c3d504161c9c18a565191de23ec6fb92daac9f1b0412b8278a933035ca4c563b8dee1df2b14d57b25dd588e10587270631583e96281e0ac0b14cca1d55eda59a1df2acfc5e7079a567c0e355e38d4a573e393876aab63052cb97559fa62a4b9aacdc81b0fd9566603d8238ab1f04e40a5802aab0716d40ec557ba5fe1022a08c3d72821558e2968dcaaabb4dfcaa9c8472aa34b0c9d9554b8c5252a2a9ec16f16a954ce1d5839d062954a609a802aaa432ccc0b18d2caa37177c3be54fb85a61c523d8c7b11cb153e618a831729d3014410854dd93c6279c32254cf8d82320aa63c5e30bce2f1aa62c73d29b952fe168802aa97b594442654b5948e0d944df4f638bde10ec7b1855ca9674ecc1f696c6a93317cc0ec474b8e2e0c6a3a3c74b0e8d448613482baa09345a488582432241411e824904704864152a48c04d2ac9521e03b885ca9070b4c1db54799e4a0c6aa38c3b7260e099c3225465af224ed2a2dc3d505f25612970d2e1040d507e35f918ca7fb12c4a7484a8a7cb01c411a53cd829e07629e3c849259a4ef61e08f56a7271ba432247478e8e19129c8c2672b314db61ef8812a6834b9c08c87170ac54cfe1f181e2a64b2144204531d809a5542723c3d71c8d410e0b781e09ec7171c2754f578d7e5b527a8c1490ac53d260a78f458876158a79fc37108153cbe3228f1504620d4a794c6c123193c961d582949e3f0bf414a4f1987c6102278ac73b0e861912787c3d708193c2e1f796449e0f0f34b1d4dab88e236aa6c4c6851b11260624489809e030f24b074ef780be5d62777c47d2ead3ba623e93e49dcb121ca2d4ee18cb6558a6c8c4871b21381e3948e069beb17c46fa4edd8c965d7276cc3fb2dd13b5e1e397289d9314ccb844ec587ae594a75bc3c5263913d624984f49d6b1984acd4ead80be56c2754c03929f13a5601f955c8f4b07ac3d2426183d60982706c3c91c1939e61f596229b6f0f346db4e758082567a738c06b29893986336973c9cbf177cb4a4e5b891251e272cc03f2a41160e34885829ca706b4b694e4f80de57b2725c3d92c09391e2f89628915b01a44564e4390264f1a71fc3d303a90a4e33482929b3b19ac6ce4e3980aa554a71ac4a52a3538c603f93909c570154a0f4e2187e24b0c95c8e209c4f5a349ce92ae9c434c340f0872f1c3b057c2c54e198bae14743024e0d8bca5cda705c5e529ae5cda704c14d03b1381e167814f2ee538161e685e70fd24b340e3964f25cd38062ef8125079a071a6fdc5f907f61e4a6fbd2c32572078419487849beb053c6f9c7290ac137be06696e09bdb033cb8a4de982c24aaa6f2c73f06a9378e2ed86029bbb14646ee4dd19ba637442e84131814600dc0984de182c607826eec59b0c0d375606d81e29b9712d42ee85b29b8b16d42df8dbd8e52599a6dbc5e7039136ce2b690429b5f17cc0eb4293809a0a4c10a4dab806a193447686770c9a508c01a88bd11764ce49e784370b2e5d926d2c0330c9e23b26d0d33926de533a6cec0532a79366625288909b2b010432d84369b23091ca944d8d80de042c0d581869b132274a3295789b031ab46bec6910dd535e6192822a9aeb01d40764cab9cda39e42378e70965f196c5974b4f831606da597c041165d2d06020865b27912cc600f93fc965f10d499593c895571284baf4981833a2d0246bc65b2bc51ece32d957a8d531f2c046463b89c61b2a30dc64d086911a624a83a6875b4d043be43a789c64dca1acc37b070e0612156c04d0c75076e74081db0d520ab41d383591d2a1d8c75a43a78cba0a2c74e828b1d76214c02694f70da2148c9e642ad8d52173c2de9789074e186c1d682ad084a125c24d979f2f1e3bbc1258ead009a13b476b43ad8c360e9c354872f0eb61d4c46b8ebb0516003cba242ad874e186c78f83592f122cc47a285cf055a16f42e285cb1c0211ac35483ad1b8a3ab4234824b032e5dfc777461b8d1a500c157801f00f65df411b446980b63d8cac19472875b1974346978908d60ab42e785c50b7a172c75d828b00a2214c007820f28e221741bd8e011e8a3c7c7b18e311e0e3bbc02d81a12ef10e9e3d9865d0d1a5e2423582ad0d5207042e283a7075a172c2348ebb051601440268853001e00b4107885d1dae0dec26193cd2e8a126c3a9858706aa060c0c689811bde381c6fb8df51be6378c33d856d0c35260602d8503010e3c547108ef70f8a151ca7d44698d1a0ab435489810eb62aac03f846911c92aae2e785c50b7a172c5974981af120ab42e785c50b7a172c4c08de9155637a424d84fd221526062e2868d2f120ab435485cb04962604212807f11ca126c9a1979f0b1605ecba38def09fa3b824c0c6a904960ab44c087631e52) (q (ReplayFast.packedGroup 6 0xc540f7958eb19f17cc27558cd82be09fac65c0cb0055549e1689526b1930fb45f658c78cd257a2ab5c2d12ad55d563149754b18b4dccc6257cbaf964412c62c55f06221572c61c13d005551c61ea9470b1830e643cb5207a40e486ababd25924ea11fc7f35535a20a09dc89d55298cce111a963c0452a52027a8ecd757022d46a60b7827ea33f1fcc0f0427f84fe07828cdc3e3258d3eae3b882cf2a693e9e0338d789f4b3eac7e48fa70486093c7d24fc99f5609441238fa49f4f3e9c124919a9f573eac7e4823f04963e927e4d1d904823f227d5d1a9233e09147d5547987aa013c0299478b17f0eac1ce831ab17b4b0c9da54bfa60e52fc1db58bba5da102abecc3c12fb25d326d7c0cf1b5d62e61f198b78c0a1fcc0f158b587c65caac59c87d0c0d5a9e36283cb2d4d62c62f88e4ab15f60e4a3e9042b15b006c007815a85330fb414c58ab82de0792c16c721305962a670692ff2fcd206640c96eaaffb5ff448256dd8dc20f24b6e58a7a68e06f2c52c6c3016a09eac51d6eb105f4c3c7ab4299a58620bc41d81dd05320cc2c17d30f0ef954f60bb822f06ad0d261a49364aa4354f4a904ec98be23b2210ace2b042a19a4275553d82c254f260ad82f182a301c1af8c1eb14317c42af4ed78d7e3b5a7bec71d025a3df2a54c6872951627e0928d02aee356d43369770b13b0b641db433387d20ccac4dc3ff076d626611a93e500f606ca06ac5f3027e0352c4bc7292c8d0a8e1b082190546597c8ef540982de5022a4cc3d9293138262f883d901a63822c4ac2431fd15fce1f597f2b1270f44b1b5873824661cab4cd69903c1035606a81d2b123211c95c9826b11f0f043be47118d2a1c42c46c1272e491dfe1e3877eb1174b343bc9889a6661eac1708278a99f1afca67583b86be5e42977d83b25dd621e33486cab10b1cf4a2f47dd8fba05c2c41c73f0f2d62061e8987f8f3658dab31c3c50246598c75b587d82320bbac3dc3f128c90bc616482f0b0f30f9498158778abe1584392844ab0eb18e431f86ea85e71c742ef812705e5613697792e702326132c39c127179961c61e38f56b0df60e498a8e5eb0d70f34c35586d86da535c75b586b9202242496dd84125b561a6c208848b0cf085c42b58658dbe1b8c66b58638c521bb2c30c1652811617e16a8354b0bb4ad461d54fd883a53f2c2dc1630349607696192b9303a5b9c06d985a91e711f434288f2b0b71b5c15d574987f65d22c2cc68b0c89615e1cd8354b0ab4ae4b755853a58a410abf7c3ab2fdd53f603594fd1ce161468218bd0b09f0fec39f879b0f25613638b92d2b0830f34c20540987d65022c25c6630425612615294f0b08f011c10942a38dc248ca14fc2a307260a7ac22c74502f6215c9c7858cb0874d142e393b8b0831fa496692ef05d64b9ac1fc7250e424e4ac1ec65f0e5960ee17692e6b0730f142f0812d038d60de1ef8406a0870fa48215835adf2597c3cb58338d121d3ac18c7e9038d48ae127922aaaab0154aaa56638fd620ac177433382de0cccb3181e0b05f60bc670836b1a2960be1b0836519d960b639286449f67179c1e68fb31b6d5f2ebe59138b057170427658298852108c2ae582787ca596ac12c3bd04f14e4e373939284fb0ef413e5823801e0552c10c3f103c1607e1f88df6b03b0fc40f1581b8bde13cc2e38564b0330f5cc0958178dbe461ac0ad7f7008e0c4ac09c1412b9a5b82bacd7591a2a2cf41b48c1eb0230da4857580f8da24632c06c6370d1e4484015580b83424012c04c2af2715601e22d84ae818709a40619500ac931c5cb24580591961fe2c01c6630cbe0c62c00c533268b10ec9a257ff8cca1b32bf7c78b2fdd5ff646586fcaff750943bc57f98bf61e5abfbc3132fc60842bfac6690d995fce3998788afe30b3c39387231e5d51ee3ba947aafdf0adc1a957ed8a6617bc21d855cafd74ae4b7357e98bde4b4a196c3eb261a0cb40f054838ee6520a9bac04b009a0c627c7c5ef26e93e367cc8f8f04863e32ad8c5f307ae56c2bf3c3bd08115f963fb87e503492a7e54f8aa3005522363998e790b2e14b40b2888cafb71ca42f897daab9b5f8cae68312abff0fc4aff56bd87f65af2bf1c3130cda0c5abf0c3d702960c6402681d0afbf095c7dc57dd862a0edc0fb825504f15f6e0a792d2ad331fdc3f281a2ab37566c13e422387ca1022110c22304425a62becd2ed08115f5e97692e6af77131c73a54b38bde13aa7dcc6e329653ece3f897ba9f4b3ecc7d2824d1f715f56bde954106a95f4e2e485bb0abd5ec6bd88f912236092489c57cd8bc25f32be8c4f922655f3e2f083bf2f9b04940e357cb8486446ab4dc1772d355f2631b863d0dd55f1e34986eca8870fc416783532f7a1cbc0af9442af8b0f3497745398a721ce439194faaf870864897544187e25104b7357c1a25e0c9c8a157bf8dbe464abdec2cf06a15e9e05797a6af7723ec3bf57b980de0602bb4d7691f815ede2a48130af6b0fc473c816f28815ecebd9824b048a440abd9cf8f047e3e32bd8d7b1048e09147cc57b1a24a09447c757afa2e645d437a9170af5b0bf41db57aba3be3f0412591a4af53093488157a78f7a36dabd2c7851c0a2402bd1c36922355e7e167873f06a55e3e35f8d40af1701eca015785acbe5be43c8578380e25502bbfc07110b95df623586a0aef3) (ReplayFast.packedGroup 6 0x1fb668f8d5b059e3884b2986c118f5183639787ed0e8a1cf468d8d211c421afc68c860d0a1a4c4a3f6cc7d0e7e17e45d287950dae5f141e087ed0fe2232c47d87031eae14343068d1898fb18b4397874f059e594c9588c7d1aba1b0471052b187ca4ac4111594b8bd65872ca4c5eb2d4943de934858511ca43dc19291f4aeef5ddc91a59458cc2198c8df91b132661224a828fb0b2874c3cb4b593d88ca485ac9dc399073616147188350af8717a42ae53d9847e3ed283cd0791fb54a969528fb1047e3f42952d7ab1fb638c42378fe4a507171c2dc855c9f8349dc941854524853886ca192a497bf2f7c7d68fcb047e3eea5efcbdf049609148d04bdfa35609048ed42a38eae1d6c331865d17be0a8cca290051c42651a151c7570eb6198c32e86890ea6191c352866117be64f4151862b27b21b047e05205808208fcbe19205100a1514c9ad37108715f0e104823f05d248128f4d93323d208fc90b4fc189860b0cc11993b058264d47e08c8918b2312c38e86ef0dc64a9a7e0c2c12f86147c7e080ff243d5f0ebe18c770b2631e2c9ac5ef0aba171ca5980fd09e55f0e62187452ed65f0c62f53d98d820b0cc1193d918f62bfc2cd85a118f264d463b53d9a7b22c1c2cc859f160a64d458159378bde15729ecc5a50b461674644993519194a26020854505d24f627e0cfc1091241e68d8824b24190a8ec9e8bdf0cc2198c352862b0eb61d4c344875732921afc36082a3251241e27e0cfdb1f623f44237823f1fca4e3c7e05289b26e0b0c63f8c750b462c0283cc6c10d7e41e41618c750b4a2c0283cc2c3299d0a8e36086bf20f20a8a90fd10b248a4a2490f80410a8a4f669ec8438a43f442c94482e9243d0a8e36086bf32760b0c16094cf18ea314c622859919021d1439e8c610546321283cd40d326e64ec16182c101ee1bbc63f8c53188a1b8c38e80e720f165263ab865d2319651e91791cb047e4802ca2d1cb049648bac9fce310e8a23922d7c5450b5d55069139541237d64f65ef87570cc61d6c91391bf047e47d4710954184963fda710c071058255025efc6610cba198c352862b0eb61d4c34487571c422f7cc11c5250c1958b600d982297bf1d5c34487530eb618ac35286630cba198471084010c8e64f4c9f86c1328a58b42cf82c317bd58b6200993f0d8265141618bdf17c616642f7962d17c965161618be6b27b130c9269297327a14f4926871d0a96489c8df84c3080201041038803100a20dc9b88e7506ea063485299411fee011404f801b265e0552ca0c473032a49a42c290f6b27b46fc94b922700825674995d32b08713886c9e8e210d7e4a4c35f8401327f4a9491791cb24a60ba402095e108de567493788030b0a20dc880819906e93886c9f8c23186230b42ec851f32821664617873d0a6638846195941a5261b041618be0b27f64fc38e994532823002ca2c6bf32874a4c2a29252b27f64fc35f92a4b27f308c618859f252d64f6c9e9937328664ecc9f8c01185a1c7495286c117c20f4415e96f717e20fdc61986ed0dc24a9ac9fd937327664fc60186bf245e472c17492a4b287507c611593db27a308c35f929324a648bc8e595e1254965061e798f7083164f6c9b941f327964fe21686bf24a564f65788c2d0b460b0c1608be10dde2fc436086e3251d64eec7b96f2b27317a4b1659378bd264da710c55d0b6a3882306c5eb28c61832c9bc55d0b7e1842c9ac5ef2c5964ce8dc846f2361390e1dd86c11c8564c60b083e904fd64be2f492d2a9875cec3658775298564b6be2947d03c164ae75b947d1bc161861649860ac8f0b3c1bc9646b2530f0436096752fcd649e3458460a73b4e7430359258d4612a2c91c0e72c79210e12b88432dd53ee60738fb8ad3b397c38e969cb2430f140e3591f80ee4e22ae3c237046a18a4ae3579f86f65e7ab84c5f12e1136961278da49e931ca47a44eef80663bbac55c3e93155531e2ec94c69c0f0f5c703555b878a556a2c1c07d0b056476019910a872f09241cb480980d62022219c41b086559761f5965cae170f04b85457387e215cac88c07528314ba620d92e89c170f2470543ad8bb20eb2b76c07d2dd9577e1df9910aa731d142c341518e5260a40a895392bbe158ac8dcc212f6a302a5abcb450b322d5ac61c7290882630c2b04caf87ca0f841ef8cae9fab3f542418ff0b2330c54c8bd2e3062552be0bd94aeb2275a8c5ba4a85b2262a142c98a7eabdb0f04af6573d870e5cf2c8ac019001e0362c89c5990b3e2ac2c88d4d7039155ae09a956ab21f4c54b51590d87c63782c85c07b28314b66454860488cf01f42334e219c424b628cfd19f0c09642634c8644b20f013c2255905a6aa161ac81c24f048247aac80c5711ac963fe13686b4a8f351e422458fd8efa4b341f28849080963ee3148466b1f3171c2dc8560b1ef0e8c1cc8314b1eb05040de5017899a405ac79c3e5273d4f361eb93ccb1e3133453c55278a6e549ac77c537031563b6245923eb1d756cc14484eeb1d306042c458e783422bbac72c3bf0391638ec71924708e64992c71c47f091648dac70c5850ed5088e1e08222b1bf19a4369556b8a7655aac6ed373088e1ea43358318b1b7197c3318314b1b3636459c859b1a8963662d085931675635e1f297d8b1ab56f418a547980aa51e2c69c387037963461eb96cb062e))) (q (ReplayFast.packedGroup 6 0x48f492bcf650dea462a91ed0f70d2210ac92b8f5d1da2192402f88e9092648f292bc66f08561bd437c92571e665214ad7880d1bb21f240178f4309263bda980c02f01114a9e02f877111764b7c11482970de23bc428180f71be14a963388771243e3bb437a8ef128c222ec96f9450a52f1b7c66152898ee25f2293dc8b91dcd49ce37a8ef0a4df133421a52638dea487c74152579d863af476084691d99487e3ba921ea4ab1dd4922c7711af948f678b8eff1e8e1a4487b52358eea1bd46d4921f85165fd290bc48b2b7548362448f40a40b3d0423f8da2a3eb47d46d18f1708e63bfa8fad1f51b2e11f477c51f588de12246cd51e9a3d23bfc2418f2ca3d3121c2468efaa3c71d042c351cfa39e39ca8efd1df08e211ec77f51df9e2e121c77c51cf88f639ea8dfc1ab26a146c676f806b1d71440e761806b1e2543de3ba877303de108c3378644a1cb3d0cbad8f2ca1a319343258f0ca14b56cc29095bca0f34e842e850698a3a1afc1d650678c9a11c4a11502387a60742804c5450cae1c7a7fbc41705893f967c6824f0492440a14cc3e307760b242018299108d3f6e1f193ae9c43039cbef4d8987961b041d64a8d8bb262da054c0a91c410576424884f0fd24b3443e815d25cd269601a8653086d20d611f8d8890670f5497996670ddd159e03780450acd18664d28a8d1fc910e61928373106610e496f8618887320d441988d325be10e27bfc46b03fe388634486a69a37346c7fb819f1efd346e0d0819b2149336ebd58245047e3ec2116c22d24c648f42409268951b48f42449268934b26947fb847324992696237847d1fb508b6116924d08da49ea116c45108ea08b23f6c9a513520d7c4cf478980665e7236dc2891c7116ae0cb856f0b5519f614494908c43129c353460d8d0a4fda151c7570eb6450a116d24508de498a0ffc22d0152198432e8757054607fc929846f24dd07fe151822d03fe02a433086630c8e1d6c3a98757326645542378041242e49ccace8545100a1afcc9a44398e3e1884abc42a38d1208243528464845b0824151822d0eae49a2116c7570cc202a4104924d08da03fc93d42098cc21d5c104924d0eae08247fb87570eb61a940548209244e07fc3318753006a11cc8df9941252e579418f90f6841307fc05486610cba198c35286470eb61d4c3ab8209200a12249294209841211f4244920d034248f492b91b10b0a00cc87295e5063e0c9447291e284131b0435f8fb120123f6c2a28b4100824caa0ffc0a90cc2198c352875b0d121d5c30681ff20f25504244846f254a3ec43a2823f2f563f9403f885c83ff1d5c3a9865d0cc207fc926841b0c1a198c3238689237e4a5c94981e7047e010417486bf0d721b048fa82092a1a5dfc3ff8805252a1d149b89505087249a438c867d116507fe30686610cc61a243ab81ff236208fc8f1949b2a1a5dfc83492550e8a5414281923c83ff1b6c36086bf0c1a02a433086630d4a191c3ad87530d121d5c240846f243e1e243a2977f23d248148d2858500e603ecac8889303fe408c83190d100ce473401d8325053619fc21c930104591e2623786472a0a651494492728db702a4330865d0cc61d6c344875724a6651c237807110ba49bc3a295048c1b02a4330875b0eae489c90684891fa202a43ab875b244e1984906846f0d4a1a24c9e4333a20a446c1208f9085471a94448421f808208220ffd1b1239e15148df40a98546198432e86630d4a191c3ad87530d121d5c34e860d066602a40ff8bff0fda0d9466d41ff81521d5c34487530eb61a94331865d0cc20a8c34e860d06660f04323872f043e0dac0ff920d246a48bc8d783e508361c6c35f86b903ce5a2c73a884710aa4ae445986db0f11087e606835f241a48bc8d786bf0d822cba0ffc0a90eae1a243a9875b0d4a198c32e866105461a7430683330c8e0dac9069235245e46bc20d871b0d7e1ae40f38e7510aa22cc54691df043e07fc2b48d1a951b521c47296f920ce485c1578503246507fe12086851fa2541490b41698db622ca054c73f0eae1a243a9875b0d4a198c32e866105461a7430683330e5e02a49588cf681531a9439f831f0eae1a243a9875b0cc6197433082a30d3a183419983c10e5e4ac46158d1b15222a341b583e30816483491a922f235e211c42486bf03fe0b849618e750f5607840f18855015205b40b4433399ca0ccc39f862b0c8e388469d93170dbe473417492a69c4334ec5298a4f241a48d491791af0e361afc35c8e7510aa22cc36d86eb24650cce60b8ce50e5e34341b082c9244e48bcbbb86bf1a6a34cc2f7855d0a660ccc69b460d8c8e1834ba88d0d182e54cc16d87ed06d22cd4b9e8d351c421afc3608d3318d264ee1ea80d105295d4660b8745059e34dcb29831518d264ec360929324de651c2b793552201183616d86470e5e18343f69751329e0dc4595873f059e2d14b29831507ca2bfc1eb87850d822b6c48092cd2f29653e3978c0d0e7e4ac4615575186ca0d9c57747eda41a48bc8d786bf0d820104ba8460d86320464c7b97212e7a18341ef87ed2c530f04b144c7daaf64ab23f6cb6317760d94bbb92268c1b18343f68c7d0d82653c5bb8ba532a30b3cb29594f8bb24ab4ca6c7e9262722a49574d1b9a361d1439f8d609a37347439e8d2098fb17641e0877d1c4223e45dd87bd2559) (q (ReplayFast.packedGroup 6 0x159c0348c0f855a3a0a034cdc91bae01a46e042b990b61144254406980d235e427c8c0f1b8e0ae46ed4dbb89f637fa607c4fb1b752606ae1885b08a2001c6dc83070cd226047af4aa99de626cc3ba877307520ebc0f786630c8a1a3434483531da63da41938c0e935f216c91a89b3000e308c22887750ee607bc25486632f39234642d923508a2001c71289af18465f4c4688c2d1c5212ac2a293a31c6d26be26384c91c5e0ab46df48d19c52216c228800707420ebc0f797d311a219b433197e31c6e260625497f491a311443ba87730b86172446885871c7615b44dc8c2711d3649432248d19c4a1dd43b884f9263638ca42dc0070ee639ec42d89810cee234433695c32fa61cb41848e6f0c9a536c70d88e91c761d4471e48e988a21dd43b985c30ee21724397856d11d2161c4dc8c391c2e4fbc36f8e3291a3260433b885b1cf6234422880070ee616ec3b885c903de15748688aa91e1a1a8445d88bf279e20dc44e8e491c5a152470f993d095a365cbfa94932eca0b6c1838f110ad2165c76d89af06e618a4a2e4e2d8b9216ec2ae80071c592aa673d85c90b7615744c0885b11a211440038dab155238b661280ff09592aa62a280ff1b6126064688e7e90b739ec4688451000e1dcc07f84ad15523c0c6d3806110b619b4ae197d31c5a1cb44c0819d0a8e0c240dc87ad1dd63d6412293551d95216e4688aa91e0603fc6d380351cf6001c7aa85451cb6215442d885f279e4d8c3e594930b563d6472a93551d963bdc7ad8eea955303fc5548d9704923af4ad2956e95533dac07f877332822aa433695c306125f4c3964aa9a43e39ec2e485bb0aba234422880ff095a001c3b88aa91ebe36a42a282491aba3b34ad286df1eb92aa673d85c90b76157446880ff08a212b47b599411ec23d9c5548db09ecf001c2e685bb0a8a1b0435f8c772f8e35427b0d5a526561bd4ad28f670eb23d82ca0cd93243e09246ac8eb90dea56947784f6b8cee234473d845101fe12b400385cd0b7609441238d971b1e3dac90f99410cda570c98e97d31afe13cc6bb8547099a3542ca0cd9706ba36c42a288651b064d543b54003833e15b400187acb27b011c1d085bb03564eec07d81d6b26b399c1238e6a90cb06644325933863e15a46c64783985630a42ec85ff114e22a495c92cd0f0a1e0c1c686f50ef964261288c2b2562305ac2cc697048a3b2a4d7d2df0eea1dcc3b889af1856191434b868f1d7a3c243728e70afeb309438e8bfeafd70d4c12293ca91d301ac47457c7851213caad2c7750ee20abcbe34f6ba43e36a26dcc0512b49356677682511b512aa61248ed291a31dd43b985bb03de198c6ac8db90a46234435186451662009400b984b02a23dac3b887750dd63d1c0f78773155219127b5c1ef0ee61dd43318645004a2cc42dd8017309605443b886eb2fd63dacbfa8aa98dbe2aa2bfacf091eba151435f8a989ed75fd43ab87531ed55fd67b4875d1edd5fae22885c30ee21724397856d0b0e3d84befc6df15913d860038f091e8e3d747b280350ca6524c431933927ba3a547b095c31c655eae36f97778e065fac4634aa98ee22aa455d86bf1e0a3d0c2a385451c5e570c7af4de798561b845f74db981ee198ca648e870a06379a6acd21f01fe36a46cb86532eee36e46d88d970cc6114400387750ee6170c2dd85c903de1cbc2ae8da30b0e15142b68d5915625e763518644aeef365c00395c31afe368c3b087531b2636d42b6932891a31dd4365400791a2001c7398d872ec711f473d54fd8b9a16ec90f867d09e548d62e685bb09da0ab4275520d91aa4dca8f4c1e929f9439678b8f4108ee4392468c00708d617342dd8e8901fe03e4278937311a247a478b846d1e5947a6240846f1e25234677c8efb08ea3bfa003c46b0b9a16ec9068007246a234474480ff01f213c49b991e891a35504781937301fe2352003d20d2a82109423587750b9a0ed42e185bb03de5d8c781866f2aaa4dccba887111d963d6442988d51e9e001c3288f5511a23d0246ac5cd0b76214c36d84f0800f5d8caa0920d1e0643dc3488f530b8610940f785bb0eea17341da866f0e223d64ba88ecb0ce238e4138846b2b664dccaaa8469118a3d3c6eb86ab1e8223440038f5491a30b6cae183091c5a3bac0ce88e2800f00bc0f4853d09860b6c383871f11a2235445987d1000e02e2bb1d20d09265d8c87b86911e8e1bd44298f42aec74954ab7cf090dea487c7825235a41a365c87b86911b5a550491a8da6a41b483424584870906368c07f8f2ca41b5504235920d1b4e01ccab79541241a369c2358073008e10940f7975104263b2cbb18f3109023d02bb1c1e905b6027c0c6841b0766173407a80fb1bfa375c056806500564b1c0818e2d0262151c7a0554183de198caa057518eea1dcc2129908abcb35343728cb685270c4414955bb8ee61dc434b834f0e9d56de02895b6ab5f367c2468da2a90319342459480a6434c84ae84f5b8eb23d6a0c3c5031bfa01d40859377030e02ac0c68dd71e8200bc37188f29b7336d43ab8db8aa831dd43b9842530b12026017847f2ba223b4460818d03421f2440495b900ea37e2a48c1a1033638a2a43c64911d9521615a86f0a8a300bc0188dbea7ef01d440453a180aa5d8a995d2351b5948f687b866f08461dd42e683b50b8616ec0f787110d22) (ReplayFast.packedGroup 6 0x1e0c3b74981809a43dc347932a8f070944c848aef0f3e06843c148e981fe1c4477693850d1e49ca39bc04d2aaa0e841d78317029238e41d380ff0a7a43dc33882db000e550434386890d1a1cdc6c98edf1dda3b9c7788ef51d721074355949303d2218c77986510e0e523239bc3af07521a2434683530ee226044748737181a2bbc6f38367057a305a4c0c5c30b92161c6c78db51b36368c193856d1a391cde346868910b609140308ec71daa06843d6471187420ebc18b81491dd63d046d381a115de61649c24431809a1cdc87b868f0d2a1c4442984311e391cde4c08c0f0e6e1a7442a804c9afb0f344099794985b1264a834c2586f64e12607c50d009a235646a95bc9663183c3d04aa99e423d942b68f4693671c1ca3994050e3d1cde39b804d1366129473f49b38a1a483402649b1a746234239bc737130314343d8c04d11aa1ec4ade47378e6e1c44026866f03de214c78e8da91dda5504ba88f4f04a248f239bc7110a1a013487b8451241a214c2188687095d1c4639b850d009a43dc9068711094a55043438d9b09f236b2388c04d0a1a2354ade86db241a555421183b30b9a16ec2e481ef0e2212bc0798093015a630a42ad3852aa91c46026850d11aa56f4aaa866f08461dd42e683b50b8616ec0f7871110a91cde041850d009a555416d90f7241a2354ade87b10dee23a425786910e6d23a634386890d1a3d947a38ef11da2238e0d088e291a336e445a4855a70a1ec6026866f00aa16ec2e4979a8e6f1bec37b8f528cdb01fca0140698dea3c82026c66d00d25504026850d246a1dd43b889811e3a1bdc39b466d809a01a43368f1b11a21bec78e466d8cda1ec442a88d10eea49147ae48d1809a143491a898090ab1be402647b18cda0134286923513023d3a336ce7f0df60136034804d0f6219b442a80ff1b4d2156aa080ff1b3519b63d8804d00d2215478d866d0ec63caa336c06911a21a8c0348edf0cc619b43ba877303de1914474866300d23be4a7e931d136613346e648e983de1dcc3ba86630c8a005cab28029004a2cc403482451d820afca7748d1800e4e5442dcedf07520ebc344868d1e4e5fac7604855aa8239fc3d8c7b100d239ca3d8c7b124aa3a1a3d8c04d0dea19b6034866d243e3c7239bd76d1e4119b6aa0866d243e3d3a336c7750ee235f490f8f051eba19cc07f8da9006a19b439b46d991761b6445947379e0a001c7a187311ebe570ca6d8e2e8e634efc9ee466da43e03fc6d48035000e1dd43b981ef1ab20924766869911ca4e34bb8831f0686395c7af918b1e8615c439b42b982fa162a026c775246a23a40348f132a823cc439882b91dc601a478995411e62013477d864d000e1dd43b8869111a21bb414482af1b9e3b0c99089ae857301a478995411e620ae4761807f0dea500c79a42b980d23c4c15c8f371df619b4aa08f310ee21bd442d466daa823cc433c81e90c9a106c21280070eea17343b983b50b8616ec0f787111b72191479c8e250d221c1c72c92b71e690ae60348f132a823cc421287750ee607bc33686450d221cc2026cefb00d23c4caa08f31246a01346e788551e6613343d88f3705721b045f048d184a2091c6cf950d1d8521563ba98de8f633bec26687170b761724796855d0a8a1b0463f404d9df6001c026942d04220b6c3368f3710aa0c1c71287b10e0e3ce43ac8f3c90ab01a478995411e620134108866d055a3ccc91a88551e6e3bec2dd85c91e5a15742a28c2d0d8a2f8a42dd3171e692156771825101f2367a398c6f51e6901a6034885b1ced0ae633682111cc2011c77182511b3d01a63ba877105725db415c80690ee2521439840698572569442d9235130201a437d8ecd049236a40798dba8e6313ec6fe42b989f23a1a034c85b00d248d43ba82b9310e3c1215cc85b00d23bec15c86fb1e050ae6331885b00d23bec3ba877303de1bdc784868725121912034c85b246a001c3ba877303de0ae4398866300d2131c6e38c2280d31cc433182b900d2046442d9235000e07bc42a97d30ee61cb43a9876105b63cb479c8ee30a8e000a42ac1190eea1dcc2dd85c90aca3cdc6e086bf1b8d1cc615c80690232216c91a85bb0b921cc4336856510aa1bec79b854b181d21567988f55098e152c61647318572194c034803f10b648d420e80070eea1dcc3b881ef11a23cc426389b3136230cc21a86b90c8a215437b867125be3d4c45993ef0d1e3b2c7ac873128ed234615c86fb0572194c42d8007263a373c46889ae8573216c91a8775057223a6c438f32857301a408c885b246a114400387750ee607bcbe982b90cda2aa42a38c25136e23a2554c7750d963d0a15cc06902325f4c42d8451000e0ae434e84a9184a151c2a58f4a857301a408c97d310b648d42288007155237242a58c250952260415c4aa982320e842dd80af099207646168b650a9604b40928f5518022bc41c38aa891a34ce445e906680d316ec2e488d12b8615740344dc99ebe0ab46ef4dc793665e726e0cc250a8a3cb2034c06911a2216c91a89811e66570c79b8f2d0a8a303e35f8c2c935f00ec93749818eea621a034c8d12b86216c91a8775135e131c03486630d960ae633187750ee607bc7af82b90c8a1a1c218c4f91eb90ae64db85451e8501a626484c7000e260415c8c25085e10c40348c0f1bae5cfc6bb4069800e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a666c685e70c0a38b454c8565084622a43f492cd1b6e5e5405786b70a4613ba716c4ff1c5a22a43f492cd1b6e1334bca4e2d9b1a374e2f38604953336342f3860509fe108c4548dd315e22a6227fce2d1b1a303c2b285e7084613fc57888a90c0a38ca27fce4d09fe36346078e55156939362b285231c5917d62f7982889ff38b42b285230a7a13fc6c68c0f0bce071421185f51c9a181445487e9259a5f1497385491dfe3bf497e44ff9b1a179c7268605114e22a43f492cd2f8a4b9c73085430a9220f431e8637084a108c926923709fe492c3c686ea9cc3109c2118d8d0bce16d4726860511524b34bca86b70fd236dc05784f315e239567128a989c9b38b46c68c0f1c661592712c3cd20d1303e7128c0f084618243058e6f1cda4bf2724c7bd1c7b0464be24e33879a179c014801f002e0094291966f153d38b66c68e258846451a6c6cd8d0ac9387e3f588810a9d379e55a8af51545376e1f284069b1b14642868423084a12a46ff8ddb1bce17ac6c64de78c7a18bc36581c50052005c6e08155079a108c6f387f111f63d5c54c8935024a422c68e90909bcf36dc0578e1f1c02379c49a4e1f9bce2a626edc50d079a18f43178029003e005c2118025128e387c3658a9f1bb63d5c35f88f924a649243de87632f8a067c9044e1f8c7a18dc317864108462bd455a8e010fe223ecbca92f70d6e55b4a6e4dff8a1a108c212809d0955379e6ed84231bce37f6265914c9bcf108c8094dcf9b9e2ac42d0809d1281373e2c9859b013a24ea6cfc5e7255d2bc63f492cd26825f122b2cdcf1516179c6cf8a7f0aca2bc445486050a1a2bd42888a789b9337242ae4ddb8992131c6ac4dd7a62a5e522b2c4232292375c45487e9259a15946db97950bde63c26ebcdcf1bc62a2a6cfcdcf1516179c2118d9f22924f546e9c7e9259a5f142a592e69b3f373c54585191b3d373e6e785eb14f2370453f863d0c5e108c36586bf22e634748a64dcf8c7a18dc6e796a512022a4c3758af10dbe45d26e7d6a52d1a2a4a6e0c423085217a46e08dc98abe371e38b81192b3d370621184292f8536ee3f88dca9b4f1dc42fc92fc8acb108c21487e9259a5f1497381190e2e15926cfc5d915e24b626c6c42708465ce427686b71af702bc6acd6c72f2934762a285472b3d303e211915495eb109c21184290bde1574a5984ed0e2e1adc0578fb295e34b343f4842325ce5f1438b81190a92158c53f49b3847e57824c0c33b29bd23a6093812316cd23566018b5d024a2ba242ac0710b01202602d849101111eb602e87ac8f63018401993ea8f5b00cc0ca824b01151e0e851819b24411dde1e586c10bb21df23a1c653135d15662ac917122ce11dc8ac47378e6e42cc2b891628e6f15bc2b690c08e231c44845854521311c462a4854722a11b6e27d905a8ab315648b4847b22ad1566246847522b5155682984fb22cd10c625286612991061e2718665088e15642aa94c30c1214a2026c6ad30c61b2a003c041086d000e0268187000614f446a4003830e10c43888ee31e5a013487b86712aaa0b6c00385c307520ebc2e486db1e625504344868d1e263ce42c38353220621943d680031c9a06847128d8d1b3d1b6e0c384310e223b8c796804d21ee001c36d95c31c4a067c9318f350d221a4c3478f1322061eb479c46db830e10c4796804d21ee555416d80071e6e192c36d8f350dea214c7994711830e1ec236dc6910d261a3c789910313663ce20c3c04d0e86125407f87830e6e1c4436d804d2aaa061c18495c30e2e10c487b86711c7219bc21180070eea1dcc1d085c30ee20ebc2e487292b7a52648f1877704a2091c6c793ef26551dde16d880910aa23a461b85d90b421dda474c5970b2606f457b48559872164c61d47778c0a635c4548375259a20dc3bb88bf28c1202661a8b670bb238149894743830e01343a195548f0701343c195b3094239fa3c1c04d2aaa1ca40c347378db60134aaa81870612570c87b80071c3603fc6c98737033a3bacaa086890d1a128442d8ef5236256cc29e87ac8e6f0134aaa818706121cdc76f84950e871ca4ad94737830e570c02695550612386c6c980310db606743378423000e1dd43b980610e6e3bd4a4987ad10d214f43e595bd09ea022c2718eb91ab24fbc939473780c2061c0269555061243dc00386971d7209249524711809a55540c3872921491b6e0269555030e1ca40269555030e0c2477395c32b6656f425184a1092a13942718da31e823c5c7a1945129220944a434187809a55540c3866f1b7216ec2e48561214a0e143b887a11d25061e02681872b66148cade43a78d2e1daa0c3c04d21ee19c4aaa82db000e14f41d384a3094212540c38d931dd63b9c7798edf0c9601844d98ef50d2e3ae412492a724f5061e02683a70876125425084a3074255541d78317027a0524a08853d21ee19c400387110d1e1a5c36d81870e6e36c46d18d9b1b5a363c3258865048e140c6c193f71af51cde12886970ee21cdc0d081951e963c5c7638dd31ca2192c404473795e22be456887430e820f345758af5105e39e20c3c04d21ee1a5c34783a12aaa0ebc18b8671000e3d046d38f1b1ea63b2c4328e550e861d040c34711809a0e9c2508854874f0134aaa83a1075e0c5c0a490f7000e0e9c07f87370e2223a49c280ff0862001c4c087710e5e) (q (ReplayFast.packedGroup 6 0x1b2c35f914d15e245ca0e7c0d709fe073c27f838912522a645118a37131924a628c84ff071218dc317801f002e258404e82c131ea08e449449619b120b0c4ab49298426268c199d7b30665073e0e78a0b25d625ba06bc96707822a642138423085226dc51185d909fe24a44b0970912e622a4966877d0d6e41a43608a15139617cc06b84f2936f26dc1e084ff147a29944a84b4f91524b3472f49b78782259c51e8b4f0bb224a421184292e12373c4db8e5f266225ca6e7c36b08152d3e54c8a23137e29961b59742947b259c54c8423085221249668a65147a288cb848e5f156928f6532884f10fa2124966892908521764ba68717287625ce4b984250846180c302850d147a12aa532c84f10fa13fc54c898d137317649574967925213fc54c8423137226344c385d912ce212442792cd10fa5d3430187170b263d444bf4967937213fc4a883c112ce0d94c1b49b9870e24a4014801f085237d40a08a3713721c5c76282cf169d28f66e78a84946f2a6454f8eeb151526e649483c10bb25d3447c88fb10fa21444b3983706ca26e44db85930c0525ce542860292cf0e1c4b38223059e13fc54f86370c5e007c00b8a3712e62a4c0df83d702821dc451592f5062528de1e084ff15321094211809d31ea12ac4c6852320d225e2515c3fb2f3d259e49483c109fe2a643178017084610a4523896714821764b848141147a164c30188a9259a5d3438b9721042252648348a3692530f042128d1d295e24a452683e5081229944234929884a52bc68e83c109fe18bc00b842308523bec2ec892913265c244e18abb06ca60dc42492cd2e9a397c38b8a2b070e3b2a77dc3c109fe2a6454f842308522a2c4c69709296a2ad4c1b8849259a397c5118ef9870e3bae04e98f4925324a4775835f06ca268a775c5d907823b8ebbd98369da321f495749298bb234741e0840115320e1c494974d0e2e3b44c1b884725725a5c39787a10ed13b462ec83c109fe24a4ba6871706ca0e1c317801712a23b2eb908def042124a621294af1a3a23bc47d8851125229941b289c307be37da532d2b925861094a578d1d149a5a5c397858d02be4aaa494d837080e0f9452641cf953229b421184291d96073c4948a990b6a29b476581cf14b61afc31e862f0d96109421184291a3a161c57a87a114ea1cbc517925307d61e1448092cd27a25e542a2896f0be22982494ca650b26166c53089292e12375a765c5f31bad073e7658a9914da174c31e862f0846296c36586bf24924a4c3d08d1d14ca17fc45388a9259a4f44bca896f0be22984296854b107a428c26281cf20693b2e54c851914d93b0e073907a9d0717143084e778aea437a467c873119d398627f89729cab1afcb4f4e4d8e5a1dba4ebc6bf0d82275a719c5f70b1138b627f89869baf13fc4b74a9f9bae38cc23d8e2d08462a7c8a54e33884638b421291449c5b375c2378487084a2a7c8ad4e158f4245ea6f3c50320a5375e212915908d618dc31786a7084637268b8847122913706c71847d0926122491c4da78d7e2a8a6c6d8f7270134762fd8e2c995745248ac84731f2d303e1f4919e95eb1094214953895e3151c84a4a9989fe18f43178af5153217ac2f686cb12f21afc289916a95332bd427f861515322bc46078da71a3a18f431b84250846183c25486eb0bee1d5c6558d8d09f24642655c63d0c6e1bac212915f09fa413c65586df1325363627d84f920b245d4655856d130d347631e8637084a108c8b391570c1e12a437585f722da1d5c8b7856d2fbd32ae2118425095212ac0148017013a03bc475875d3051303e54c863d0c6e25cc2f68da7152632ac60786eb0dbe45b2655cda7152618f431b84250dd61b7c8af4c0f9532369c54984fb09f24afa57ac527153213fc57889730bda369c549863d0c6e303c57a86eb2f7d303e2938a9909fe2bc44b985ed1b4e2a4c31e86370dd61b7c7434af1837e25cc2938e14953310942118a99181e32ac5784c0f884a39cc2388a9f1cfd2bc65788af5084a2a7c2ac4af5884e10a4304860b0ba12bc654c842522ca11bc8bd4a99981e10942118a9889ff13fc2128423153e2bc48a2914b08f64522578c4ff153e2bc4237847122e12bc627f8425153e456c2439158953f11ac31b862f0d4d2a668a28475229124ee6eb97c4908b643c706456b83d607b43d545658bce2114bca44ff8aca363427f8a990ad624ec55a8d1d153e2ad40e284250052005c21184ab013a251c0aa812521412a7e54c893b0ad62ad427f8565079a179c014801f002e00942918a9f096a2bc47ab493b9b1a1594293916715ea15ac0e28029002e159421284230a4e12ac04e815509fe363400f8d1d1276183c84785f70326060c85a4af58ad6071401480170aca10942118527095602740aa84a909fe363457a8d1d12761854847819f0ec644d257ad1670c1645ea578c8ef11f21ef4be28541107915ae6e08a990ad62bc42f780170052009400f8a9f159e18f431797c90d961afcc0b456b95322bc42da856b1c5a2b02578c423085237222b5c42315e2232454c8d8d0aca0f342f38029003e005c012856b0a462a7c7ab86bf11f21ef4be281190ac61ca45118eb7128e0274bb0869d0e0915ae54c853d1b1a0f342f3863d0c5e10946f38af5096a1b2c7ab86bf11de497493b856b107938b621284292e81) (ReplayFast.packedGroup 6 0x109c31e4a2f8a321b4e36f98f28c7b392c317c63d0c5e1b4c00b87a1145d280621489b9114e22c495c885126fe609c50044278a46109a4ebc3bf1bb5265e27c916e92af1b7c94a40178586005a27fc5db1c4d108e828916d0a06455a00fc3f3003d0a6e1bb938081af44b48c8829b20b500a60b08c0e802f13fc54c80d7002e255c211850d1b1100961e497cc803f0ddcacb4017a65e275c54c80d7085218f431786cd15ea073c211850d0052007c00b802501fe0b0407e8211132e53bc8118bdf070a056257ac4230be203f49964af187e23782567d7690482093c8fe45f58bea4462564d1751bce45624e1c251049a3ec24ced015221209dc8ae484387de210a4cbc997138626743608f0a9417336c8a146cf87ee1e42212d2cd0eed108e54c80d70a321b3c2118637084a455c8b6850301e24142211c423141613ba55dc7b70ef91b3e31e862f0d9e2aec4eb916a95833fbc12091ee95772a6428c80d6956b000c7538e9f0a8a3ac2558c4fd22bd2a8e06884ec953b177c29681272d392a2e079905e94ff2a6406b4a61af22643252dd82f2dcd1e0e26484c72035109e21384230f0529061f197e6945f275c8c64a0b8c7a18bc3664987a28e405c8b54951871a3d5a49ac6c31e0118de31e8637126a1baa3c1c5f30f0524d654c842901ad248e0cd9080921f0f049d647f3b21a4b14ba146418fe66432214c4290c82073c68e8923121e0f041e38a0a921f243c834893514b5248e27f85d90b22375c4c386018a321802487c4270846033c2f984f309da1adc28683ac8b2313fc4874429839e1904014801f085200a400f837b137e34740c144298302248c21284290bf61cf42c849418bb264c2491c51912451fce3f98ddc9247176430288a7258625444a09043124525469da8a4107c628ba320c2c10f360fdc4a8879b039e0fdcb8b8029003e060c53087710c7a18dc3778a7f0f2a171454580170c820b640a98a9d082650a253fc029003e060c53f4a9d8c7a00941db82c304dd2a2e31e80290c8200940df83d3058210641618385150b09bcc4e4a7f9282248c53cc16f218529069da8de1148129b62ed83bf1fb529962ec83c11fb529863cd863d0c6e1cfc9c5837f27f20d5a52ac3c120d129361fb879b2d5d291e22985048c03166c300990c926b0f8c2ec8a9d126a28de2cd816304fd21de43b85fe94674e9c2034711825a1c42300c7f30c01288e1f6992a93f7144c25a9606931b1ca47a841a9810a06a24a3c71d21311e0e06784ec8ddb1c7488a40d78c7a18dc317864101ae0f041e58a6d0586537206bc4ff131a18f431b862f01ae4cbc3658da7231a1e6c56782c113f61bb4370918689ab144c26a40d794da13fc4c6863d0c5e109c2118783144617c406b894706da102c42492cd1eae2a8c06784f331621b32511c2db09fe263431e862f0c822ad4396871d146618f43178427084617cc06784f31c961b323c1c4ff131a109c2118a230f063d5c55185f3019e13cc9e686b72a362ad23c1ca23149a251c53684ff131a23ec42892a9148e1e0c7038ab48f07288c47d885114da29344a392a9148e0b3c1bd88f5110223bc95c84ff131a1e0c51b837b003e26fc68e94188f07177c1eb87830c7a18bca7083170d96369c38b90a72e4a1e8468e8ac0949b13fc4c683d70f0618f431781411bde538436694cf212928f606793cc946f609c5674a338d96369c8c44a1182c241f2388c7112121279ebca930f2dcd24a612b8f068f0724a43c189e7142128562128029003e10a457a98e8942304640e78947156a049c51183d701f20742494c9291319279e08c89e68f07073c4a38119084a108c54f8a8b095612b42918929131a279c55a812714461e0c31e862f08461b2c6d38fd90a8e3fca4f3c423085262823c1c1cf128e0674494898d153e2a2c29184291bea2ad43c1863d0c5e108c3658da72522152c9244783839e251c0ce81190c7a18bc3b086cb1b4e1e0a494c1cf128e046421189290246158c3948a2292df0f3c4b749cb8be65bfa269cf570d7e23dc43884d2937f0b3c1fd8de4936f11cc7cc49a38a82133a4c9c3c71026397a4bfc09d037925e697f81c692df0b3c1bb831692cf0b3c1bb83f306a125461c296d092532ad409289468beb3e8c120912e839f035c54c85f514da17640e78423085213fc4b7970914c2397c47c887d255e29b22fac1cf05b62a6431b862f003e005c320842308520e2410985f5137e13fc4c69709156a1cb438e913f222a08fc0fc912b13ce0af411c45f5839e0e242fa83f70f365abc20c83d10c5e005c16d821309fe44644a881f912ad17d62ec8929039e0f1c4b384ff1bfe181445492cd1cbe1dec4bf87170bea3d5c4bc497389fe264a4b3c62f002e073c16d821307121094320842308525c24396897312ce270c55d871d0b2644fc5648361295e29324b3c1cf071218bc00b82db0426190421484232e121cb44b38973a2ee44dc174910c92cf0fc42ec896712e6229c45492c325724b340f0930d1cbe15c4558496787e210944b092c325720784986815f0e5e16324b0c5d9114e4aba494c389039e0b6c54c8a9f0c5e10943208a8b125238fc53f872d0e3a44fc8bb8a851a3a52bc5498a3307e237dc4778e5e92532a7c73041cf953e073c7308a9f01ae073c52a8a111c7e0504aa28a7f153e29e431e862f0846))) (q (ReplayFast.packedGroup 6 0x1004024866b0d421e84226847b0bfa14f476088170b510dce7358ab50ace3c0473d885b1c1e19e432793c1033e0b9ca6d880326de20dc45e83732ba20c9c246847b0ea23c9c79c8f112eb6495492b4cdf8ea23d3255ace7b1cce3c0442d8e6b1c82193c2e185c9064a019ca508d911af2202c23d936f27821d442c58e6f25c6541c71148178ad257d2275c1690c76000c2e685c30b76172477584eb1d363a9c74b8247102e0bac2b38e45064a019c6c88d791d3e123423d910b29fe4954bad8eaf0dea3aaa40bc0031d363a5c1238ea7102e39140cc83252891205e0018eb11d4e0ebc1d083150d3a17342e185bb0b92159c2b08e130a9233cc23d876b0b0a53fa275c63b02d21a742758ab50ace0bac66f876b0b0a205c76985491c2d337e2dd85c9075e159c2b082eb00060e8418a869d19e6638466f481782d219e431d84eb156a216c7758003075e0e8418a877119be574467b88bd11764dbc96f8207040600e41e586c1000208a411596a90dc2597440b4cdf80060ebc1d08315076616ec2e491df091a11ec0248f131e46514cbad81ab1e3a15847628e2309ca15246e6829528392ad642d869d0b761dc42e48ee71d8e13cc33c876b0b0a3c5c0358ee11dfe0124a2981ab0ac238a4b3e93c11e861ffc96f82290dea0a5c3788f4689d718ec0b48ab509d530367338fa71c812ad6039869d29ce1daa275c63b09d605a242dc24d04863ae2275d1cf1ce639ac73d8e67106a39020b4c63b1d2639fc3ae816909d63c02279cee705d23d2a275ce1b1cd50fae79182e91dbd05a673f8e9302d217342dd83eb1c6a13ac07f80f909e113ae2e185bb0cc201243ba87710d9a2aac30782c30f410fae1d78e7f1d2605a43ab83a90c761d74279835300060e8418a87750b8616ec3b885c90aba216c6798c031a0a337c1f584eb0d6e197470886cd0b0e2ad46808ce90e660d9477a4ab58f3e340c28f9645057a326a275c5c90b76157400183af07420c542e684eb1819216e1d783a906a6000c1d08315156a36d46ec85451de63b4c42d8f689bb30ebc1d483531dce3b1c42d8f4c9b6b0ebc1d483531db63af442d8f1089d71afc67c80ff09d530362e485bb0aba000c1d783a1062a3d0c7768f051ebe3aac7668545047e300a279c003075e0e8418a83b30b9a170c1d485bb0b921a3407c977f2f121a9c14a83550cc2159c2ae84f305d64d8410f8f051bb22aa47a185451ebd2aa662a8b9b016a33e210fc6c10d7e314a0b4ce7f1d2618ec00183a1075e05a46c98d8b1b4608243ae8db5062a36c417488f30d1a5e243538da90cc2087c6cb48f39b6a000c6c58d9307520ebc6c7835310b708fcba941699cfe3a4c31d81688f6b000c1d783a1062a3b9c7a5824b1be905a60018e63041200cc0b486611d9e5324353868d10b61ed412582411d71216ebb18e728f6b0ebc1d4868d06a617242e185870ee230ac42d8c27181a1ccc5548f4d1dea3b543da8805834223ca0b4c003075e0e843ae83150eea16ec2e4855d100a05a432e8e110d961b348fa84c304e25fd45978f0c900b092c73541698b921d742dd855d00060ebc1d0831504123984745803303ce0ea43b883af05d21964ace97f51812268460187ff100a47d438c937124aa05a40d08e5b0b2a2ba47888c050fbe5e1c4728ebc82d33d0c7a386b902d139862e485bb0aba3bccbfa8ee71db612246c94e3b86ce61ea70dc2e91d150bae0018e1b1d363ac41758e129c374f8417482ed1c3538b6346977e9bf3000c75982e71c7536b675493e9260118ee31d8efa9663018423e95168db315b4613463b9d262cc47808efd0db238b46d680ff0c7536b6121849308fe00cc2458f171dfe49547a38dad1d5a03dc6fc4dad90164dbc9e486f504e25dd47a1463b8eea368c23d84871b36365c92a8dad0dea36a4333863a9c5b090c33c86a111821f24781878980be1e2236cce930ee22cc43ac875f1e02079c77e8e2d1cc2399c7478e8b2b4a1c1c74386d9049e3c0e07f8d868db319d4bae89ad0db230aa730c5c30b923c0c76380ff240a398478b4f038b86172423d84931e0603fc7308d9a9e0703fc6c74f018006398a77ec75f1dd53bee7168e7e9dd7000c327864b1d613b46ad7849109263cb2598ce930b8616ec3b88b309cc34cdc7304b31882e2cc2765c75f0ac13b162dd85c92a1539862c58e309c5b1d8c7494dff8dc61b7c66a48db8dc64a5a3dac7710dca30aa10fc7070cb2402446d87b50d82087a6fac2e917fd379e1d483af0e5e0d4c9e54de586da1fca6eec3f72ff1376e1e680b52d6d375e1d5839d0625082634482090d4d373e0fc827a9b4f005c05f98ca9a3b005c06394ac95eb42bc7c8818f21112a7e05d815291ab23a446a4a7fb1b229fa54cc01328992a4e5498a992062131c8164a998996133491f4a93a4ee40d4264924894ff351c6a58597167929d6b7592bb276528561bc9572940315d48ac41cf87765a2a00bc1cf002d21be440886e92e73b4447c490f87ca1764487463da9ca22a231bd77b2e8518be1dd836d080d005e54f801714fd109e2fc878e802f109c00b44298bae389a00bc017085229d42c8c5d91c4d109e21384291526005c2fe86370dbe1e848c944278c7a16d450a89b9114e4b0c2c88a01085217f421382bf0c5d18f62ec8e270c7916462c8990d1c5918f621485fd12e6) (q (ReplayFast.packedGroup 6 0x13ba66fc3191c72606a606c73f1bf52ffe03c846295770f0478c4ab58baa180a098d7c5026236da558c5f729d92a7e2fb853323c5184e2f585250c2526c6a259618935f05cc0bb8da6915b22b42ba948a91e71a4c1578981046d005e00b92d491a3005cc6848cd802e51c2462c0172d9522de00b98a690b7005ca5f4817802e4b1a401c0172b1d1ffe00b982c8f6b005cbf84775802e4e4a3b9c017307d1d1e00b87468db3005c7974645802e3c5231dc017268d13ce00b9348817b005c05e44df802e5a4a26ec0172801136e00b86448057005c0154459890a5eea045c67900be193c125803308b2534c26d808b06c65524ae844db8c9e51ba22cc6790c9e092c9f343eba6d2003cac3439780be0e5c3c443b58bf61cf43c743af8b8e4dccad99555075e0ed49728149061222d21dac66f07d618ec8ac83af1f2a11649b984df09b6455c2478aef076a0404a4d911e88b306740d0908d1b7244ca1f5c3af26e612f426d84df0b9e0154ad995550cde11646dc8149027a4ddc26e91591f2a15641f598e7226513769b984db09be01e40804459ab664dcc2e395550e5222d21d7c01726e612f426d84dd0b8e56ccaaa80550cde07bc22c83af013e00aca93956b2bea455c8ae86fb22b50ebe038806f075e01cc88f90b322ba1564466915a88b34dcc2e395b30bde0154aaa84591b32136c8ab806d209e13f4218915e87d7000c7ca915b04a20924899911f2b1601dc08043b5842e4dcc26d85c700aa56ccaaa866f07d613cc1da863b1f2a091489995a72b6a22d231dc01726e612ecaaa866f03de1a2c322853908c113ce2f7845900e601b48ab915b209e532455844599b7a027a1f5c017042e12f42e381ef0d3a091c1da83af013e00aca93956b035e57d489943b5af6256d446843af80e626c489943a980e64c9a1b9c37b27010d3e028955685d70bac7ca846f1f250bae244847d2289080e2ec8aba830f14b40b4c5df2d39001e02484488003005c0008007030e07c40b4869d0c761dd43b982eb0ed61a5cc9f8645069e199c1b982031de21bd477643738ee24c5a175c01703e21dd43b9866b2ea24fbc175834f80063b7c1268ea285d7000c1018e9b1de2093c6c980f30a0637c2101c003049a09447578d8b01e6140c6f54001830e4d5c0004069806601740454001802e0ea40038373030e07c40b4863b00061dd42e687730b8616ec2e4800129fe19dc0348203075e1a5c32288b70c8e0baca1188bb279e2274bb284591c8a362c02c834f237d0ebe2e485cd0006170c2dd94ff00d2161c6134203830e0ea400085c90b9a000c2e185bb29fe01a431d8169000e0dcc34e83a1075e080c397858719ea645c3b54203830e0004001863b000e0dcc0f8877507420ebc7598697116e0c545ff4069800615a42b6856f1d6656ec72240018c76001c1b9800307420ebc00092e306262ffc00b863b030e0dcc3b9877503e2001c000866b0c8a4b8c2e485c30d2e161c1d480690db2080a1d3d85511dd080e76f82e71c4501a66fc8ef48003005c0b4863b030e001c0f8869d0eea1dcc0008667074e1912000c63b02d2193c0c383a906e61a740348eed1e3a3d7c33b942305d222f445d936f279e1dac103889d0002395c22c85692b7501a600183af074218ec18a81690c9e061c1d4800706e601a41f582eb0cee508c02988bd117623049b793cf0f92081444e8e6b002e07c41748eef1bbe39746d8807b021606ac54f802a80d305a4327818706e61b04101936f117a5694a1180688753001c1b981690c76000c1d083af1d4e3b9c327824d07523c5ca1188bd26de4f0471492e3062a13cc5ff400786e6061c0b4863b076a3bfc9ab80031d4e3b9c126864f0ee63c5c770942305b613cc45e933926de001c73a8b410a7a1cb433286c31e850ed61b981690c763a4c1d48f011cde39ac327824d2bc20ed43ff8dab1e461ed4020864f0ee64ce49b780071cea2d04103853d05b61cb433286c31e391ffe32787731b3636c4770942305b622f499c936f000e39d45a0853d0e5a19943628da8876b0ed473947b5917a5d743a88f26876b0934aaf95e10c9e19dc770942305b622f445d9339279e001c44e853d0f6a03e41da47b5876639021dac7731c6e36fc39689af0cca38ba1d9c10b035601146d043a9a6ae061a1b9c18702d20dcc0b4818707524d5c34e8f17240a439437a95a51e8d0ea6249847b091a4d5c6cd8f132eb63c74ad2806886e74d5c8ef418782d218ec749800307660ed41d083af326a0dcc3da8ed10ffe200c1d4885b1b16368c6d884871b2e19ac9718187118a0c4c6bf8da91aee0a5440b485b80060ecc2e683b50742170c2dd83af0b92124c2458ea71e963bfc33592e3030e23141898e291e860a546e8881785ce09dc5ec48039dce124c6c947ff9b1e124c76343a980060ebc1d08717062a64d41d487ff1b16368c174847b11e6366c2c283511b060c945fd47ff80060ebc1d08717062a64d4249847f1d4e3c5c01984f32b3a37643ff858525be528472847b582d218ec0018373326a3a4c73588031b463a9c76387b51bce337a401c003326a361c7338e63034236946f3864f1ce63a3c2c28c0c8b530d7cc1b44ebac1a16221b9c1690c763a4c3b884eb1e02193c42d8ab50ace39ec3a883731daa3ae470b86752782067ca6d880326de556475e9363117a) (ReplayFast.packedGroup 6 0x168455a49d58bb25f624dac3cb20d126ae1e586c10a3e0eb24cfc6e501ce5b3a49bc25727b5249636086bf13a9247629386d492231e1c37b860491d31b044ca47ed8d82278a376c1f103de0cca2a5c8570f3e1fb431c863103e2005400e81ef128e027c2a585ed07a636bcb0e844b26860bac3538a951355152e42b8947124a1fb43188015004e190c0f7815311d21cb42a5891d122a24dc376891091d3251c3cf8631002a17a4b1086150b7e1494225855e8a97009c00a81530c62190c39688e90a9628324a3c5272819152e3188015003a11ac042809f089a152a474c6310c861cb44da899f11d2251a492c2c310af1fb400a802710ae28244928a110bd25a9453898750dbe285cb2c815312d6048c5014a178c7e18c44e886cd0d82461a508c925141218c400a80270c861cb40ac8cab14b9215e42b85ed2d4a28441e087ed0c7e18c4b2c86cd142e245476889e8942f17b4b5283c10d82463450b91890ef21d7c47d913b10a20db4111894a942f1b040f7911107820ba4170840b07c6211c424883b259a09cc55680cf2035284642b85ed07825a9475e48578fda18c400a80270c86054c735872d1d4e28444ae8a17024a215a508ca11024e048c4bd4a11803a009c84c871d1b461e646068181142228e2735c5e92d4a009c3f6801502a60f045018e6b1d5a242c4c78ed186da4c12756c1231d5939ae1e08ebc94f71b7c5134a038bd25a94c3a909d212e280c53d9092940707bc84285e90fda07c43b1875d0eae422496990991cd63b1c174835714053b1e00e8027030529ee31f86310df21bd484790950a4a1b2a13ec8f711f6206c428827d072610122a5c1ef1f263de4a178f9f0a96285a506c015004e056431886430e5a24b45068a7b1957049c4a342eb85d632aa75eca09256a289a753c7ed1d4e24da758c63f0c721e4c758878e9d170f94c48968a955b0f045564dc18bd6592a54acfe51f1a4494120910e85cf44648a182e71d1529463f492cd30824bbc8824a1b83e207d4a5b49a98d82254a3f6c7ed14362944a0689a894a3005429386310a4a112c31c801d26be294450d87ed135226ac3cf861894a3286c3f689a901fe503250dc7ed0c7218c400a801d152a0e247638a1b0a4e18543b184af0962185ca1e934294371fb454a838914123b1c31c8631002a007432186a714a21a7c75e87990bf25a946c796190c2e286c4b5935f0e5a29746e08f7c9d8f18e4318809d0d4e294434f8ebd1d8b1e64760c0ff0c293af631f863114e23af4292987514ae1b2c36f86bf25313af675e8a50952b18e43188a95013a1a9c07f8615281a1e64528869f1d7b29c4c3a86df0a2e49fa54ac6390c6207c400e802703ea07bc0dd81bd1f4a057c35385270c2a50343cc875714e2286ca1e818b2d1a0fc41a9890707f21fecb2089f29437005401385e90bda056a509c6e31be11fb655d884710924b0c95c8a1b259a0f043f68f57142617acb528a948fdb4b341e0840106be0dacc208e5f0fda3af43cc8d8f181a258a75ec98f156e37b47ab8aa48fdb0d740f89821261a057c39783570fd9286e50d81ef220a450c3cc83c110924b347ab87e9108e4ae454a8e5f25de609c4c78aa51bda2ada54ad827144d286e42492cd108e4b0c1e08381152a280c8218f571436284c2fb968e9d7317a4b524a9590921fa41c08a95259a0f8c1e081ef1afa4bbc88c87990ec6443cc3a86f522252a5642492cd108e4ae472f8a950bd25a9475c9827131d3ae61e08ded155b3d5c95a8aa4952b2124966884725860f044bd8a390bda3d5c8218a95155a1494a1e4da392f6368c55b4eb387763792757c3e31d5d3ac61fe86ee9d5f397c976862e9d5b252c1f1986b2d193a2e174959e90af07c47538e8b0f323ab42f0986f1412289c1f18979325a0d74735815f02c6280c42b8a1a9d5b25744b5898f0bbe1c74c6b4e8b9d4e18c4321853d0e5a009c00a81531d16257438e90a89d173ab450497cf0fce1fa49618849321a286c74593b514053a2e1f18c0d1d16289c1ae89d69d5b1c7431886430a7a1cb48544ea7923a61bc4854d9b82c6366a751c72f0e7a4c344c74e9f8e6e45648bc8575216d3a6e86490c723653a5e0bd88569d1707c4ba388569d0f12d4ad44e7f920e596a73dc3c530d939ce24c85869cdf17ecc424e6b9cd60d8c1af89249cd724741b38a089cc7005401381f503de0c54189872902a9398629086149cbb0f8cb078a409ca30b9c9e0819f26f939168cd840a9c8313e482746ed83f21bb271bc3f9057538be289964c9c531a2ca664e23af22078270dc98d26e65cf270bc149325d384e2ef87d29c1f114c2854dfbaaa21f9a0eec15f03b937e63cc8d8e9beb166c30143a7874e397a6f8c0e720e92346010801b11a137ae2cd8de29bcf62243bf4ddf878259d42044d87ae4a361c6f04dd9870e06da6e8c4530af137362fc879d07ee1e4a4bcc3bf12f2275a6dfc7e9259a61326dac1190fd25f126d8c5612ece15726d5c42d099d36a696192aa9b470f946d0c3bb0bce61b26cdc3e31b2f5f940f04d938fd24b34be292fb0ef53646c9193b29b1f17b4b724d8b8a4e18526c3c8810fed360e1a093e49aff00cc120805f2f42534a6bcc5f90de135de28993a8812b026c04a802a886f00ec21b40ab8156012c00b46d98c660dec16786350c521b62679ce39318e)))) (q (q (ReplayFast.packedGroup 6 0xa6e1f9829a937f0dec4df4e67835a56da732c0032acd30363cc8c0c9cc7198cc234e378d8e4e426fbc49d29c536d60018eaa9b470f0cc444d7f879a6132110c1e9044132ae34b980c886700fc21947b587f21ed263ed52928f12b1614598ea956f000ca2d4aad8796593a46bc24b11ad2a96001958a94db0d747e44a65870e625a530c5a50c0d0b5e16b871494bb0fdc3cd97168a130f842d885092c2221fc1c79324931b5cf471c898c946728cc3014a3f87c6632251cd551114d283616a81732835280eaf6884893df090c11f82a32309276e3b1913c93af0b24a0449b98cb235fa4d4c3e33076410a379c6f32dd526761bd831493130efc63e498383e207cc71b49758a3229924b1c6fb22fd257607386e30a2641ba4a7c51914d924f61c09844923f1b84a2049158c7e18c43f786ca90af07c40f7874a8eab5ff4b73474b952a1d8c199455183e207cc0fa8e65225e399cae54401879a0d9420343dd87c6388a1a8c7e91152278a182c55106a20c144a7840110ae398c1cc83d507ba100442b879912e90f7620088570bee07bcb8b895d0c26260a182c94f06a2154420083dd0e5e215c1bd8305123e0f7c200885706f60d741df8015004e262450681550e2e2452182c3dd0e5e253c1a885510802215c1bd835d002a009c4c48155122a1c5c182875f2b3e1d2c49e896287bb1d544a7835107ba154249ec5f71d610f76200885706f60d741df8015004e26240aa89150e2e0c143af8a0d1eda3dbc1ee9306922b100442b81f503de0c6c1cc893d0802215c1bd89149313100442b85f7003a17a4299872925a64d442c54755929e0d442a8840110ae0dec39e87551229260e552884513d124562f3835d03e607bc48a8983149225e41ef89e91bbe577c1ea86b72e5d260e1ae83e50e96275c50483d506062124c9792cd25ee276a48ac5e7123e252c1ef874b07aa24524bcd8bb25ed253e1a8840110ae0e1c2a8840110ae17dc4a7897587c607bc4ae8978929f1e6439e8eb0927b1e64b8b492d87c664a2478c2570dc623c497b435186a217e42a88401002a009c0fa81ef10ae1e64b5e894f0f2625d4496835d0eaa58640aa831b07aa0f8c2f383bf14062452496c027003a0d443cc85f92d7a062c4ba840110ae18fc3188e6307aa1b344964915b2522452496c639002a007401381ef00465864309861502aa03642939429268624b449e891508a626724bac3510f3217e42a8894f004e0074b5e818b0ee225d42008857070e18e43188615037606dc18786210edd25d698385bd1d05253e20088570732253c1c38974929f0e6420088570f3217e400a802703ea07bc731894f0eaa0c6cb0c8154929f1e642fc8eb086a30d442008857129e0d742a881ef12bb179cc6b82230e2e21246da831886a3100442b894f06ba2574731839903e2007401381f512960d9c1a88a4892bb253c1ae840110ae15444ae83e312f3179cc94897912e925762a8895d129d25ee2928dc092bb0f941ae840110ae0074013895d031606dc1ae8975073207c40f981192f8a1f9c95c8df7303a5bac4f7497583ea07bc18a8dc7062525761f285e7077e07c40fa944312ba0e6439797a492bb07c40fa81ef12e9253e2a8895d129d25e61ea89e892bb0efc1f1895d12f2057c711495d8802215c1c3895c92f307bc2008857070e0efc0f897bd31ee1c5c506497586ae0d4c0af839903c20c4c3fa81193061257631c86430e9e450489b840110ae00740f7895d158a15b49a19132929f100442b863903e20074013864303ea253c3a7837b1cc60e641a8c18306a125761f283bf0bce25723a5c3e50e95258e0fa81ef0232049418d8729156d253e2008857129e15441df896307c625d4530894a92eb101c42392b91cf21fcc48f474b877e07d40f785e7141a1d2c4bc49638802215c4a78551077e28fc562987b12792576506964912f1253e0f8837b1d8e0d5a485c36728c915462a8840112ba215c48583c1129e102c423884925724b344b189a9311e177c4bd83e30fe6388c4c1815f0bee3a8ca2f4963929e102c42392c312160f54731837b276a258a4aec9890bb21544485897512ba263e1b6977b081525d64c485d90aa20f040f981ef129e102c42492cd1eae623c4ba86b7327626a24a9c3d50529253e4858371129d15462a8896312a610040f7973d10ae26241e083df12ba0d7c202884f10fa26e24acd7c12331254e4bd85df0aa2258c1ef81f503de256438b871d12ba0e1c18a83d53252254a4acc97b0bbe15444b183df12b20d944a749598782204c3bd4551878210040f881ef07023a5c4c183e312b2262442b85512e7a28e44bd495983e20e0474b898307c60f040f7895912f65cf44ae898f02be0f8c711836b129d263e0f881f506a20d5c1fd872f2562263a4acc5d903e207d40f785930c0609fc454815f259a0d443bd8e5f07321c5c18a895c8aa307c41c08e97130607d40f7885707aa28acb9e8313062a263c4bd81190e2e177c296877b11de23d496192b911024c342a8872f0ae2286c0f280e712b128e61f185df078228e44c48593275928e60f883810802215c515898f147223bc95c930d0e5e286cb758958947326a4c4749cd8d82273250bc6d50bd2587a179c2c905e528462ec974c941b5f5c2034a09877e535cbe74a03ae86211c42492c30fd25f3c9da8a3893c7) (q (ReplayFast.packedGroup 6 0x45e423e8053011645bcad68aab203e462c32a82770f61022e034918309f63c0c82d4069806201b4235808b225a084c8b18677040a36748ca917900d2445c1278da5117206840cb88bb228243049e7807b06825dbc9bd4069806208140369179011644b410991630cee11ac33780691b7256f403d91410a7a21948604205840a45bc045912d0426458c27d905b00ee01a2102c06d08d600c427284e322f2407c8c58205222e093c400818d032e1f5c860420589c21394036843d0876022c89680830062014c0348db9003601ec0dd88eb02a9022e036846b006219e4124808b0ce21f143e1936f279e1e2421d8397092a1394271917922c6407c8c5889d040a43047339116872f01b43c4843d011600c41cb8db9222d0e5e8b7878901060e5c37d918b09d204023c4c6710f922304124806d08d600c46ce91950c965742338c06d08d619c43c491168faf042c029843b09ca138447593ba8ce3022c234803081170924036846b2282022c88b867108d63bfc04646718cf201b423580310f861f2496f88c129425494860919502163674b8e87ef274119b677b917880d300c40298e8d00d209441279141154a445a034c21322c619dc036846b0062014c74691790cda450455291170ce243040cb889d27c601a2338ce53006119b601881a11b4a445c337931d13ba407c8c5802f290d084e036849522de084c1d446498156407a109c06d092a45bc74c8ef480db01b41ae869d00624b8c3b5406d806245040368469222d01b68a0866d225a01b47d08671042600c48bc86491ca64302338c18d1b4a0e0447291628cdb01b47d08033042600c497191950c96017c336818d22f2124ca2a95d08cdb01b47d0805f0066084c01892e3232a192c34e91790926574411588bd063e1d949b78417237a081a324c493032e2bba036c0310b0201b4039905b22c603fc70842138062084c8a08469222e093c1218fa110aa44b2234c66f1b71084e018805304a209341238fa1222e44b4775866f2b66052410943a98df24642040c8f31d6901560398e96806302048c1909b1d1a45e41d48fa1092600c48b18469228213d4324911700aa56d47539195225a192c12488c28c9302048c1803122c613d48bc83a91f42124c84d864f049e1924461912c8c9302048c183a91f42093c018916308d2450484d9179033a124c99b807f036a500c5779191092a1be48b744f58cf219cc896866d232111a601891630102460c8bc83a91f42124c84d825108d2445c04587d71ca244b4339831f23220abc99e44698102460c8bc83a91f42094401891630926426c7468ea7225a19e427a87c9118251848c5828b08d245bc37c9415232100c684d917907523e840ce80812306124c01886770ce2450412887d711da445c3248853231519c604091830cee426c8bc83a91f42067424980311d1a19c488b80552b6a4654325854911da553c12490c1225a01ec5524671833a36921d4d1791e12445c1d491630102460c33b8f0d0c9e426c33891411e26219c46086a1048644b4a8691910df21bd48b7975b23153c4e04091830cee012444e90c12ad2128c4d6c0f30db645ba338c24d0fad0ea68bc8f09222e426c040918300923c3424c89ad228209343eb8671075126b603980f9203e03cc82d80a3013e193c01e81e72ad243040828063135a090c788d357225926b64d683810f4e239445e95d122593c36040918308f612348b1916f2eb637dc779918a9e1703fc8b74f099d12462c0408f01a30613e607f86fb22dd12869ab9162810313e482d866101023e846cc84a529923c22040c4f90102416c3308f01094253247678f09a3223c1e28191629e03416c8b784fb1e01020627c905b0102430403e91631de3384433084a129923ad628191908103426c8bc819d09f2020c0af81b5010645e41d791171de244b404082410d16125c5778eb5091e45ba778d05b0d1a01fc75a8e97a2c6384627d916e875f003c041867d075e02043468eb502010ebe33e8ebb08a21a2c24b95871d6a56cc1d7938689f3426c27c807500da01e403b90c11f42458c896818f006245e4778847d1e0e4f8c30644f9a2f23a3470891171c06458c74b912d00aa426c07a8fa10062067423e8ebb0cfa55948c5901f04e23c1c3e287cf01ee45bc27c84cb232202e415a80a101d93c1e02f808681eb36648b184a50cc203d4a6491909e0b1ca43b44e119c22526c8964e119e0a458c24b95db2b2246448b786f71c22462a782cf0301ee45ba781c0f31f42090423c80f10f1213e480f87c523224dbc15a9523040a462a780ce0322c53bfe0d09178872f036c0798fa109221be41cb4efd891245e207ac4f90a0645bc07a905a9017557c8bc43b38d0a01ac1d9880b10c6534cc99860c9df75434779c6f52321127634e849d01fe12a224ec49d22de3bcc8968243222e3a2477ac6fb23153bcea868699232253ac27e905a9de301d403c87369ddf1da47bf876e91bf122446f4eeb808e5602773c341066a045a770c3cb31761df276fd55b266a37aa76dced12e8d3b561df93ac9da702740dd4ed187823b1e96195c89d7b14647ed4eb1877e211c42492c30fd24aac0c981c69d5b0fbcb6e4eab87f65fba3dac37b0f693a9e00195c49bb717946ed434f80060d3a751c36330c13a5e00195aa9d07000cac64e6b87023a5a468c01311a1) (ReplayFast.packedGroup 6 0xfc7d080f320b6129c24f8e968063017484d8047222e010c01f8fa1006244b40179153228208fc8bc806f093e458c41a83b3218101be0239117006244b48a0823f00ba426c021803f1f42159cac990c080bb00c48968047222e010c017915305fa450411f880a808f45e401f8fa12a8e458caf581ef008600c4896802f22a6011c84d95a72b8601748ca85690b1a195c2a2860d00de042c43180bd267201d2023c20501161a1c8c8803f1f42551c8b18043005e454c2a38031225a1a14aa790c1008e450403781192bd6398c1ea9195062e195c16882cf2bb24ca2023c03f1f42551c8b180472ad2129c4cb408b807e3e84aa39163272a129c4d64075886e407a02ed141006244b401f8fa12a8e458c3428043005e454cae191950a8a219472790c0808700fc7d0802f22a611ac8bc846f1122458a01fc0f5006244b40179153006a00fc021880d0f9219b2021c031225a00bc8a98035008601d442f40438086445c0179153006a01748b1808b218201f48bc93691cb645bc8ca808f0ca6462c3ec83112136433c33e84c9203d023e0179153086a3a5426384c92136462c149901e8117010c88b8031225a091402f802f22a60c94abc82270cfe0a5c8c8952323161d0c33e901e80bb00c4896802f22a600d402e886900eb1f2c336405d806244b41229477064239c414b88a50086445c306805d2316548c371919080bb017c0179153006a07a432989a5086a14b42ee84b500ba22643e287b91dee15ea02ec4b5218207bc0179153083614b421785dd11321ee42bd8e95213601d402887a70142038400b905a808700c4896824500be00bc8a980350cb600fc02187c50f864ce49b792df279e39d46ca8b41040e56742ee827105ba0b9402e916f011656448b18e7128ee183412b83230a5a12d4420408ba32a197c138802f22a639d426192df006201b4047918b0e86021e07e901e80eb14c40848dca80db44b48c880d72b29017601791531cea130c018912d00be00d46d68459203e462ca5d80f123224fb482d4043806244b40179153007e00d4336403f805e3bf48a9403180ba01b40218fa1005e454c018909b007e1a34a4d905b00b601d43e287c726724dbc9b183af2282021c88b939508d6126c8bc91630a8e16ac28190c12f164642043c24b0f6501d601791531dfa021a02ec031213600bc8a980431f4245bc242805d2282235c88b806d007e526c33e905b203e016c05184c9010e1f1499c87cf086a02dc30f843280bb010c7d09475218201740179153090a01b4018909b007e021c3e293391cb20e5a036c0431f4200c484d819b031e4504a3a90c0808700bc8a98031213600fc7468e65222e010c80f949b20b6028c07f916f099254348c8806d017209dc8c59789093e3c1a036c7d110b21bdc754918b08d65e22021c0fb01de416c038916f008601b4a47916280db4304031802f22a63a3473291170cb61a34bbf831f0062426c228846d22f21cdc974404380861a34bbf80712bce458c281950d232100c6018856900da3e84a8291791c9e1cda036c07522de00bc8a98035090a022c860805d00da445cad395c3228246540ca8657010e1f1499c8435098e13248c582ad203d01b604590c100ea45bc03680f585fa4502036c02f22a6196c242803504961eb43e2933926de116421a93c92316130c13894bb232213f4036408b806215a4346807b01164d0c8b1408b8d1a566401780750106114425580f480eb00c4346802f22a610e47d08075093645e48b1873700c251d4acc91410116237c1094075a2f210e47d0802f22a600c42b48e3122c611cc34694f7231607c4746873728ea01ecacc9141069e01d404581a1222e416c4008648887300c42b484a72a0a45e42b38736875f00bc8a9876122f2396c8ca43978ec24652018c03105fb1d8c8cc40f5a2de5e24157918b0dee4642018d49b20b603d40188fa122821a3403a938f2b3208dc8b190c1032a0bf41259395222d0bf6017915308e6309c49e8aee80eb01d425040f580623e848a08e8d08d603d48b1807f271e45e41a7808b222e00bc8a995e104274654102c75d233103d60188fa122821a3422880f5323e566482d90c1032a06ec2c680e7162d03d6a4d807520b5022e7468e8f0496445c028956530960aac17e92f280eb140c1579190806307c40388045271200c42b3810b094e127c01580e922de1b6c8b1403180e24e24346977f2ae600c4253849f22de08148b1406da936416a018c07127123a34732911722f200bc8a982bf09421144237858d184e33d40fc8c78805f00c48c1802f01ea3e82018c02f1f4201b4251916f0062458c034c4fb01e6416a018c02f1f42366424c806d230500be034918304264304017916300fa380a017c03100d2460c04591172b4e4504746805304264304741912d048a042c8bc81a103de11f41cb905b00ea02ac80f802f011a57bc3e1856925be51dc18f818a872f01a47789182842700c4034918322f2022c88b95a722823a340af821322c62384896834f00ee0eba109c03100d2460c04591172b4e020c0af81bb22f245040d0866100a6125c70195a32b0e4b8c226801b225a465429e824508720b6c71587ef02a5022e034918301163b3c8b1408b80d2460c04582410425022e03491830116084e896949b1de2416a102d49b0db5022e01880692306))) (q (ReplayFast.packedGroup 6 0x8c0f881ef002a0e6420783f3139a25642a889ef2231005607f801500460074161892501f218c431f86cd09e2173401381f103de4c1c2099143223208fc8974015803a0b0c318863f0d9a03e407f892509de008c00a85ef089a129411d40278c6218fc36685bd004d008e31f8639003a0b0437782c30c62105c20a841101ea1b3403b808701fe03e40118027260d008e318863f0d9a07c42e68023011d01de4ca899b0d821b8c7408f5d260d009e2e781db004713c4492401d80ee009c31f8639003a008c37789f301da4b7203bc02700ee0afc4e8863f0c621b341e586c1030229a40cdc519075906063cc918c804f01dc0f9818107820f8c0cd80271285060603b818107c625d40fa83c1010227da188c5190dc6039c28498b8860b1d2c2fa4301a76a0a4e96292a884ef1b8c76141f587c618fc31c863103e2190c0fa82bf07fa26eca6e8371077a1fcc7118abd02be058479d8a42833717640cd41f380ee0a4c31f863103e207cc0f7897507c60f042048847109a4b0c46593b303c627dc06d82bf07fa0aec4dd86cd0fda1b5c89396ab2221066ebbd8408830337e418240278ee218fc31c801503e600740138023060a06fc2f6854b1c8e0f5c42d88eb1b5e0ff407e80f112621bbc4ae891880ef01dcb4a818080ef060436f968d1202241448392cd119621f403b8a690a321c040cd8dd312d501de2a5827700ee25aa13bc1f303de0f34bca92f71eae1adc4e8993b14ad01de03b83d713a236bcb518a56833701dc36089d0830306040cd8277138101de48a80768527152cb80830484ef07c40f78a9501fe02748248517151d066e538987512960f8c0cd89fd27663ee4961838f2b91066e1f182bf138227a41b883bd1c4639140b0819a830329c4c3a86390c6207c414989fd057e270435389e907c60ef40c0830104ee252c1b882a31c4639140af816101b64c2c5244277877a07c40f7809d141609dc1ae83870702101453d8a49108e07e496192ab234a0cbc8e84301857e27a41de83e313821d5c3b18a1b14920d94202884725864ed44a5809d0dd90bf6293943c830318c431c829313fa1a9c4e0987514e207c400e802706021d5c3b18a1b14920d9417e91dd24620274197818121c50c06c3a9192852729c4c3a86390c620a5c37182c513821a9c14982fd01fe03cc24f830124e24a1c27d907a860318c431c86a730ea270453882c50526276a17ec1f103de08ac3b191ad1f9a09048ee429383ea07bc1ae836b06e2289c4a583d5062a027414989fd003a008c0768ec285f30eec4d442e58f06404a03bc1f303de033403b42dd930e1e0c6fe429383e207bc3af875d1f4908ee0f881ef047509de0f781f1040a1d6c66d82a2847744648c28243225d08d60f881ef2402472c1209004845707c40f79203239a0904803421387965a8c3629638840b2b3cbb491a5049247120cdca4901b6260a084c065045503d62dd85bd260d03862ec96431cbd035e35f9702811f36d4766823f1dd9022e36092a2810f07c40f788570be90206aa9840880ef0f6414a40758bb2377a037d2c325726084b3c930c80db06640ca8f9680d31ffc02e40519c7201442b1405d8be213cc969405591ca6412023d65f2df21e3a01fc34b068e0eda018c10500c61e8a017c031230600bc8a9803f090e45e201fc031005e015401f84b100aa011c0178031095a00fa023c031230613d402380f720b5011e8bc80312306011c017915300aa3e8401a8731232a193402e94810a7a51bc02a8fa1008e00c48c1802f22a6016c772909b2b72485c80f818d0342065c025914128ce430202ec0470062460c01791530c9a4c8a02ac03123060154744911700ba4644a86912d0062460c33c802f22a601040238069232a1cc48bc40698d5a00bc8a980470cca4c7c365827109862cba02ec03123061be47854047808e462c02e806d1f410176034912d0062460c7468e8f04a2093c8a0805d222d01b601f8031230600bc24e40698062460c12482431f423a2488b4047807e00bc0189183008e44b4124849d1f41011e0189183008e445c1278efb1f41011e0189183008e500c77940478062460c7468e8f0032003c03b807100fe416c7d0916304a24504ac4804705020202023d589041a084417c86290c564d9411b826f130100fe01f8fa1008e3a3c7468031230609448a08249225a093c88b805d23161bd48cc919128060abcb2f800f1fee0cd419d95892b090176334828b1d76083c008800f06020be411d93650c6609bc4c08234808f011c0349163005e454c01f8fa1006a00c48c188c10f9201b402e916e80db021c0179153007e3e8401a88c10f9201a48b195b920b6511c34c912d00be0222034c02f22a600fc7d0803500625cfc8c1405d9012416caed83a8808f00bc8a9803123061934a1186a122c600c48c186791e2100fe023803f22c5011e0238f1080ab13e48c54047808e445c02a8e89231501560188f00808f00c48c1824300aa22f40234055807e458c0179153008200c48c1824326724dbc30d88a1098609c402a88bb25be01748c5975500d245bc9e280f9203d01a610b8df7288e416c032806c80bb00c48c18243005e454c020936f11424ce4361861a80ab00c48c18047805e454c021c64d2ba100fe0348f0a806300fc7d0805d213600c4079905b0086160407f80548087) (q (ReplayFast.packedGroup 6 0x51b2321c7170efa1adc7b1463b883a107c9ae81e28c731534c1345b3ad1a153636f9632800b149c00286148a43108420f85b30ffa078217ec16302a31b7ca2040058f3e00143cc86430c920bf44c8863b0bc6177c4bb897d087614842f4841b083a1534a1e91450b8226149dc81631d6602fc858895f00fa054217ec6490782108420f85ed0c72384c2a385e30cb619140b1866905fa2a6a334c54d08761704067933a8cb717b454b85271b5e50f41eb8aaf1d662862322c3e31c460d9c1b8836d0c8918e61f187f5109207842058199032a106c20e86388c93190c4b68a7307e2196c2a385e314b219a45318de10ff61922334c52100ed196e480968c8c8b26847038f491469190e210841f0bce0f3441e87d30fce211c47787f52f8a5f3475b877b276a046438b86430c8a058c0c8974314be64bc5314645b04207841f18a728c8704643219821145225bc5254643883610740c9818f0c7345248ac84991f2d18c62f6860e8c47178c35f8dde800b00143118521281a0014311854d0bf2130c210841f124e29cc1f8965b1202384c2a38a5f0bce18e2311c421083e149ca36894714b229cc2f186428c43106c210841f0bc6125641e886b2cc900160028615083610748b2849522a9187e35f970a8a9b17ac9a74171813a06d2002c3e30782153423585fd0c4a188c3cc80050ad216b444788dd2d2a253439a802f0eb205c43fa81e102be3b4a0b8c421083e4b3470985471eae179c318400b87c6189431189010fea212498681e129465d0a002c7990a9a0f0423585fd0016001430f86210b5a24fc4c28ac7111e1b7cb8087db30f2510450e835f02e118861e086210bc6177c95a8631929a26445538631157118861f18421083e20f43e9884712021fd40f0904302be15c4b4b86211299187e1f183c10842107c2f3861f107a1f4c3f3884712021fd4be2974303c204641ae815f0ae206dcb4b894c8c3f18ec56345cd8842107c321454d8b9a187c33886450cb619a4b80854d0cda2aba2a6c5ed0836108420f85df113222042a7854d02321c742068a1d07b250f4b5289c90a1a5c1c51446698842107c4be85df1c265c2c48086bf304e25dc4c887991cc1196e32d894712d9196e2f68527287a18543cf8a628c8b1914293865a8c8b17a43228985269a5a944ef8ac70d825c1cb81850d1bda19a2338c5cd0c3e19c41f185e70842107c2d987fd0fe2078c6db80db015e149c04e81008ce319c429383cd0bce108420f943d0bd6503452c967b1ead19c64a38a628cdf02740dc466d8bda0bf2334d43f153519962f385e312ed196e2f48421083e196c71f94c1287e261456385e70c85196ea1f8a628cab1afcbca45cd8c3e173449f46538d7e1592322c41b083a45648a48495287d17366c5879f124e17344a686450c77108420f85b310a2088a2e6c7992e2e0ff42e6891a8c3f187c210841d083e18ec2bc816f124230344a686450c851926483968c8c8b253420d841d0bce178c2ef890d126624e4290943908761b7c2e0923724963604c67463b8842107c44387b90fa6240c2e996a52d1a253230fc61f0c75190e1f8863f902a39fa31dc421083a107c2d9889910a21ee42bc815f02de188604e894703760d741c38381140a28b41e397428c3f108420e85d32d4a149c04e86150c1e16fc2f385e30bbe18ec2bc87b912065a3430f86208c77057c0b781bb07021d7c4b2943b147518e631c89771c7e296231cc521287210eca0685bf2e1225b2318c143287216fc9a2462195722a5c2fc934e8c3f26446f68aa68c37589444c45cf884210740b185788b9b16ac0738421083a107c3e985e70bc6185428685210a0e25dc3dd89052dd6363c55345ab81ce107420f88790a0e154628686148a970f3c9f9434386860abc3cb4547883e10843e945098bde567c973811911f25e9ca8844f99cbe23e427ac87d13c513ce1e0936d2e9901e603c931089cb63dcbde42e5869e418405642dd85ba0b92271c133069d01ae035846f28e651a46ca44df89c654a226dc3bd080909d61c98275094f55ec0e444a381e60aea250c3fb2ff22a6224ec5710ada437224dc2690159116622c8fc70482469a22cc23f048a3ea2228d19d0496475a21cc56d22cd10ce1ec81d6885f177c213c3612cd110561d193088823457c2b6917480eb213c43e884725720f942ec891100e9103e53a8cb08767236c8c943af8f32109a1d6c51d259d0bb634481ff0c41081e17693f5040d01a633286af011d005600a806880bb005402e40ab802a02aa04ac01501290ea600a89ae872f005436c434f802a347219ac0151b4d005e00a801682a300540a8432f802a22da191c015102d0c8600a8802862f00543ff423b802a32aa11ac0150f6908ae00a877483eb00543b941f3802a1d1a0f8c0150c8907be00a863a81eb005427940bd802a02f2076c01509bd023e00a84da80570054015408b8bd6183c2e08ded019e021eb3f897a80ef17b4a1e4027ae3e008e01191f704823fe2011c24f04863eea00ec3d71b5d005631f86390c6207c40f7801d05820b0c3778023002a009c102822b0d9a1a9c11a89250dee148c560910a804f008c31f8639003a0b0437782c30c6226544cd86e30d9a022a00ac0230c7e18e400e82c10dde0b0c31880ff01e61b34013801511d1009e94292a309fa41da00ac01d0586) (ReplayFast.packedGroup 6 0x24b22a7c3c720d113ce1af84f28a9b0504ab596e1069e05e404881b48a8f145430244e18bb2108420f883d12c112562a384950bb21382283c519273a5a3224ac5470a0e12540028abf0a9e0d743c0841b083a15344a285ab156615dc510956b0b1e37bcb7094cf0da20d3c8a6915d08ba63722d5c0051c7e38522a6c54f000a1534535837113791536002932f05822a844fc83ef0a99153e002854f14d65bf4205454f800a106c210841f0a9e16ac99790231542188405780cd09ad16aea03854f800a04642a78ab30be2053c51085ab1c962794715910d03f226f22d5c41b2291153e210841f0bbe55dc20d84210bbe153a2a3c507092a00142a385b30b562afc52e8a6a8b6700142d58abf0b6619b455045b3800a163c4a28607000a057c0b08e6f148a2acc4df85b28b1f00146f6858e8c0f001472e89e52aba0afc4fc45cf862e12f402e4547800a16ac56645078a0e0fc428380051316107420f86df0f0e24143dd85190a09141e24a89851322141c52e896c8a0f00144c585190c76181c4ad88b110a2290415f8954892b1254002898b0a8e125400285d91315125630d84950b9e4d34b8a85070ca700142ec85e31541141e05780050836108420f850689af2794362883d10d6135a31fc17302ee0d3a310c0050c422acc2ee8aa08c4317542eb8a968b9f125430d80050836108420f85cf25d65b846f785d3015e141e41e886b0a8e27942838aa08b9f16ac00285ce8c37125400285f31bda4bac2d585cf956616ce2bb8a208b57107c21085d92a85163e55985772a8a28822bbc41b0842107c2ef871d0c3512560028495128a17640028547128915461e9987e8a8f108420f954289c3107420f86df0a3221dc282449582c6138424a45078d8a135a270c5d90c7d1256002898b0d42058c53583d3000a36bc3388aa086fb03d4a55400b80e663ec2c74005892a00141be85b30aa2002c28384e1132217b4afd950907a602bc08c85471b5e2a9a2a3c41b0842107c33244e1800a15442a3800a800b0df42d985770a0e001424a85951522363c4b8437d86fa1256270800b0b662b1c26c86d70aa2141c210841d083e384c43c850486fb16cc2d585cf0c420df40b1894c86fb002c2d985ab0b9e18840b78a4b07e6057c28385e10aee0df4af9839b092a0d52310c5070bc218fa2e7c5070bc2002c24a8dcc8b57002c28380050b2a165c548892f2df6303450798af1461151e26c85471b9915de3cf800a8aa3002c3cf8550892b1cbc310400b801612543298a728a8f1b5c39785768a0f141c00585b314e63ae452f45078b66141c2e7867f13221e7c2f385470b561b6233fc5f92c4115de210841d083e1414b9985768c43108420e86ae8b9f16cc55c879d0bf2503428686110bd6188454b45078b6619fc28396f51571141e3cf8e3f000a107420f8d8f0c2a2534548850d0b3a173c44587bb0a0e039c36cc2c113fd19fe2d984e12dea2b1a2d9c5b30016194e002865314a516ce3cf86150a1a16ca338c5e30c7d16ce20e841f0b6519962ee84d110de153a31dc3ed0c75194e20e841f0a2e16ca270c653001613842fb83f12d1e153452c46538016138453984e1092b002c0028a530836108420f96a50ba617ac52c851b092913862fb84e10c931e7cb9344e18836001427084c30c921e7c8bd91552d6a4e5c22491850092124c7d146498c921384002865312e1192628984e18f3e17dc002841b22f6455430896b50c2a138422387a9152e19ac84e8549232d18fe210841d0c9118e62fb945e8c4b07bc01584450abd002e3368005001618942f696a50dda0f0436d86390117035404546258c4a1e6433286148c731cc45534625800a189431c873112e118e61f285e70c7d18964c883bf0bce19fa005c6390c4a002c33846658a4a1992338c0050ce217ac292943d11062b1c36c8a908ce319b40028a77154e25dc2fc87992c3219c2005c639001617ac3a387810dda50f438047478f021bb400585eb287a1d1a338c671152d002e31c866d001625da3a3c6a1000a1cc45414701800a002c4c2859d12e1002e210841f0bce20f400587e72f9d1b369d285788c4b19b449985250bd6001449788830c4918e60028639125e17b4b5286258a2e18944a646398bda19b400286392d4a1bb4a1e86cd1b5e1c041dc86da8e0316743988ac68db74ad454846cd94ee167454d46398bda19b436d86ed287a1c0431c85ed0dda183c2df9659000a10740678dc12e761b34319846122b11c0636d80050e0229f455c87318a2e1892380c5ed0db61bb4a1e866d0c7217b436d86ed287a36bc1eb86a11d5e2872376c66d0a1a14943128aa68db717b433685f90f32184cb0e86398d422a6a312c41d083e18e230ec46108c618a4007844a80170f0420f8421102a23e43bd83e50fa61fd442786250c3a3784317800b29121c7a36cc59d0d411abe2a395c08cdb144c20d841f0cd91a862e793a53219153620e841f0a261534b2d46898842107cb138e788c7f108420f863e8d0b52f420446538836107c329463b81ce18ea338c5a30ce1199633283c10cff0f8c33cc421083e205442784088cef0f0428986e3275119b61e085e30cd919c620d84210bc2049470f97ce8cdb1afcb364669859e0de476c45098876142438b8f6325061adc6bd93b88cb7144cb1746498a8e221c2bc46458a4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25de2fd974892e30994056496f809201142af4589847a16224b6d3572c1a0d5a4b5c95f0b15253618b876488b3442c22c8fc50482475222cc24b27b111464a6845908a12596be58965048e5ea24b2d10f047e44924b0d10b12c2093411f91ea92c3486412191d492ab346c7e88955244d257ead08586831306247bc8f91033e3e5a4aec6292a75256e31a86a692b337248ac48078382201a4aac19d213d1c2e3858e4c929b11647db40c184ce00ac25f80c083ff12bc25581ff089d252e43584ae928b16dc44c963f0b0d1c36386983c9287153c5a640c180560304056493faf62571ca1849398926121c7e9493381ce62da498c9e3266a3802497ca39255d249e6888d0f085a3432492c519316505f60bf817d01892486a2793ba90cb111c3358c7c8e571cac432491b8a66161c03e945e923328bc5c948ad92e6397a340c681115910f621e808e922b5fb46e3980092231e8c3e6490d8bb617545d847418b16161c0bc8892829f1d040a748f39a9233bcc1c8bb68faf22a445888510fad23b61b58bf891d31fd496188470fad238647088e908e226da474d15b09163e52470d145229611fc7c948df8092014c0da48dd8d361b1a431c05302b5031643180c50055235ead9967d05292336237914691871cb43b548b98d7e623a45bc629089d22ce352844e914b1bd48b648a18c561e4c3cacea50f2922760bf817d0055226e427887d1c3122464488ec8913316dcab84891acc25812445c3ab1e3d221e167835a8d8f1b24363808e90c7218c0154877aca62332437c0032f5921ae35186a5011d21a61b3836d19c5219eaaa95750ab9053e2998317029e2196221993690c71374a80485f804214ecb04484182f628522d4c3bb0b51034e0bc8840818303040694009a5724c3496192ab1422623c20587070ca2607c004485b9a7a397c67348578a3e4eaa42ad65f2df23772429c5330bde36f229fc0e111de23dc43884cf896a14fc267483580565b543ac8834908305d4015445d88ba12aa33cc3ed01ce19e241fc175026606da41ac02b012a5c1240bc3c731450bce1b182f2901b006c0078158901716846b84809a56a323a130c2611075129e1df84a681a7034c0154803877e0eec5ce44f589ea213a111c5370445200637194208fff0decab947ed8bae28ba3edc3bb25691f663718e2e8faf0f04c2097428f9f0f140e442ed8ed21dbc1768208815302a43b747cb8d6e5b4a3e3c47f092645623c1c7830c4d1f0e2ec860526625a8a3dacba7173a0d845b447b385020a1c1db47b18d7e1b0464047af8bbe623a3d6c3e507be34ba018c117005500160028030826300140984221800a08823d3c0052f6d0036002800c8f4700143d14009800a00223c7c0051135189e00286268f1300144594783800a1eba3bfc005286d1dd62df88b485bb0b744c3477382460494680474b8bbe1c743bf4747a76632da39cc3e902c21cc6092992c8e03065c86146edab7e1ea4a2c46db8bce3ada36cd2cd1b464f4a357c37106da3012321c6430ef51a862848d368d130fdc3cd96c28cff0b3c702401f803e642c14d44dba5ee4bb426d45b387ca16ca33cc6e50a2258c2338c6e301ce4ecc9ad8e2e8cdb28e470c46659da24aac0f180630bb24abc06f85cf1151194e03180dd0b9f1fa496685ce8c770fb428c80e7151918862ec99288c371b041e5819a8c0f179c49645cf800a0f342f397c503923d5c08280372afd0cb61f892c325720cb441d4051841a582c02845cd914e3862111c13b268901d603a82228a431fd4480930d30421cbc0af801e8a0b1e7cb1b44e187824ea221fc43f2e69135e0af8e6e884302749af441f8e525fb2002c4e100091076394896e829f1d0439c808e800b053c2f3814f000a107c53583bf083a2b341f28678883f001420e8acd029e108420f85e7102a241cb7582c113f1125621d8523096110ce1df816f1c451076002841d14d60f8c0a783cd0bce19e220ec14f0bce0014210841d083e29743cd8abf107a20fc3e987e70f761fd46db9043276602bc52289f9309e1cfc9c59433057a170436b89e50a0a38342868aa109da505427842a18dc60fb4150414f800a13844c584950842107c0a78ab30bbe10cc55f85950b2e2a244a2883d11de135c56686891cbe29145108381059e0f5c0a096e1036e06f4ae681730182025226bc00509c2262c0a78ab3092a10cc55f8597128a2934535841f0842177c41e88ef1cbe623c51086bf0d820504550949913c910ce00284e1029e2acc2ef84950842107c219894509ae2b3452e8a6b07c60f0470985211092066420344d789c200140a78ab30bbe1732219c00509c2053c55985df0842107c2199711144110ce00284e10a9a262a0ecc3d9019a07620a7c4e1000a10cc550814f131617c4a84866d14d510ce0a784e1000a272c4c5441b8a46610a0a7c14f015e0014270898b0836108420f80cf019a2a8432984d6829f0014270898b0be2053c9968a6a829f0f8c270800508662a844c5814f1442050c4a2862f1d66211c55f92c325724ecc4fc85cf2d1a2b322e7c5330be206fc3b8873d1cde17eca62858700fa174437386e90b9d10ce00284e1131617c430386c508662792303c4e1000a178c4c5814f1442050c4a28a030c5d16cec4884da8b5710ec291928309d9163e3608ee08aa74f7c2a945778bb2) (ReplayFast.packedGroup 6 0x32142ec832d057a332a499c5d9146600a4004893300ea34fa499c00900520fc41618c810f620b0461783cb0eee331c44dc6e12d5921a63f387e90fe24ae445488fb2dce58ec302480badd632ca33fc37b0cfd19b69c58a2b13f226fa2ffc3cf2c6d14461fb873f2c6e0dfcc2b442988a63432119c71d311900a652a802884173a943778693053500a62888233005210a42eb800904160f5c336859b0c0622a4966880b059e0dec4df85ff1455202e2eb880a8ee73b9c1a7420b8bae082c2cd860311524b3451b838d32264b343f485d703925dcc51645118a2208ce01482330ee5202ec9889bc8ee7146450e466d936a31ba119c4290da21e6ca0f420b9766211463741f38ee62e740938bca805307cc11985110cda002406693cd31b200a415f85d73262082a336c1f30466144433647ed8502375a336c009057e175c40580288a231a2421443218a2224ca119c1f300120b0c01485d70b3664c451a420b865a328a014c5d70a2200a20f9c2bf0cda1fb421483fb0ee20f5416781bf076e09940f9837b137e28ac189959904660c820f9c0cd07f61dc41ea82cf037e0edc1329667041607cc1bd95972702566411986930642560c3cb47ed858600243f685d71017166c30188a9259a175c32a832d170d1fb67128bb28cdb0afc00487ed0cda175c2a7832d192919b63368cb68fdb620421447adb0e228e2317c3e30c5d10a64a887ed0852175c004889b101618046978c8f06ce0ef43d694651a5d202e2eb886907c628dc06693cd101521a61f188690bae29242cd89d094933424c588eaf1ae1226e4a887ed0852175c0048a49113618046478a41109e21f470389e31ae1226e00484290fda175c3008d0907c6226a524c5d70c0203341f1889b1a124f346b889e31162214479f8c389137226c3174951801210a43f685d70c0218f45e947ed8fda10a23e1c3bb03f260941ca82ee834f058c0d345ff953201eca0c97f6885300244a884290f8635342cd85d70a3a17fc45484b514924ec46394a49b16235242968e128f87002416182c10f8527fe2cd985a8f8714742eb87c30b3617fc45492cd0bae27fa3e1c51d0f86323a014c0291a25254600484291492175c2cd860311524b344a88a36949335345e989350586323a4ffc32d13fd28ce1f88a369017202cc988d2e865b0fb451b427587ca28cc1e09651065a09d4bca4a33908e5f9a50ac3e31215261e2ec99311a1d221eca6955a801325d4004463d877e176c1f189870c0628cc31e827e801328544438009057e291630d8c6a94874cc43bb4a3b83f209e24ddc9bb16f128a63618a28947319545ca4a358a9e3362518d6b118b928b62eb860511524b343e1865516e928a61de98a90726282a513d6912d45286e1e389b7ad223d5a443c887144e297428c8a1b0bae181445492cd117226da513ca15110e175c2148b3f1c3222a496688b89443053409d89db81d203ac01548879c32175c45492cd1172276c28e8a151436221a4edce1913b60f8c00488a711624b0c42892ab0c5e057c15f87450ffe5f9c79f8bd893b7276c50a8009085214640df87c3057e287463983d706f63eacb8c8eab298928763e18a198a9e313a4edca150012286c5108e1907c6229c45488b125861fa442893b5255618bc0af89db143228745208b72943b1d1450e95729443386451089b516e9288645492cd0ca928761ae837b2e860ef45b84a1b857e00224c3c3bf1436261cba187e7033236a250dd2ad077e261c0cf974294330f8c3178a4116e128561608008835304640d44a0f879a628a505ce0d016a566a501c15f325926ee75b8c52801326ec00485910c76280a502cc991d6e2e2a501ca5d199526ee28885d70012181445492cd137629741618e2713ff5a8c62649fd9126161a4fcc6932b3116262c4858693ef389c58d463d832218f2219c3e9086516ae2f785aa86870ff41a149878bb63ac2437c9872ed50c36186886e91170f5444549f38b262ad22a5c3f30a9527be2cb8a9c801712640054689879e1a221cbc3f9072d27a61e68a5093cb0f346df429986be0a6213ec3bd04f905761e6815c88030f7c20049b18bd226c24efc3e304fd23560c688d493bb17644e8c3c1146520ce28885151a651b4e091992c801314642b4883313a227742ec800913be176436949df8bb21814458885108160dc45fc400996360f94c7998b90c0a229c45488b125864b3442881e100c600224eec9d1106632cc2148cba93a30c444e849db877e4ab40c8974293a320cc49985d714ea350a419c83307c627442ec8605114e22a445892c3259a21440f0815f13b637a431793bd194e26fc64c49db8bb2181445492cd277a2c4a4e8c311106527361328267098120ce2ec883319662c3c30288a725864ed465190690a9e0e3464a81e11393057c4df49c18a9e2c7a443c5d90c0a229c961888711524b344db93b5137b5a8c62e4887966e4ed468748338bb224ca0a5c1bf07f61d342fd97490ee20b3c7d5814b027220cc26e869302fe221a4ddc5d712670fb449949b7966e1f0c57e49af804a34f24d6c12519d120be1e6882e934b0f5c0a581d08e4f14e4393808e934312fcc7f499b878e50d24cbc7590b19265689a97d1227926463ac858a931724f4bb54987a71e53641a0858c930b012422740c1acce0b54060498393863ffa4bec5b528c5)) (q (ReplayFast.packedGroup 6 0x5dc0b980bc99c301ec0dd4cddb02a06ca3dfc2d5026e1efa545d54d1515336e0ab9873211132ae1b68c0698fb039c5fb4bd187e205bc399940b2fe52e9e286810096ab5cd403e84aa969b0e04a4a4b4b87925bba5a3ccd71a62086461d4b41aa660aea599d1132992443a596c67119712bae3f98bd095af1fcc6834acf813a148c0804acda7361daa563c5171c1d2b0620293d707ca335a55ed2b517a92ae6bf68740954f039c37198ab2d725082552d8511751292e5aa8a4b16652a6e3e680b694f3146c6d54a519ae61bcc6674875877a26f45208eb3108e4b0c43a49bd87c6242c67049a3907a334a43dd3b518c921d69da8d2c8a1f5fcc43d850e907b554cba147d39a3e05bc6af4273830209cc3e9481d90922aea3e9c7d3057e3504aae8cc88fa735041f183c119061b44a6788b9103a1e8443a8d27107a1f4c67e48759a82320c45c8c3110ea33f4468c379154d21d61b58381245d20766a08c8311720f8ca67881d10ea349a45cc3e314f121d6641883d19fa0f043e9d2eb0ba61f4cb3b483d87820d7c26d8993080a2f1c6b388492e2a4ccc0578dcf186120766a08c83299e1b441c0881d137e057c72e481d9862320c5528cfc8fa70d94618427384e6289c0c089b7078e0f341e58ced176a37bc6384783937a22e2384c6bf2d05195e36f87548c7f0e0431f44a78bca129a31fc63f037514ae1df930485eb0efc52842738302289c1398c1f05ea0afc65c42f594ce087607381078dc6144c25a86bf0bc60fb4717961110f221fc1c7825d04be21b496687d30ffa209c26a966b2ce2079414f803b0cae1c24083821b043a1e0a139cd4f18e21b0c2f183cb157a09cc5da8a77096a144c74384d52d4e21d43f8881d0396150c55c8d47153633b2139cd15096a144c1398ced070e5b8405796a70e2e2342139c513096a0fa42f186c3059209cc74396a70a561c5c38e943b1a8d09ce1e585e30d8602bcb8a8d470e3a59c447788f511ee20f441d882b10e209cc4d182f4957b31c41e585e30d8612d42898381183e2af45da8a7709aa5a9c43a87170fe220740e5827b1b9e04640fb831919d92af61c08c7107962a9c6768abd1a8e2afeb8a81430c7e06da55ec73f096a178c38e967111de20f4b86852b1a9617ec0bd858a9573373c60f44ada9aa12b2559c5e32ced2abe1fd988291a35b8446898f52fc202ec555c09100552a9e1679818954b0b6c0fc836b23562a86b00954d03792a7662c8a63193d2a6e70d8a97870e02749724a9181ce1f624fcc3fb2702565c4fc8796951f0e1c4bf4a8d82be06ea0eec0db03ba06d2544c135028a00aa541d47f271529f61f18dde94f70f3438e9839262a59c253cd4c7325129de63880b5176907b65e88b7f1752614c52041eb83d607b441d46498bee1922539c3cd07962b4a32dc4b50dbe196a538c6e114b529a647b92f687df0fbc37084b50a2629a2287c4b50a1e291a535d61b0a5a36ea534c0e72c5d298e28996da94bf297c1b2936a94bf2bac1b58b1c94b32b5c1b28ad094af17a42b04a53879a364a528d83906d6535a525c2f9164929261af8432947356f414a4a35a48249d42448fe8945b2b6459c812d163d26ee258868b095506060c089bb16961afc51a8a2d160e0f2cb51879b16b20b0458c8af711370fbc44d4a3593762d2c35f980f145b0b0c0c049bb83020b0c36889bb0f3e3ca458049bb83020b0c368879f283d18ce32e86cb0c6653da417c18514f106060c0882f169626f44dd482f830220bc5168c0d146928de0828130946b2cb41ef8a35160264a472e85df02be05bc5a38e6f169128d615f955d162528b60c08a27878228764de8f568a831e64b8c4181905e2cf40c08ad9166e178c1e6865511f21ef40e388f710e223bc35f8119096a144cb35883d085614ac2a0952f1671060659b86bf2cb21b440c04a058e7a0eba417c82f140a2d6459f8b4d07c6178cc949659161128164178a05167a2cdcb2c8a2715f9281641780d7169659649bc8b00905f20bc59f8b4d15c6274632a89bd91f6214455d482fad2a2cdc56c882f2d1926ee9de8b3c930f0d94aef44578d822de21bbc5d9146d00a601485d91266115a014c5d912660ddc01480091a4a34fc1e083671dc524ce2a886890c81081e32c82068aa30ddc00481850c8200a4499859b1376058c2a88eb3130d26ee4a08cdc9267349467d83c702c20d8c1ee8d3f0aa31e6c861437786ee154449986410052002470389bf0bb2057c22b8d3f1aca16844ef43778c82154449983d7037e3eac1bb879b0e7e4e2cc2486b30415263e3608777284a373a2a8c5d9001200a43208933131e154422bcdf511524b3445392c3005264344de82bf08ad263e2a88d3f19f625462ec898e926700a400485d9126625446fa88a7258626ecc868bae88af1ddc635445588aa115c3c149bb8bb20024014893312a237d445487e91d6e4b3445392c313765e54360867f07aa643463549bdb21a0cb465949bbb21a339a4a8cd3f0c7a2f12499c5d9001200a432089331bea22a4966895113761ddc1968b79057a2e2a4ddc2cf06ee0f3c6fa8e05115125462ec8009005219044998df511524b343f4832d140a1ddc15e89ba926717645e289311aca221c67d83770f361cfc7824641805200244998d6b12a219046a14951801200a44998d6b0bb237d445492cd0eee) (q (ReplayFast.packedGroup 6 0x9cc084804d19fa33b468583c10bc61afcc7e404d84e6042404c8023009a0afca678c83192231c41e38412809b0b14011826f04e604243d0829d245e0a7413981090f420134c329232853b09cc084818d07160b7c6a08cc9053a35b216fc3c70bc61df447788fb257221445608cb92dd6353a137c27302125e3c1dd8ac110924b3472f86bf1ada359cc58838e8133008c13886d1299e0d0c1608339013233f464f8d0b0796226cb514099858209c4a6786d103f2472c240841706de060404c875d23920b7c1e1826f1992210c6b6426f84261c74b518257199e23dc71f881b314a2e4204cc26f041a262c04c4339841e505cc3283388903472c20b91aa868709c4a6786d104e61e840c68109245e0e2c1a191cb03f233f46768d0b286a104e2f198fc86875804afe954d214e4a6c802818f049244041a09200867357f4aa695f92532400412491fe83cf08b43c8410787365472064c013001e062a035c06b0486093c7df406ba3f609047fe402380d60b0c16080c90046553407980ff020e079a11bc23704df09bc126823f23ed09be8e08247234108de91491ab0486476a011c06b058609bcafe80230da2533c1608bdf0d1a08dcacc828d8f361442137c06b0f3609ba13ecb2d04fa091c1288fba84fb47dc1228ff8841b083413e824b049a3fe213ecfcb049e48a2137c02300d60b0ca6786d105820324083820d041e18a431586ef0d9e1cfc49f420da35647041288fac804701ac16194cf0da20b0408380232bfa44420f3ca5d20bd008e03582c30582105c08380c90826533c36880232a9a03cc07f905f276e215410641078192079c13781f91906312c68e810684df2a7467e420d871229740c2952120be436c12190f880473a041fb8771004609f4013820f041a18a431580110dde09bc19c86ce84fb1dc4a6c89810d9e1acc9fd40239d021dc4bc280232e3e083c106862d0c5600440098a8481932f9c6188a6317ed01ae139806b01f202bc084834301920afc36894cf04fa44eca6786d1021206341c587630ec21d6cb5e938b276e50cc2df86870dce0b5c435808f1a4a1984042855d0d023fca064c06b068619f41398109031a03e43b882c50902033414680c9050617d49c4868d003601ec11b815315ea1d8c4c085c52d7917d619987630be90d0e1398109031a01ac07c80af0ee2193c15f86d1299e50b4740827d152a44ec1a1838a84fb533c5f38c1f180e30c413e987086870afc0788771054a0abc11783432be216fc1ed81cd0ee5193e139818d01f20b1414682830512120454a864f286226041c5464f9cfa23fc6c244818c9e2aca116c22d127228d2116c481091a123c7eb409981e603fc82f406b84e601ac084809901820afca67913a818320f4139409984e604240608273031a0e2c04c87610eb61d8cb5e85bf05ae4e2c34393b702120afc373822b10d619842948d2508c208b2655d1731f36067484a4b2da4523f2c12491da929b11ec7ca483d8212030232ed09120fa065c7bc4099813209cc08482bf0183197424f80c116591e4e7f4975708f63f723c8cfd51fcd1a062d1859d1add193e35f8c3088cb014c22542d58e0e1a0204cd4cf00d60264139913b021334b46558c1e813309cc0c694cf00d60e2c04c80f701fe14a42358f9b22e606740cb9095217658041a08a950c9d026616294cf00d60264235810905aa531437484650ab10b56235950722d645f423b915c8213533c41e4099858a09cc0c6838b063e0d7403594cf1d023494680954d01e6026404982d50ebe44448b5917d02121be4a869186821346248be9057224e192c121810885ab1cfc1fe87710f221e4ca1982af05521b9c37485c1129a02b401582d506b60edca0981d307b534966928c7a9a030b146808d6b2989340603584b11c5612bca6a94cf152a34048b54d6b856a0402692cd551a72178c2c74d018a2630c2179cced1a2a0bcc6a34cdb80fa060a541d4b92a961cb2327d05722fa44447cd901b224e56e432795d4907b145c7f5927d092649da365c0112f311286314846080d701ac36882bf04e625740c6838b094251fc55746ad8132024c01544a18da2257403582bf04e606341c58a830ec61dc414782850d6e2acc0ed898105160d742da81d7152a03fc8248d010941197641e8d40893f327caae8cec8183102c42492cd30e101ae35b86d1057e0a3c145827312ba06345598d2d1a4a53dc32e86cb0d5a01ac9c583b5046e54840c290d321c643141208f8301e6127c6b5406b84e60afc0c6806b2712006c007807103122034c58815280d71d5c13982bf156634b406083330a7a38d424f911b2262441489b913300d600ba250c5131a8103063ab8273057e2acc69681db031a1284079849f0132024c06081d119b503060ab94131c96030444c952121c635ae81f850321b9128613982bf06662aca060c3fb06ae12840604d258da20afc4ae82730d6e34945594d2d86de0dc46764d25857e0a2c692823900e250c2692c28b12c92ace60f8c0718622fdc1f083c106da2aca68ec0e71895346e08593f09a0f0fa4c954a39aa5228e24e6c9cd0ba10e3e3ed975f173d0a761f886f30dc24ad4b75835d06da51041c7890502be058c4118d0730ce0a72680c3e3107a19c45c88d01193d20f667e8cc9077620f266dc18d02ae336c844989f173d34062f28e7a99c7) (ReplayFast.packedGroup 6 0x312c53a8c9081af4bdc47792b9044a0fb41378c7d01ad0896b468cd6818303045c84011802200141608c9f05863164011932f173e4bdc084c8ef103e0a82008c22501b600141608023265e0b0c008827317cd004600282c300464cbc160822501b60424060826f0dc6179c52e8011191a31ec5638517048f1a7c12c4011800a0b0c011932f0182089407880f301ee0b0452e8c8d14462c1c1c4801082130f1c6258b9103f21b0497b88ef11ee1e6c52e92c31036334c13c98ab072632b408481e4844b00141608023265e0b0c1238523044a2f9c63e827396d609ec5fb42258a1a09cc060826f1a3a31ec3cd869f04ee0894839427398962e4466086c125ee1a7c9674247848e00141608023265e0b0c060827317ce31f413dc3ed11e109ce00282c300464cbc12380c1058209bc68e879b20b909be1e296be848f00141608023265e0b0c6258bf717221b0497b81f911ee297440d8a8b2e2609ea06bc5e701ad004604c81bd0376042c6ba801102b504260af851081af1b0412b942101ae2082060cb7f16d60f1cb5d406b8722598a002c00519da008c03582bf1972307c08480f70fde2ed406880c10d6e091cab64259919e1c0a123c6e330de351c9c3843b096634e428b8d90821300140358023057e32e460f86e301ce04242918d390d3e0962084c00500d60afc65c80e70dc6042435b8023183e0344080956d2aaa4164a868431208d0426002806b00461fbc15f8cb9176a5e54aa888ee81830f1c37180e71f724ecc1ca87f50ff220a4966882311965e5414f86fd176a091c121987d293101ae0028ced078e008c63886c10182307c0fc82730212036c07480eb04de0f1c4e5837d0232351c72f871d11ea01ac415971a84df1b045da92f711de23dc961881b04f20e4c0f14109804600146768c71183e09cc36081091a9e0fc4137850d2ce509ce36080af019e09cc6e7426f800a33b46388c1f03f204243d08d4f0d820404aa6910b20c6472c36f84fb239a36048dc4109800a33b46388c1f03f21b041e38023021214342918d390d3e1c14464933310524b3413c8e5f25ee0e546a38bb51bda272c59e81191a5a0bba084c0050046030463886c104de00140118ced18e2307c0fc8109020217ec39e94c52a9a0aa488595010a2e34e456786ad01322cf429d82b905e503060028cb907da31c467686c104ae03041e3988a84e72ed440d8a6884df02bc0678d591769096682c9055044b52a4a6441ed82e6617a084ca8b0201030641080c081af0f1c9668de6813310ec04c93b8800b001450f802301ae09c415f8c9f01c61fbc5cf40e387c64dfc42388492586078c32981e081af035c00283c1004631643608607173e038c6858109164a37b468185df2d05038e0028c590c0e2e7c06b835d004608941fe8c1502121cfc59281ed2a7a03540b980e2844b001424f412f8bce64a206bc00501ae316415f849e81af00141f183c1080a211c95c80230d82136cb3b8b9f0bbe340c6f68b252d1a2b5c4de8d0b1cba17ec3a685331c3903060738800814b0e040dc4099897613bcbff85aa800b02941f1800501820eec15f8ac11092211c961899300461fbc13883e3077615ac55e8a510bde2794112400587c60eec2048849259a397c00283e30776026401140058046029406b81c507c6130c1dd8409109215ac42392c303c2078cc2e812f10524ccc36080050db104be9828c9081af0eec1f18409109215ac1dd84091092211c961812f09b62af2052c3e3014a035a112c9a303c6037c0f0816d0b9e0892060c3bb00460dac3f780c0814b008c15f87ef014905f6704817d1cdd02961dd840910924b343f48847103e4b0c13884c30ad60294112d3b31721038e01580e90185035e1f180d6800b096400240d78046035c1dd840910924b3472f80e3013304241b580c1013230d2071c0230776102442492cd1cbe211c96180e3044a32246f681e1160e057c7598e6f191908960e283bb081221242b592cd1cbe20a4999884725861cfc1fd84c31cba1b040af86d903c609640f68005186a2bdc7378eb3186d00163e18dcf006e001454d41ed87020d541cd8dae81c70eec20488490ad64b3472f8847258604bc4bc8e5d01c62f3426b8aea825f2dfc094c1e103c6047606f80630b9d038e1dd8409109215ac9668e5f10524ccc42392c312f239743608b6b0db21f0c6e781e304b200dc00281050faa04ba06bc0d7182a008c15f827107c60eec2028849108e264c26187ef259a1fa440f92c307c60eec2b581ed014b5e549738db72f8a1ae435d871b02520474171883b014a02e43e687a50f121e8c36e822501c60a7a0f6cb91154a2ea45e684d70531035e1f183bb182a101442492cd0fd2211c96189930046035c6328c8910f617bc5838ded16fe0be46bf8c8c81af30541f1899300461b0426d858f1cba174c0af80d71a562ea47378ded2a41035e0af83e30776101442488292666008c06b8e6f186a2f343e180cf0232074a06bc1ed004621d417c8a4b1bda35ba060cb6b30d2102204ccded15ed01aebfd8278809b01ac7d791c30492468a011c023009a026416182c117ce301c6188bf718760f0cc5140998046026467e8ced01ae342a04cc02304e6013406082bf299e2f9c60f8c31187604241e18412809b008c04c804d05860b0462c8c831896205c648404d8046)))) (q (q (ReplayFast.packedGroup 6 0x414095813105860e1c0b383cd044a05ac4c68c4720d207d4662422582ce0f341c3816b04de08948348c44844b0fc41c388451b12147c1128cbc84df0e1c0b3816b07e20f342ec826f10d236dcbe280af02320a744bf92c31886229c42b426f870e059c0fa816a844b25fc04e8119140606ea0fac3f1079a176436092f710d2356447797c5015e4b0c08c829c82d731344d592f7198623e4724897e82cf05acaa2814103ea14640b341f5989a26d4665416b8c362dba0b3c5d90c0a229c961982102be3762098c68902570414095832903ea0f8c098822507820f542fe87a102ce09bc03a8cd082cf24f4654885320d2329a098c10502560ca40fa83e3044a0f04098841306a104c6082812b065207d41f18def080217f43d0822507820e1c0c6965114221c5c3b4876f0e5e0a8ca2292bd06ca607c0b3816b13321f9c098441399a241a44298cca844b37bc20083c10449100603a8b9287570d942194329820a04ac1d58def07c60f042ec818d08260ca420b89ed170a3b4495581e308020dda20bc10502560eac194841706a30f8c1e0838720d23b4495581e32086057c06d8ccd198e549c0a48729113e0d440dc4417820a04ac1d583291bde0f8c0c68ed12556078c0af816702d639bc4fa8b8d026210063f4881c865337bc20983290801104e1f18edb137d10065c2839182ba2aea194cdef07c6176419483910b2646a21c8cb8f02ba10045fa43298e7a0ca42cf85391bde0f8c1e090691da24aac0af822517122e2c29180d107210ca618f83e30bb209fc4ee815f06520c942c6933d23e50eae6f78b87079a27c4138906919660eac65a81491b8a1ca44298f45067232dc6588ca30b320a621d5cdef170e27c41ea8271075632dc2c989f3053222a433f8ca2875737bc5c383cd20d232cc06889f104e2176429c86690e7a328c14c859f1962148c1c8815f0a32303a1c8d72d11321634278845b0d8d0a661f485d90c0609fcb9588a902d61fa42e780a31b6d04ae082898d020a04ac0fa83e3078217641c882990756164ca1542998bb20f8c1c883c10a9a0a64112c15d081107d62c88cba8257263411283e30bb20e4409583ab03ea164cc6689be875764a4624412b844a1534334812a872364a4623412b87c60f042ec992920d227145b7812b187d089630d8c4082574abc2ed83e3114e22a496187e92556078c95698e500c6059c095822485330a6448c41f58b2627cc13f88b102de07d21bbc063146e071a1a8c09101890bce03182e38146173a15cca8903790a761c183cf03c2078c0af80db0366337404880970756540446242998bb617545c64225ae9e028c48841f590a20e420a5ce27197504160a58105161607d464e859b0bb237d451999311152328464992cd0eee620461e41f5820a052c52e8591194105f62ea8e26829704145858c9507c6052c1bb8c9c8297041464a814b00ea32820a5c1051616154431e8b8307c617641e099291da2242c61e81e31926036c0be8c9b0b4250aa082c1050296176434489f6829724cc34482250296166c2d081f5199a0a745c741f58b421694499822505720b0c2d085a512660e141e7829903ea0b3c29092cd1c0a0b8a15ccb9319a2245466142998b4216949da87f505721ca42f789e52fda2e220a5c5d90c06052c45488a7070a0f3c1f982cf0cfe57fc5c9414b8586052a112d32f1265052e2ec99310c06105c61f94a5115104160a5829915aa041427f8b1a820b052c58783e305322b5411285db122e3b4495581e302be018c57389bf1312275458681050f4e261a112c225161d0a660a58b0f078241a400e8b12829700a40a5829909020bcc31e890f17250bce1a883d505e50a660a5802905320f5420984818b3616942d084810c7a2e3c5c4841f1719120665b8cb1083e32d2209c2f30c7a105c4df85d902be277a179cb870bb2120433f93d4853300a414c8413170e0d442d282f30539104e31e83e30c422dba1a8c5d90f6e127a179c41f19610a661a8863d082613d45c6414b8052052c51e85d9053216841798cb48533176430188a711624ae4428829908160dc4b468bf88533180c45392b92d1a32ea0a5c0292b620f5c0df94e1147a04e42ec84d70532168465a82b907c60f040a5890b1951135e30188a711524b0c9668481137e3eac515815f00f64aac26e849f8eee3102240c60311622144c988ca31e7e2faa1c8c391194510c60b78c0e882f25045c243958f4655f21a8cb0f196a0d441ca441394822dba1cacb0f188232d40128b868723290461f42d98e260b621c7c69f0e050df68348b00868736dcbca80af0f950ce61bd873f13f10be69cd876c85eb4b343f483cd1b6e5f143be80af02321adc66f42f3945e3342171c77716dd0b7e30d8afa8573186c623429d853a148c16f82b9162d0b7e2cd85a5197d0a6614c859b0b42333214ec29d162e142415cc59916210a762cd85a50a1232fa14ccb150b262c5a13dc5230a1109ce29b813d116909be1c3872914ca591c3b7876905a660ca12cc7292fd108962ed8ed483eb32a420f8ca481af17eca62873d03ea2ae2061c3ed2c8101762f892d31442030c02e40c1837a5c743b740318bde1892011c3e305e9004604b81b100610016011800505864cbc1608011018231645cf8c9f180e3ab468540c180220014011932f05820b0cc3280c101ae) (q (ReplayFast.packedGroup 6 0x15c63580371431015e4da805682e327ecb514071ad1a352202bc03703aa035402b84f302e2343c73594af169a01c44c58231084105c60b88ce71a7a216c38e88f5105630641e181f905e113ce0ea80d500ae00dc6738d3f09e6343c28a83811a7a14ec0c380e1023225fc41944f383aa035402b803719ce13cc0a194ab015e263c60c44f39a7e05bc67383e90bb234f442d853b0a5a23bc47c80e1102a4b0c27b81e483ab295433480570aee035401b8c530bb217c404e81d518fe1c742798b4d18c117c601b80d50aee314c02b85f118ea195463f466994aa19a2350c44518ed19a601b83c10aee035402b8c53190226a42228c610a2a31fa0eac1431d920754a5584410176034a0eac1430a660754a5581b7036a0e6c05d8091002117c60a185330be252aa32ace5f0b3e249447c417182863b24a55804f0176224406981708a9b0dac3e1451587022afa222cb4f13e50bc61b082f081ab015c01b8ded01aa176430d8c4f115a31b206ac0571b5e0e741dc89cb0266035406783e30bb2111406d92c8888b111428693ae888b5404555810088370fc41f68cba85470414c1c8cb48533042c0ad411f988a145463a40d782e61efa053ccbb0a2a34ea02bc0570caa186c5ba82a31881015e3348655006e015c14c89351489015e02b86690bb6195405380370c36313c1e2811f255e22a43f481c9038e02bc08c841b18d2166406b8c6e823f176c08f44318a3210c202bc0570cd2195401b84450533286463540578d4219a42ed860311521fa432a80a7006e15344e78c4f0f9e648405781190532015c62e454d8cd211162ed854c80af13c439f8625012e111402b85788d43195433485db0c0622a42ed92cd0eee047a0dcc38102ee06e234bce271a2d19a632a86688c43070c31046878e7e189232ac94f0ca91a062ed803718ae0ca695785330651195601b85770bb22dc432a92ae8cff5a345e940d78a66035a32ac3e3116221440e786548a2b0fb40738515316d05ae4978104814f05ac05384258c3631b2053c16b121a109405386698c362dd2212c16b0cd2243430188a9084a31b2334c16b121a00dc30188a9259a1fa433498390cdb1ddc627466982d62dd45d88a431569199647493b282d7253c0b540a7a55e029c454416b82d615dc5bd85d5115905ae01b8b9b02d62dc232ac3e32fce2d6a328ce2719dd193eb2d8ba08c5b5a344794625870254f41fc81ed0055015eb0580568c4317bc2e884bd006117c60a185f12876157c39299068c0343bc93c856f24c115e60a384450ac5061e2c981868a8728c46394521819264549a580d88137051404d81bc89ab1354bee43ad8caa1afc1d643918f3619b21bbcf4518d100de16d803702cd09fe96181e303d60dda01bc15d131a057401b838702820f5cb7080bb018e604cb9188c480eb1afc6424037806e186c13f8b81058201d45ba427f806e186c13f839100ea322a13fc0370c361764160811f9c4e31ca01bc61b006e0b044ba8b74806f186c2ec82db02ba06341e6803707c60e444ec8ed12556078cca68376814f0f343f492cd2ef2071a031c3e3079a180cc5a827f1152018c3f4856b05c6072201bc61b02ba00dc1608c6d070e164c2cf8c6f09ea31a201bc3cd0c3617640ae8603114e22a444287e9259a071c0e4877b0efa046401b86510582273c63685f50d720a6408f87190a8631bc62e8e13137e029c29045018a0215e22fac3870aa314e439e94c50dd21b9c115872730061daa2a6ca430c0514ee69f85931a7914860af84550af11446c048a2a8a131d1442044f58a721cf4a6295e30455135e472885d0d1a12ba1bec8e509ae2172194ca5311510c3e18789831fa10c3e187922b235d0c3e12589c323890bfe18782fe85eb0b6c15f816682bb0b6c0b382bf02ba13d401485d900120bd419483e3078264a41be42f58bfa29cc8348b0111722cda0b5c3bd0baa3af20aec01d02ba176427a816b15b224b4569416b8c362bf448983e30cc9057627a815d0bb205ac30d8b750c022df20b5c5d90c7a24c40b58c6f18da166c6f58729326222a417a8c5c82d717643bb8d8911f2143443e8df502d6180a17ac37b05e9057627a859102ba186c5ba8b8107820f8c4858ed1255627245b9415d8c7a24c430d8c7302ba31b227ac2db0582059a278c26901d212f405f80ac89b7148c9dc44d78d2e1632113c05f04824b8411344d580060c52254c6bf09a9127e21d8523095111e623c92648903636ca7c445b95de2cac1b28b3488671b7c6a4441fa1da15d492c441784d25402209c62d0c521d3a200c3c914150d464918f86869f188458143298bfa2bf46c4851d0bb21ddc59b88f9147a21f453f86028547176c497429d8232376a0d9d56b02825b8405d80c7069e034c04881b284df025c55540ab815606ea112c029169107d699e858882d717f459d8a7f0b4a1a820b3c63b020905762fd873d1cde107c29982591236161c9a89367184904ae36083cb14e103762ed83ed04fe5cac301806301ba22a4966812a8263181c071412ba5ee173a082c12b026204141618c94820b04ac0b38b83077e176c1f189eb020a063476892ab03c62aec424815d0fd20dda0b3c13102560f646d78a55193104c60958105187a04c464a8389079641a44d587771932325c47c932f12fe1ef471e8b82826304ac2bb8c3c8257) (ReplayFast.packedGroup 6 0x32d20d3c321051a0cb40d3861b18dd069e14680a5075a0f1c2ec8df5115222ac96687e50ef61c5c30d8009051a2f741b789ff034e04640428376875b186c57e432d851a0cb431d82bf196d0cb6146838d0bb2002415f8df511561f942f981d902320a3419689ff06de2fb21c6c0a5068718ec15f8b0e86430a3405285fd14fe176430188a9259a397c59c8d45065a32d415f842480531fbc014422389b612f4c00843b04461ab422e80f485b31fbc004428d85820a32151c61b16090a360b3828d05b24cbc151832114ba18ec5c74321851a0b7e2ed888685470a342ec859b2d420a3416c932f1dbe17643cd859b11524b343bb832d16de64c4c498b84851b0a342ec863b044a2974c408b1708622c32146d655044902662918098844b18ec01b82de840f4cbc00441a78b36069a0a7c4bb029d074ea16960103a5077e1f48aa6837328b44d681238246049c5d8416b96ea2e540fc8b608297317460581f919b103860b99514814f3b7c5198eb3176d002605280290012029c112815d0a9e2c8a053c029014a029c0a580e105822c4a070c029014a081c49740a7814a0574053814b0052153c70c9069114e0e3496181e12086057c1468b1c814f052c16080a502ba00a40538b2101c22c9a053c029014a250c0528029014e081c0a5816b058604ac580416b814a00a433c80a6829700a4052815d0296270459b414b814a052c0ae802914aa2c820a5c0a50052081c1dd83211fb5029e2a78b12814b00dc161806280df06dc0dd809103dd01a6068806880c700dc15f814b006e02940688069014a17bc031816b0bb601bc0538343114e077c15192c3208606e21a1cd9f02d50a8e39f83810bde22a43f492cd14a64b9c2df83430e2e2abc22194c90ed501be2ed80370bde17f43c0840f0de21e8471b806f0d2e5ed42a381df914e22a496189e50e8d01be1c08eef0e2e1c9418b92e703e223bc3b6868d00dd0296052814b8a3205ac03185db0c0a229c45492c30fd20a8a052c3ad029614640b5809d00c6176c01b8605114e22a496187e9259a5f146db92e7023202bc38b98f90ac611041ec80a50372303c821815f1cde1d1a0dcc63b1945029606b80a50372057c01584dd03be036c056414b80c605ac2ed83f10f02052a151d3b305450eb60b585db00c620cc30288a725864ecc1d640638a3205ac2ed861b031a018a13fc70b12b61cb2031c60511521fa495688a725864aac96683e3077e176c28e92e700c6152413f40638bb6018a1d6ccb317da32c434f83ac80d30274291843b0b56136c27789bb0e4201a228ec3c511524b6c45843d9925e32ea0a5c519273e1b940a542f58f161d020c3c80b1a8505d639e8741076905ae01b82c3006e05d40668e4b1bde0afc1ec81d1269a1fbc2db85b50ba6046417a816b0a9e061a17ac175006e392c2e987ef269a0afc29f83bb05ea14747ed42f5862222b4662417592ea0bd42bb85d9078e164c2a78baf09e24abc45388a925864b3472f877b17621c5c0ba85791766410c3438ba28b2718ec5c342f592ea00dc17a8b948aef25d42c88bb68a7f0c44082418790b632cc69e88ef030e4b0c95c8d3f2dd6350c39e858b0a77057c0614227870e06ea0bac7710bf614cc737817502f2188401840338066089a294c5dd14f1147eadf8a388837177cb34408b8032022a112c0090449000e00187b28467177c11943218a320602173c3e308350b966f788d085b3063449942078bb206020eac18d02b9045608a82d8823f06343204029831a00a206ec5b5128903560e0885e8117008417240578a4a022a01ec03d040d00de17381d501ba035408f809d00ae186c71f851f006e0e243cd91431f460b0455083212232092c5eb42e783aa035430d80571c7e037401b8b7918a60e243cd8aa105cd075608f809d00ae186c01b853b0a521734961982102be075229dc0d500ae186c71f80dd0a3e389c64245298a9e316a08fc61b00ae035471f80dd0da2147c2fe85190a5245ac16086bf023d147e2ed85d716f1037602b838901aa147c30d853b0bb617bc01b80dd0d0114ee06a851f00ae0e2430d853f0f3613fc29d453f81aa147c13d80570712186c01b917b154216641738c508a77176c01b8c5b01bb4c4c2f787e9259a294c06e89e88a3f035402b8e3f0c3618ec210c2c116dd0e9e2558e29096103767158342812b025496b802a81ab186c06a803718aa015c1e380dd265e31fc52682c11916628c62340dd8c3603545bd803718aa0f1c2ec805701ba16446458a5d190e10842cc86a081bb015c30d80d513b203741608c4682fb61bc5c040d58c36035428f817d00ae0b0499783a70baa0f1c38443a7874e311228fc61b01aa015c997817d149a175464280751cbe147429f417d806e015c5268c5b265e0b0462980e18cf2041206ac61b02fa61bc02b853b14ba186c0be8389006e03545be80e1030e147c08c897f16ed14ee30d817d30de2e0427bd6911cbd05f601b8b71006e271c02b817d18b6297462b85930582037408244f387865b22213d5470b1902ae05581bc81ab0e242cf85931cbe2ef447780d5257219fc3cd873f27161da41608a82884302741c480d512fe06ec08c815f02e6056c02581c70fce1fa496188a903be181406d8ba685e304b421341d5871206ea06ac38912fe0274c5681bb0216062a02bc1d501aa))) (q (ReplayFast.packedGroup 6 0x110e0048cd28863002465c442f8012353a214c0091ad910960048cd6881f002464843d98012358a1d6c009150d0e360048d5486ef0024660435f801231ea1a7d1d30ade434a1a1cbfd18023024ca193bc865b533425743299f461c048bd432188a6145c92f4311abea11844ae86910d1643cc87a86f521e10bce3a4939885bf34fc50d8cea85b3345c5d18a0f1a1d0af629685951ba10a8e25a95d71c5d0a3628d93a8845b0f8c3038abb0253211c42492c30251079e08e81e0820b029c002c0090009029e01896a5181a1e642f585e90c2a149c11180a7020a079cc37916519f6114c67841e799f235945248d22820b00c4b5285d30f05029e01887992d4a17a430a8527044617ac08280a71789041601896a50bd2174c60683e3020a079c116427b8d3e595a116cb9d0f6a264a0f3c4b50a5a187a082cb9b16ce0eec35f836b2ced029e5dc8105178500c60be860726f22e8436083bd07c6079c5e4822d172600c45e780a7132500c627885eb0a4a183c2df86c100622eac1af85a91c86212438b9333105222d408c87c316d900c61c08030845b0f8c360825705421b6441041e78bc6029cb3b40318a4a035c36a806f0b7e05dc018417d83ce05f4baf8d090bce2b0c1df83e318720dac55d83dd2bbe39141798848844b330c3388d56844757d42319507315a06d20bec1e7040e08941118a4902fa319c645838100a22aec4f48848844b079c10382bf04460f8c11280d112f61adcbca88fb10a2073c3328bf8844b0f8c3328ccb0d7e23b46be4223944a316c07182bf1941081ebaf81e68407179cb41415d8bce04b4296815c83cf079c4018bd3173a3a2c5b441e783ce080c1118207057e2e02103c3e3057e5a34484820716b5088e3ed955d1725081e42881ce84070f8c5b88ba10c9e03441e086df120224144bd92cd0f761adcc4787790b62177c38b8b9b0b562e5c28b8a4683cf079c1dd820317923a2c5b2420387c64ef447788fb257221440e7982716d9079e1f18b99277a23bc95c864e83ab1cdc500802e835317ac55141a787c602061df808083373e7c8c0847f22c105a60f3822d02d228d4242924682d31244c7641679a2e3084677842f1a91057638e8552823f259460b410588a6165493440f5924e34442148d0d0b2a48da052c8e11f4a305a031d87110b5017639d82d6806f1b0435f8c7e805314b42ca8168802b1b0435f8c6a80130024052815c8013002427f8028801300dc01485db262600240318015259a1ddc15e8c5a806f00dc01485db0012005431e8650806f00240528029006e176c5178b1e806f0054677863d164d00a601480090bb200547138ba08013002416f8036801300dc2ed800900ba03d42f7827b0652029427f801516ad03d601b986f014a00545a985db00c6186c5178b03057a2ce201bc05d01ea16942d083c70bb200a40318037020a047c30d8a2f16ee0af45d641058bb200240148015020a2f0201bc5d90052018c01b861b145e2dec15e8bb081eb005401480a515c6176403180f5023e2b6c4d58ad3057a28bc56c411f878e176400481058a4625cc32140f58bb2029401488ad15b9029e1b58b6c80bb141c02e85db014e029403180151bc622a496687d725ee2cfc15e8b08814f5cc4aad405d80120294014801515c600dc2f785d9078e01745e98603115222ac96687e50ef62db438b836f2fda4b4c0d48bc080bb176400a80a500522b8c0318df511524b343bb8b81057a029a01bc029002a2f3c27c80a515c500a600a8105023e075402e816701ea166c2d28029033617641f282d93252315c01b8c508337342401b8cf682cf017408281d5002a03d42d085911a0903d6103810503aa017416c94350bb200a407a83e5275903d616c805d020a075400a861b18b500a6103805d020a075400a811f02ce03d4103805d020a07542ec80290c05059e103805d020a075467489e3005322a496680290cd903d62cd85a519d600dc672405d820a25441038105002a047c02e85a5019e059c07a80990c3631a20b3c3c7034e066a02ec105078e176400a811f00c6180c10188a711524ae4966877b0e2e069c28c816700ba0afc6c4854280bb17f400a87a10be60afc111853300ba1d143b2855d02fe3b3c2c642238eee31ba0b3c5d902ce28cc08241a7820a13e403186c1057e31b20b3c207002a041427c8d49023e018c06782bf18e626ac04c8d3a820b16440528207002a2cfc1f185d901ea64a458440f5857e018e2c880a50c76005458d810500c60b7c5c940638c7600540528b1b020a00241038cbb1d6618bc66a884f10fa278c66880370a3229846614037819e148c1114015802a0a34031815c802b25d400a828d006e186c15f8c4e806f059c00ac03705be00541dd803706da176431b4015802a0a3431d8b870a32362415f8b74806f25d414680a506860eb200ac01512a203d200ac009014a03d401b8225002a0a8c15f81a6844b176400485f3014a03d472583e3069e1c74bec40378bb2002406780f5006e089415f809907c664a405280f515fe1664572836b13b9089616c8224806f111400485f301ea392c01b41a786222c5a01bc0371d660f8c1a740f58012069c19080158e7a17ec0df87710a663e3c2c384bb097a246c00a80f50d226304a704321814a0a34190842509f20eb2190c28d0bb20e3427c892f057e) (q (ReplayFast.packedGroup 6 0x3e407f843312e209bc0b98135023202740768097057e0b0c4bd844901ea24f408282dd005334cc69e8d3f0052339a07ac09d01f2031407980ff086625c413781730216043c09a831301da09c407a822302f9059e67b828d19fd03d607c80f301fe0314219897104de05cc08582bf05860c4c04b809d12f611240878135023203b40b380f5044717dc275858a81eb25ec111857b01c61b7c16f850f01e905ce07c80f301fe0314219897104de070418980ed057e0b0c2a3897b0a0a06dc0b9811107fe000c79280f3018a03fc048809d05860afc07680f90626151c4bd8505036e025c219897101a609bc0b98615020a09ea219c5b92a1d09ee07186f1089209ec2bd8751086509ee9f286f107fe062c0e08111000615ec13d80e30eba10ce35f851725023f04219427b8af6178c08f876b0e2e09ea2bdcd43196634fc4cf8d0e84f71bc435f851704f64a0461086e117d9141630a809d070e1d643b181af0a960414a8385048a972264a1e4547818a03fc30a831301f20274076809701220afc161967d08862574319935f099e06dc4cb8505070e0412282c55901c5133e1478285013a000407980f9057e0b0c28285b90b7a133a282c28f050a027400080c501e603e407f82bf0586183c2e085c5099f25c413781730222626a221c5eb30565a3a210c03f2d810c4e76280c481c734cc5278cb1043a305a062c0f901fe027404880c501c618cc71a93670e02145c8b388cd22ad038e04e80ed057e0b0c13880e3058603b407f82bf0a2e45a434f80818a92154c51f808109b5031600283d501e603fc04e80970122031409a82d1070e0c4c5328ac4857b17a42fc8a050e7a220c48d8ab10a4e224a133c52d096a222415e42638bf20e9413182670f2a57721ddd701003a06021c1c3d30a090d26360893a861f02b413742b98cee30ca149c79f0bfd09563cc9618845f0e1c15c42078a4a2634a1f810482a31b443d08669231903be9da8592815709540a88ad30a8e1e7c3cc8b7517020f04c1386df12024b349de8b790bd65a3c29285bf0bee081c1c38dbd16f6177c52d974d0d6e1c5c6e0897d26ea02fc05582c5170208bc5ad8e39262e4c1418c844d06ca04d404a8b72815703bc055422f96b638e498283192a6663dc1b28a89057608bc5b942558a8e0544569825516ea18542928b79052619dc5b742938a8e2dd4149835d070e2dc405383bb0a824c145c042938a8e18542938b7716b63bbc07f81bb037a5c74971830f04db568430c425582a22b4c2a3825516f20a4c2fc8dcd2df61cbc5b885e30d7e09b42f48b7b281a2974c27874b0a1a2df45b988ef11ee05bc296888510e2133c2bd429384aa2de42a38b8107e21afca06850d2c8a1082136d6a50a8d09562a382138a4a50320a8c54702a2084c5ba879f2c3a17ac5bc86d1283d05465be816304aa05445c0425584262dd452e825516f9084e10996951701084e2a3821316fa1504aae8b6e84ab151c3cc85f904262dd430996210d122de45bd8ed716e1084e2a385f90f325af45b982933219082ebbf8ce110b9076e1e5877d25ee177c27f41d7838228341a481ec82730b0409c41718d12001209cc139088a0b0c32086c10796001434485e7084a1a1c52d4139800a0e142a9800505861904360801d0da20e0c31e83cf02e207444d2813903ae18bc1b4816121c25ee4b60874683af00141e7817103a204e408c81d70b7616d42db855305861904360801d0da20e0c31e845d0bc6391c2ec81db0a960954b51821311de23d40fb92b9110254cc38b827b2e4a0ddc22185890d5a09b4105968d12ee10922c4cbdf271e16220b8c00505861904360801d08ba178c057817087070b0cb7083830282234407c80c731321d1e5ef956504f91cc696797948e4318a474e471b8d821afc62243518e360d440d0819f1eed1c6e7c190df033a41fa38ccbef0a4e154a03ac6c100e91c4e0c2866d2172090c856470b820a0e2a384c61f255216921d6c58d2552164a071c519075a1684071837684f7146c35f827a8e030b741c646f5886208643024011835e0042377c3c12ced1b9629f84311bf65f1236ec6cf0dba444a367c2410d9e44a236ec6cf0dba44a2367c6cf22e91b76122913d2b4e425c0ce91748db31294024844c8d9f06840cb913d28ea42f235dc4fb22bd1a862fc86170c1d1a5e2f48db08d23058c398400980121f4a343c00930c91a060048b46830300240c0467f801229da33cc009166116be00485ae8cdb0024a9046698012533a32ac0092eb1194600489e08c87002458346418012312a31ec009163118ee0048aca8b5b00242d645a78012169a31bc0091add18be0048cac8c4300245d4461f8012349a30dc0091a3d18160048d148c07002469845fd8012356a2f8c0091acd17be0048b508bbb002469545db8012351a2ecc009199d175e0048d728bab00246af45cd8012352a2d8c009167916a60048a668b4b00246a045a1801234e22cfc00916b1166e0048ae08b3300245a14593801231922c8c009190516360048c708af30024644457780122bda2aec009186d154e0048bf68a9f00245f345498012307a2a3c00916fd14fe0048bb48a3b00245ea451980122efa283c009178d13fe0048bcc89f3002461d44ef801230d226dc00916d512f60048c3089770024614445d80123322222c0091721) (ReplayFast.packedGroup 6 0x97e11083cd03961f9c3f892b911f63d5c0c342478a4e040408a86cb0d4218a4330832c84432e1c5b08969043a2eba0aec0e3001a149cb2c8069018a0afc161946d02ba17dc4c5893d287a5a3c2e98221195e091c1e092b3304e332c5c98cd114f63282123c5d307824acc123825f06d6264cb3b86bf2dd635a212fd6eb0571091e327824706ba06f408c9628848f0f04bc942218de203d40ec822105b208648944221970e32d464a82f11945057600680e30a4e51b4b2c82bf058604140ec800d0586038c2939659020a51b403482bf02ba03d4110806311de4ae41e38d77030d08865038c95043a339a0aec221001a0b0c07185272cb20414a36843300d203446e0933b0d6e10ac1238cef1a922edc0ae8e5e848f279c5d88b950bbe0f1c52d4221801a0b0c07185272cb20414a3682bf17663534af283cd0bce296c16f86b72d0905f61e68d7681c700146f7800d057e0b0c0718431088a0f8cb148abb0232211c1c392c32e8e19ba071c2c3057e00146f78081018a557407386e3070e038c3fc87fb1046241c14f96eb042e08642178a2b0c09038e54680c280cf4e3cc8f84ae801b031415f82c3001a00146f7806701020f8c1c381bd037604640af9629088a1b8c0d380c30a321fe428b88cb071d019e0068005057e0b0c21885490b421a7c28b80e70dc61c0cbbb88c7085e4b0c40f80c3053e057c10c89bf0c09008e9b395a10036003c0dd81b5070e056a006c0e3001a008c03383c10519019e37186d70046003415f965900ce1b7c4e88b9280cf0afc062806904f6038c2fc8799075e281413182092c6a05f44704023801a0f8c15f80c500d209ec07196590442089c3718b8b198a2fc401185e11932019cbec42278dbe1b8c6654221801a0afc062806904f608840714223890e12247fd42218782088407383e317e2145c34f8684844355745f885170d3e4cfcc02870280cf1c5c1c387991ddd003615f80c500d209ec0719659031a0b0c28b800d0d3e019c65986e30e06231c46492c3259a030c42d815f044d019e07182c3057e06340349659018a09ec006869f00ce088c5c3406781c60b0c15f818d00d25964062827b001a145c37182471521003628b8a3f1832306c5b089a717da1b8c25a8a912c2a10b42f080e710f221fcb08886d104e097c12e84d10a520a7c15180b30d7a019c298852f0a5a003411087dc81c701a406282bf058609ec07182dd878228740ee427b8a4a03446e0844302021b2cb3e41ddaaba32f20e3c3e331ca071c057811903ba040213bcc1718565d7c5b142238a361afc398417d8a3e111c1cc88a082930f8c1f68430821f08742d24069818a0afc0878149000a01a40be852501a23704111861502020a2c3b183812de22a520ecc6df0dc632ea0bec10f0292050c002806902fa076413d831305860afc0828eb905ba1b8c37880c507020b6410c86bf04ee1a7434f80e30a4e12bc080938f052247fa13bd17f0ec609da16ec2c3020a0afc16e43138586043c0a1814902fa041400285e9057e32546598b87078a26dcb528cba84f70b0c0878143029205f40828147000a01a40ec85e9057e036c07b860f0b7e17e4433827b196632ec173865a84f70b0c15f8005020a031430785f90dc635e413d82dd870215ea13dc7d90a2621fc8858fed104e090414f4223821e05240028143018a0afc161968f0a4a034422185f71af2040421d8105183a2ffc60b8bed0dc60c820ecc10f029200142f48143057e0b0c0be8105183a30645b08bed096a144c2f285732d4a30820bec10f00d206b40a480052d6a17dc299899081eb03d460c41679a665b146584069818a043c0a480050376057c2f48143057e0b0cb5280690a1a149429380fd01ee059c0be8d43184229bc10e8cba82fb1b7c0ec80c3192a32cc1e393a882cf09c415f810f023205240a180050bd2057cb52814702fa0f8c06989710966059c13d86e1044509eec968e551715059e1f18167325a2e4a0b3c6e3078213840b386651791088e073963d018501a60878149000a17a415f96a50de203140dd815f02860b0ca1f860f020a16fc0db8ce30202036c11180691b82110c71b86b72e764b8c0f8876b0d3a07943fa87f9259a232cbca86fd0dbe2eda111c1d903cb0b9c0f241d98fea1fec96689070f5a061a0dbc2bf05865b049ff810101a20a24148857b01ea1afc5ef410f818a06f408785e9023f0e1c002410f821e03140db80fd037a047c48e86150b7e3b2a0dbc10f018a0afc0db8527037a06d4a1f810107024ffa0dbc10f023f2a5c0024115874e0402087c11f021e004c0078115018a06f40da8381031605cec97875f2d6904d61d889cc823f17a408a410f821e045600280c531a5043e06281bd021e16fc2b0855f0cd6112c292833e821f5a3cc3b80c531a603140da81130daa03f407b85c712e200ac03d81770a66172c0de86110ec65a3c0ec82bf0586041408a87990ebe0ffc2bd85630006532c07a86bf004d03d661083ef17d903b661087331815031618980c501e603e407f809d012e024430a843312e209bc07681ef0bd214dc2b0855f0ebe1c940db844b099e25ea076c0f901e603fc062843312e209bc189809d000203b404b8091057e0b0c0b981350362042c07a967d1d120a141478443100e257431983ff047224f44b681050ab2047a07ac0c501e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9495c87e91096102c31641738de217a42f581350fc21f9495c884b0816061c0ec817d044104d60d181f309fa104208ac049022a16dc2f485eb2a2a1ab422441158092183c2df85612a2a1ab422480f5acfa25ea01ec6152aaa1e6437880d50eb20d74024803d07c6102c42587e501ea152c616875906ba2b244cb8737022a368460240f586ba020c0af956903461ab446a81130d2d03563b5978312ca50a401e939b07c62b244ca836d033e58a45ae40bd804218543cc80732aaa019c02480f3009a596415f82c30e2e19ac3af875d0c2e50f4616905f017a034437880d5049a0dc40ec917e81ab44d482584fb2265034607a83e32fb2179c2f18b64817b019c01080490cd6185ca1e8c2d0c2a1d743a882bf0f321bc407c800d12f638dc05e849f062e560434d40bd851e0a1403380f3004201ccaaa80490cd6185ca1e8c2d0c1e16fc30a875d0ebe1d4415f87990de203e42198971009a596446b872d08d61ab431a870f022e56644b288d5159200bc8439089293a4232039c06701f2008421980f312e201241ea80730fda588c30b860f0b7e02f4394898511ae25ec356828b05a2476205ec0490c2e183c2df83190ac20a2c6e0898480e7019c07c8021086603cc4b88615057e0b0c3af87990ec61d641bd86f107fe4f94039828b156e370475f407387aa0124c5f831b052a0b4416988c50cce1ab403988dd0895019e0108615009a596400682bf058609c400b818900ce0f543af879906b21d641bd943d0bee0ffc2db85bd156e161c18d807d26a5019e0c480170c2a55541c5875f0f321d8c18f83410de22a5403388d50bd25a22033d0972132421c8498f79210a19cc4dc403d97da29d461040218a4a149c9b980fd01fe0134b2c800d007a005c02987a92c06155c22585e90c560ca43048001026a0a541cf83d50ba2054c01084c0807b1494293937301fa03fc0269659001a0afc16180672996112422585e90cd600f430896b50b7e06142b08db111160f544ce403d889619ac330954b0c5618a422485e929964dcc304800101a200f4c978184807b062400095990a7a06dc05e8467068a1e5c54a802f04ee066c383803d0f8e25347cb403da21e00f484940d18aae509c09a8952817b17a406a889d0a6664bc0bf84dd038636c444592f080cf4dcc0078053153206244378173088e21949cb862926be2a5446a80bd211a3de423f9092809b00340c0804d05165a1a026c00d03021494068844303ca00340c085250bd60344b2c82bf05860134767943d11061bc430a860f1b8238dc0c9825f0eba1d5c3b185bf051e019cbc481f106ae2a6422695191b6107c60c28e9b03e208fc22d824708a64354a9691e6848f47948f9857521ad07c639b92251cee483a033c4a510d6040402e94fb00ce4ffc2288e9b03e20d3c24e82411f9d07c652f8b29163d013600681810a4a17ac4419659001a0afc161819305860afc00681810a4a091c02686f11c6e07942f5943d0c2a183c2df81f1185a0c120f8c96507161d6434d808f0ebe53ea026c00d03025a3c0068181057e1bc471b824703ca14940689659058616fc2fb96810d6e07c430a819304c604047d28a6d06f61d7c02e804d011e1a6c5ff85ab04ca0f8c1e096770bce177c56e4265963e1c7459c4263832607c43788c2d0d36023c02e875f12c9091e16182bf001a59640c9938f03ca060429285eb01a250f444186f11c6e183c6e085c30b8a0a141478421048e03cc9f2905f03e22604131825f84be2cea131c263049a099424e913684cb487483284fb2429098e8b8826324da15c487542638ada15bc87d425f95be069c58b4247801a060429280d11b820a3c14285eb0c1e17142e182c3057e59640c981012de22604a1841e5801a060406886c912f506de1cc972883272b4457381a715d9063e37d88a482bb064c0ae8b611836063c60e415d86ce05720c9cb5f1822304c0c7ca3f0d21057608a83bf278e5d0a08ac0c516d1038e904921b099240aa062c3c10fe502f65b18c17012b0f8cb1440698ed208243b740178cba005c0c7819d216d005e7cb81931f01003608a815d07aa038c00685270866031415f82c328da0e1c37883ff037a06ec08581e5036e16f400b8283052202f4a4186b500fa252a00bc2bf001a038c08a80c502ba0e1c0dd81e5036e174c2de85bb013606f4161852728da0ffc04a83c107aa01a4080801704ca0edc44586b709ce1df425888f70d3a232c37e87050a26089a0f2c5270bd60344567943d27fd045604a815d07aa038c0068527018a0afc1618379059e06ec0af8ce302f6040412380db022a370435b828b062a1c5c9e988ef2586079208ac15d070e0afc071800d0a4e031408086cb00d224f416781152ca6113a0dbc15d001a038c2938069018a0afca1e8387013606ec0db8101022a4ffcca8844e836f0314071815d001a149c1618387037606f408582bf0c1e35e42e2888307aa10cc141829119c602f435a83ff00fa520c4a5409582ba0f54071800d0a4e1854b2c8069018a0afc161946d070e06f404d81bb0216097c307943d03b2170c2e281b7059e0254671965304ca045401f83b7089e370435b828b31ee1d747d28b6113ce308212fc0c501c605741c381bb02be06f408c800d0a4e51b4b2c82bf0586174c2f5822103b2097c057810101b605f40c396cd1a85) (q (ReplayFast.packedGroup 6 0x4ad428e40d58cd2531cc4788fb10a24aa438483ad1452188205ec6e12dd6510495f8653120102e601086f0811301cc23b8ff08103442cc8198951f6901ce0068061091a11d47f040618922123c23c405f94561e8202dc431060218ba006c7932eae124c23e925a8007000c00682bf058609c402d84c30fde020402f85b10b5210c429f8fb90dc6039c9d983cd0bce09743fa87f90fd2208c0e497c5053e048408d821b0729017e1f183c11576211c42492c303d655740f181e1023a111202dc181007a01341b885530ce212f2026c3e30782100c42492cd277a557422e403d8a9216a40878430800700f4001804d057e0b0c02d81d906e2102c423884925864b34c868dff0bee5a3c9de822680b700f400186d7009a596400682bf0bf21e645578a0504aa0ebc3228047030a185407f8209002e5ec4a688a94807b000c02682bf0586016c2f496a50079016e16182bf0006013402d803d807a0f8c02f85eb0a4a50f46ff8ed11bc1017e1f18623044d016e00186d7009a596415f82c30bf21e645578a050c2605743718bf0807b1b8c5f6403b80c2308a010d54b0c8a5322001c00300421434a36402180061dc401082bf007a453c8a3954b01fe03dc292852729923e4c826914b00b600ec24991488077018401d405b9cda093c1288249220e44c405c911c807b000ca3682bf007a552cb2c82c301fe03f407b85250a4e016c02f8073197a2ee40d38d3280e700f4292852700061dc415f954b01fe03f407b805b00be01cc1618061049e09441248089201a370c807901101730a0414389812cbd02262938525098a364416e8cb080e70afcaa594c901ee03f407f8f711eea00ec2668f9b05163a6454a80618ce21c6202fc48b090e3e5a02dd4c91f32406482a805b091245c202dd4c91f32016c138803b099a45f41458e9916662a54bcb403d857e45b407f80fd01ee14942938f9d203a416401e848922e900f602d8271007613348c3828b22265e5c120824f22525e248bf403b81ce32f2001c021009a0afc16186f10006170401e805f00c23e74039808922da149c09a917501a2057c01d81a102ce32f43798d56811300840018073007a017c15f86f1009a17dc7ce9659058609c428684850112444c144828b0202461c0c7917f0dba38a425582768113121459786cf049e45fa039c03d057e1bc4039916d098e13248c38291203901ce02680030bee017c01e85c50b860afc378800d01fa407409a80d1099a061419b9187067a4f0a030c5250351017e01e82bf0de209c4039403d857e1bc4010914e807700ec3b1826c8077088c7fa848b2519000e15f86f1004201348a7803d0172000c8b680ff01a1000e89e8e85057e09c401d8f9d090a017c894938f2d8201ec1a3834b2712457c001943100c25e5c889405f806a09c402f824501125e5c3e2911326720a24145901d0e86461a05cc03d00420afc378914f009a59640068271017a45b405c803b81f203cc01d40b9857e1bc40069659009a008405c803c817b1bc407f80b99f3a45d40ce90970172509c0ab8a992c321d7cc9c40b986b20dec1859939124100f601082bf0de2453c0268271217a02e401e913c817306547ce807381fe03e4079916d0077407482c803b0992028c05c87d110b24f148bf95470d7500f615f86f1009a00f407f8134807b0afc3788021229e01348b690bd0c2a019cb4786d5026a45d407c875f0eb2264480e918f005e13242a2990080430134b2c800d057e0b0c010861500ce00f408c805300e6183cb4786d50c2e367468d95bd08924fc4b1681570c52552c330846b021a0f5418a8239022a03543ac8991005e4d0c05e9112822b0084a3640d586ba019c30a81d90eb226449a18dff0e6e366a039c03d00a600840269659001a0afc16185c30b8a17e42fb8d7900e603541ae88a3022a04d46ff82e71bc24b0c423840b03b104d68ba8f9d032e42f208ac00d030a644419e946a81ab01cc15f8d790bee17e401e8021009a596406a80d11bfe058c7c090b7034242ba06ac053001a061468d9911284e156c08083d5059e0a2418a40d1a2ea44f40d08f9c80e70afc6bc85f70bf200f402680f31c9e30b403980d1217a45d40cc913c81a337fc0b1903d0a0642ca039c0210c2a1d6407c807312f60a3c14285f7185a0afc6bc85f90b8a170c01e80530042019c30a9659001a0b0c3af876311460edc38a83ff06761a6c0b940738bee30b401e8e4f01060afc6bc85f900a604640108615009a596400682c31b3a01cc1ae875901aa054c1c5801b063e1604235802f01a242f48af82d5231d035607980210bee00f4039846920be18543ac835d1c6a30b47278083057e35e42fc8119009a0b0c1bd93e5005e156405e80d19bfe0b9c0ea9698817b42f48af917f2252090c4574073804200f46ce8e3501f210cc07989710bee393c15f8d790bf216d402980672cb20034161876b0e5e5e0c03983d5017a055435698c50896139420940bd9b3a0434a9398d480e738d4616955520be2594068834305d22652033c5b72ac100f603380bd007a198471a86d90eea5a3a01ec0bd057e008430a87990de201ccaaa806701f210cc07989710092020c0269659001a0b0c06a835d07161d6401e81152ad2360c44e84990d5a044c09a41738d8e25ea09ac15f0de200bc824904702e636c409a87e10fc6) (ReplayFast.packedGroup 6 0xe240e1817f0eda503407f80030376030401d823d1529010e0e1940d02fe0e24176817f0bfe068cb7983f503865bec391804302ca0774399802f2e6e0eca0eec14f03722a040c78cbe80870f3c0bf96f3074629942ff81a307ea070ca0683890ad217dcb0e85b70bd607d4c6e80430236162c3b6817926d1010e16d818d0ea6078c0219137227244c488d85ad0c9a2254ae94043801207741ba8839106e225445f85ad2246010c8a441e381fe5ec20eed171224a16b4192888f21724f3c2c2860d22b5070e0f2814f0372179c09c800502561a241ec417f8f3e000c1af814f03721e6c1ec92f711de4ae4b7582c106ed053e0bf932f029d05fe00481c302fe34d20e1c0090b42053c29285f3110650f40b283f11a6e272c08c801d19ca177c38e8d8700ae2cd20bfc0090b42053c29285f3110650f40b28d371bda0bf459a414f829e0e340bf814f00120b042d0417f8ce20dda0a7c14f0f3e053c0048d330012596463496a311de4ae4b4687991a75053eb2c86d1231a1afc3608c748013289c004814f03b904a61f1812f0251002600485250bd6220cb4a814f2aba330a0a7c009029e070c0f185250bf20f8cc94825502fd078e0a7946d0011053e1f181c3029e04bc0dc414f837e0024b4a81650bee0f8c0e18e5d3252188c000815f0bbe355c6ae8f8f029e18e20e4ce0b072610020e1c00903860714b2c80091576212496693bd0391070e0dc82bf0385076e1f181e7267d05fe2ef85e31aa105b69b2930a80130f8c004817f0371002600481a32aba0ddc1f1816d057e0d7cc9485df0a2a17f2004c31f07c655741bb82bf06be3974c94937902be00242ef83d91cde17f20bfc12f03c905b62cc83c102da17540f187f282db07c42fe853302da0f640ed874d0bf625dc737817f13f907c61f185df32520796001835e83b7166418081a282db16640ed816d0975076e2cc81db03c70dc425d41db94ea0ddc1e08e3b03461d141ee815f0ffe00120ecc7690e1a1db20dbc5f90f3a184a0d2cd332ac634da0b6c37107821fcc2ea818d078228540db81a282cb07640dc816502da391c67b416d82da2d146b081a51d6634ea0d2c16d168a35840b183d903b206e41e385ed2a120e0c08c81a307d20d8c16490432d321fd43fb8829106230ac1778241066105960b68b451ac235740b289ef19ed05966b0816d168a07640dc8d5d03b634ec1ec81b707ae0f042cb83d90bda068c0b28367081a04640d287e5109660da0edcd6102da2d140ec81b90b2e0f642f69509070604640d1951f07d2365c1b48c2a83b305b45a28d6107b2076469d879f03b633dc1c28163185607862ff81a3030a60420edc5e714460b0466141d982da35845a283cd0fe60dc4615416d83b234ec0b68a271aad05b61ec8d6103b234ec02b81b902da0eac61541d987b250341ec82c10a4a08920eac5c10c2106e60ea8bbd03722eb428c81d903465ed48218bc10fea4b340ed96fb32922e5cc388bb883b706e45d6851903aa2ef40ec81a32f6a2f043ce882e83b306e45d685190f3e0dfc0ec8adb03722eb42ff9143172e0dbc5b141d98a3230345e081b9175a0dfc1f9940d2dee0e6c1e895ff015623bcb518525177107560dc8bad0a3217dcb478bb9058219c45c4416d8346000c0b641b983725a545e041b98a3206e460681a2837314640ea8bb90a4a2aec423884925864b348218bbd03722e5c72f943f177506e655d88472586410c5de8849259a0f7c28c81b901561b04c948e5d27a6177c0b087171776385c56d41b9857e06e20eac3df0c4507265bb8c75078214944e5801d18a2397c63b8143287e2bfc6f28c7883870f8c1e084090c0e274c094c3e3025105b60db81c307c605b405599290c46177c5dc8207177505b6303816c83872ef43038c78837355745c4416d87c60f049658409108e212496181eb0fd207846db816d05c506de1e083e3036e06e4204884710924b0c9998829259a64349de8bbd1aa659644e58c79003a04643608cf50a9a309a0dccadb2cb22bfc5208847181a4ae4b468b44836f0f8c09781b700062bfa0dbc3e3025e06a40018c7883530f041f18ec73219068e0d481a31a1906a60db8d19058206a20dbc2130c3506a63388ca48347186c0d48d190bd65a940d141a98c3606a46fc81a3834634820d4cba5108a317c33882bf1949068e30d937918be5964baf8ba4833717dc03380548327039c14f418f8bce04ac05e41558a725314299872b045502de296968d02e624044818e130f721402051c53f031e064c1b891050782000c07c80f301fe5d0c0559011209644d442481fd03f654d496686d10146000c05584c3016e1f4442c81550a2e14620aac4c308d610d4898843b02a9064e29f8371000602acc63913b0d8a03e407f8cf30a0d063e29f83711f22000c0559137032e39720abc67f0b49036629f85a5108a1632044c3c107961632039c3d7037e0b3c1fd8fab0e9a25dca7883550d26055cacc4061a87e5cd4220843b01b100460488010801b0034039806101123f7a0c3c44b089219ac4d8417d8d86115a0b9d6cd2d19059e360974a82bb153c26d88450979055e15b94f082ab1b040ed415380060b12091c6d10cd24882090c1b902462e5208ec19f2265046e4308610822b0454874920f032a3f7a08ac11521ba065c7e14115833206847c2410f8782))) (q (ReplayFast.packedGroup 6 0x3640aa87390bb500862a0837b0bf61e6402383870e7a587401080dd0eca0c240cc40218a8200845024199940a1e6452e873d2c3a51b408d85eb1bee5e340c08a9519561afc60c4195852e054a06dc5a3001101864a386a30d4a149c30a87570eba02743b181bb12fe042c00186d1058a063c0af81910d3a019c322846b031a1bac04782d70e2a062c26b84150ad2018406d80f1034606945ef819502ba2a4c2d681990d52225a0d2c1670dee11620d1c6d1034601d4b6696e6834747fc916928f2542471c4d99250832b149c30a875700061b448c5809d037625fc352875d0322251c162818f0d46042c0ca80618a4e18543ae87570d4a014c22789db082a040429a991500c22684435419592fe149c04e81bb0956285c03e93430ad206540258f73205640e43ef9024832b02740dd897f0216149c30a883513b6056c13498f7057506462938067013a01dca1d813f089e2d520aec6571865048e293809d037625fc00684b11b3a2b3204dca5b16d900d60028ef900060274235818d0da219a40ae81910d4a048c01a80fd322a026c22797348323083413e95bd0959048e00180051df2057433486d1013a06547f98123049606448dd41958006001477c815d0cd21b4404e8195200a48bc12581912395065635280030cd21b44002809d08d606343ab875d2316064418c8bdf028a535422781990cf2065490841999f5a400c01c85af1fb10656122824b0cf24684a6a91b48323000c04d9564806b40ec8108f73206a40acade8251205e40dc01a875d0b5e40e20c7c66329d1046e2fb811a82ff57ec067818080ff1a6403f85f7268504b660d8b61025a2ff20b9c1bd0312060204fcaf502e60d4200dc5cb0b8e15f42bf835a8027004c00d809e82d305a4258800882eb146c0044173832206640ca8f7a82cb132c903412f8f3e0052062c1bd018a02ac0a196d71bf206341dd8c73189e13dc63640c58376057c0de8119018a1494a06946d18e605ccb4683cd01b624042f381010fd258aa062c1c50376057c0de810b018a17e460687990c8a5a9412a80090b6e174c0ba818b315a5bec6358c6d04ce31ba062c1bb037a04bc00480c50f3e01a46ce86192b420be2097c947018b0f3400a820318e5017e284893c80bb0dec3d089bf0ad2017c03d94190006500c55785b5018a017407c8188818b031406c837102b9017602e856902c60594097818f218504be0b1805d02ca15a4097802f0f4205fc004859d216e061454c8aaf059e017c1fd96ed0b8a01eca0c81a30eba3a0c18c41a38012156400497af270a137c4ac417f8f4205940d1817f0a461e842b48185155e017c2e0807b09da5354a0c841103121be425291712272067c84941a38a4615a485a818500be535421c915682cb15a41ac90c3217a1d8c85b90b90b3a1be400485232169031606280d880bb058c36b94410ad204bc02e90c306b206140b2807b283254344aa4165859e0d4c51583f90c7610bc28e8131084901762b48163025e00bc3d0816500ba1ba4349805f030a016c85790ad064e18140d3862082cb00bc2b482db0ebe0dec1ac8763216e42fc80590b90b3a165c39b87070c961c7c47288d911a64dc445e84371dba42c40b280031c7101762b48163025e058c2b487a10f1a01740bfc9bf0caa42ba02ec185145601eca0c81830382044c358817f011e1c8c02e417fb006573a097c17f0dae1a3ca20812f0f161e82097ce9121863a4c1ac8185063a0d3439d82cf085e147443b83e3025e103a0bfc17f06b20c743d0818fa28645ec0cf81a1213a393c7d1417fa18642f43ab8759216e42e485781a10df23e0407f90b482cb1c4c855414f88a60022090c18d0241039671c9918810b021400440df8826573a006c4af001a0022054c0e3204e131c814404391c2002201dc42d0013002401d85a1008634ec0548d37057a00ec00480a91a6e16840218d3b0bf21e6439e83b501be1d042db96a481bf002401d85a1008634ec60681a31a6a053c0dc8739166902a6004803b008634ec2d08c0d034600ec00490430fea4b34054814f03720f3426183e92ce21c5c35f816f325a046443687fd0ad2179c289966b034a10ac2b18d348153002401d8d330b4217acb878043829e06e42f383cd00760024527968d25821b7c48080e501be510452d86c10b9d00ee0e1879f007602a402182c318a1010e02181c3029e06e470696e319e100ee01d8043029e1b6c0dc403b8076053c0dc81811256070c16081b71622063c5a240a982ca00ec1c2868901522d120b2c1c3042600ec0c08781070a02a60e182c1281a03fc37888db01a1010e3f392c30152070c3f392c3008615a40b2404382fe1f9c96181d900864ed40d1404383861e7c1bf87450eda1da432f80432a060a6a021c74514ba070c3cf817f0fce4b0c67b982102be18e402141d983861e7c01d8cf5079e0e14b1b8c272a3e07820bfc7e72586070c0bf80a902ca0b049d98cbe82cb410c57881a3181a05920bfc1c30f3e05fc0d1803b03b20604c5e87e683b3652c0e1417f83860b6c1bf87450eda1da432f96b504fd03064b5876c815300ec16093b31621010e2fb837f0e8a162cb9688990b96076201dc17f071200ec05487688077000c06081c3008650341c485252c16197c353868d01fe0b04199803a81830b040e1817f0182652446d97448183) (q (ReplayFast.packedGroup 6 0x153a05ec1390147007c001805d0cd2177c1e580c280bb0014001805d0d82028c06a840f2dd6241c3fd890510461b8405e858d0a9e064c10b82190b2614ec4b340d5800602f402e86c102e2163202ec0bd0146000c02e8073003e177c3be88ef257203542c696eb02e2103a06ac0a300ba000c039801f0bbe030e084877c817b028c02e800301861b0405e40c38ca204c405540bd81460f8400f85df1bbd028e001805d00e6007c2ef80a307c63c64c948651025202aa051c1390862007c02e800300e6163429f92f711f21ef402f88f7119600f436085df000a024c05181cb02322a3a051c4f1000a02bc56780eb15122a3a049c1d101130774382405f8a7e5f342d8405d803a001201ec54f0a92181c26d401f800a000c00f802100ba0f3c1c28139007a1ca44c6805f059e1d142408c2480bf0014723813907da0b04001976b011201cc02f408989f2167c30186812f4501ce1e683cb0155017eb758901120a15ac41182a1017a02aa02ec01f000a000c02e80051c8e0084001815104b2046402f858d069214fa02fc095021d017602e80210bb613bc2eb85ef01120f941b88405108e4b0c95c93b5261a60842ee872f02be0decab9955d0bb10176010838700be26340d985db0af217742eb807309fd007e02e801f000a000c0448093131a176c2ee84ef03f60d94aa2804c8127017400f86550cda061405181b10caa054c00280031c8e1ca4a9380d5215e430c2788763113e42e401581dd01261252051c54901b215da02ec0050d1204e40028385079e007c00183ed007a391c394898d014607dc18a82c700ba103c061851c80bb19b448f401f800a000c02e82c102720e4401e8e47003d00f62bc85d70796628c09585f1265e00f200fc3cf059e0dec394898d083a0c5400f81f70e7e028e05180ab0a3a206455640a39252194405e840e80bb0014167837b0006054c0d783f9014616342ed85cd0a7e4bdc4c688ef0b6257fc02e8511085d028e1bd81fb131a028c1f181f483f715e430384fe83eb0f0420488490fd21ca41bd97c502320c6471c85628147166c05184da835f00140018e4705ca176c27785ef01120dc40d741b18bde06be2ed87f30c6d03663f9855c81ab060406a80d8823f0fe41b940fb871202ee04e80bb0362047c07f806701f6012205dc1f503e602ec0d781b12a0a1d842b183870eb63a7c0828d4517661c4467541f583e60274a8381e983d2456c8b88155229507ce0d7811f013a03fc0f341f1829e45620f4c1e9034a07648a241e9a2b206548a44049809211242f49876825b04b45fe8c0b0836306a0f3c5f700ce13ac2a541d58b7207520f2c9db093503ee08f85250c2a5a3c2df8097013a17ac0d8875f0ac203e407ac0f5019902ee08f8011836217b4206839b28b203ec05d80670021078e911920b02aa484a0f0c46b0b4d0236235808c8013122400441dd8d3e00220edc48b00110766243800883a3145c00441c5890600220e1c59d001107062ca8008837311fc00441a788fa00220d2c47b0011068e23b8008833311cc004419588e200220aac46f0011052623680088283124c00440ef891a002206ec3c31475033629284428107178c25440738bce09d2032c00f087d01162f69459008a23aa02dcc871ae24de46a240478cc21192010c0470041013604483e31026016a01ec5df0bce13fa010c005009a0dec1c38047004200f4bed83e307820d7420380653252000c42392c301de190a032c3c10bbe0f742f781610bb9016e9de86690f5e17c201ec047009a0e1c010837b007a166c310800302c23974055403d804201341e083e306ba101c42381eb02510086023804d14ba00f4010853e807b01341c3804714ba16c41bd860502c20fa42a4835d037e5f6c2ed803d2a6e04646cb9699276a168c04187f90012208c02d83fd08621bd4371819280b7148c02685390bf61cf43b897170f2e527c3b186b30962601c21e403d94ba011c2d2805b008e29741fe803c80b7011c52e804d06f60e1c2fd873d0f2e1b5c03280dd1c96016a032c3d703a2033402dc0891aed01360a48141008e019402d804d07c60f042048849259a0552026c0730099055642392c310920f041f1815503d64bdc0ed404d87c654dc026414980b615420a0c0470bf6297439e814109ea5314001800903321b5c2c680890a2e176c36085df25a105060238a5d00b6050429f95370079050652e804700ca16c402d8003038a163406c86c104b224ec09285da81870f3449b92f680cb297402d85f502a5016e0238a5d0232019427a805b02820524061962902ab557422240c3828210c429f80e711e2065202dc04700ca297427a811900b61b94023806514ba13d42fd833902a9016e023806514ba01cc27a814900b605542d8860502c2039c06187f9104620040cac0030b190556aae805a809b0604311804d06ce187a032c155298a0abc0aa8047000617ec17994c50dce1c9c29c822b0e7a29740cc83fd0f0228ac3238297001215a415482b500ca05043b58661032a008c17540658caa412c734802f223644fc18681e90d060194383877f0e6a239c40782290d722594bc0913a80b7016c31e4199a70a517c299895e832b159c213415594ba054a023ca050f321cf4b0e811b0c8a4be444c402186f60e1c52e80210b62181402381950861011e52e81c50006) (ReplayFast.packedGroup 6 0x5d4054803b206649748f68361016202cc8f440a5830200e40028153000606ec0b980c90216062c4ed807d00f6040429380e70f3203b4094812b008e52c4ab280a5014e63dc5a0412b8ed6104c22581e8825305cc3ae8d9d03d103b61dd81432bee0e641ce82bb2c2e4c5c98c97371185039e00281810376032401c815302e6042c4ed81010a4e05cc0348d9d01cd029600186d10072029400a820917be01268c580ed1839001e00381ef00910106885991d00823f4a093c005086603cc07c809d012e126c06981e6821f0acc17a874104761baa071c1bb02e605a408588628153038c0b280a8821305f405540158072000c00a403ba066490c01d8aa881cf45548bd80091f45037606e80e7229605248ad40e7838a068c8a240c18b6a16dc06040e58132074206ed157228e06548b440d981aa00140c0852528ae060206ac0d5167e167c06c8b092cb22b8c4a4822c81b3035459f83e301b2181c57140d981aa2cfc57c81810b3e033c1dd9513164e046436081cf10924ccc414854c81ab06042cf85250c2a1e7c2cf40c38c02107c2b8856d21cd02e605c80c30ae215d483540c39b66410205ed35506f902e683690710ade411205ac7992d623082044d92f31de295a041c6df18410146c8a8100807300143cf96e3000a251c02882c1000600e405a86e10de202f428680f701120774bbb4039800a136436b82c1181a17e41fb98350d12008404189470f3e014400180b92a96083c76086d1007208140b34039804e00e45fd40b580061b44002894700a20b0403a80b50de2074494080f71be102d63718050810700144a3879f00a20b04001831f010617dc01096b5281a5dac30980ff01ee1b4437880b500ea284a05ac6e10112077410c91f923e23ef49cb800923c1022637086d102ce37c2041c005128e014437181d101ce020c0ee8219053e209440f87fb10e6231cc558a910dfe1b04001800504263202041c05101ce00144a381d107ce000c044899f03be020c5f18eb917d1022602880e7000600145f283cb0d821f045318c39036e30ba041c1c10a5a05bc0a786cd315500e60e880e700722f6c63181dd029e1bfc467850a8073039c1f6825707860a84b088821104a12dc25c93330ad61eac43996a901ba09e416682cb0a1600e4609820108a90146002879f0582000c02885f70042184c368871b0de24a8c36f805100420b04002879f0bee184ca0680030c9203f4368871b0de24a8c11396b5128e2fe46688c4d17260774b6c80b51942020c81b4051800a251c160805117ea077404481b719aa37fc0e8977681130b040288bf5000a251c0448b17010a000c62486c10da2331c0ba80c3171e0f4cafb96f501f203f43788dff1fd9030e05a901b01f23e6a044c003058201446248005128e1e7ca06838901fa03fc29282ed2bf606f46638717053a2e3a028c005128e1e7c160800300a250341c480ff0a4a0bb40de81bb0da21c6c6ce95f5029e499c7f180092475014600289470582000c0288afb030205fc53986c1036e2b5458d85e70dbe07449684051800a251c3cf82c10386022406180d500a22fcc5fc96211af2255a028c005128e021402840d5836e3034b7a8eb9198a32a45c68c9b0bc6341a028c005128e077406a879f0582000c06c8cd1194207e430a805101fe3ea206cc005128e077406a86c10f3e0b0400186f10dbe4a8c750929e81ab00143cf82c10006311c75c8615189a1434bd540c3858200144f789470386030c6508c0d2dea324c39c8b828187058c05b4089800a251c3cf82c100060f3c2ff83850d12020c0c284190746022439480d501862fe44468bea81ab2fcc0ee816321f9030e00286890f3e17fc1608003018631344468c3e818700144a3808503ba020c00186c1017a03fc29286d11ff102260448766817b503400240a3879607e41b781270e3a0bdc1194089882653e2041c2c1000a0a4cb0983cf00061a743cf8947070a1a2420c8ea1074612040728615304603fc0b995c30e362f7c32b8bf8809b17dc2f486110a6664bc2af866b0ebe1d440b98e730099017e7c89137032e42ba02ece392a560ab4416404d88964b8c4b78172807b1b0c0e440358a1a149c044401f91665cd2002c01f0bbe0014496800500ba007c00185910bbe1e0a002c05d00060014328858d0b22030c09c4005800601743348005006a007c2ef83cb0efa23dc40d803d05ca013414b96a902ae04ac1c8842916961472026c005006a00f4172800300ba19a400f85df07961df447b8871027216940ab8082807b000c02e8669003e177c1e5877d11f21ef447b881b0da23a040028035059e028c09c843100be0fe41eb947b06f608d426a403580ba000c33480d5017a007c29e8005007a16942a485df07961df447b88cb009a0d7432a80d9006a05d404440d98caa0d743028021036610bcb59853e809b007c05e800300ba19a4368803d0bbe03541e5877d11de4ae430285a50a7a01340c0816101b20084b58842e81b329fc0c290f2807b02f4001805d01aa007c01e8004809b017400186d10cd2007c29e8005070e48bc3d08021006a637401d9208807b0ef429e8607009a195401e83650c3e0364310403d807a12f406cd6e11df202bc0ba803b09a5035605e805d003e14f4001858d0b26153c1b2804c817b000c02e8139017a19442c880c3843a)))) (q (q (ReplayFast.packedGroup 6 0x61240f6802302022d340b9801113b6014cb9a402381e60c3a008c003000a1854368838107f21d5c0f68101169a05cc03c89db020a051c008401b8032001401c80030a4e03fc07b820902a60fe46068b4d070200c4b0b81bb30920aecbc483db002a0004740803e8033001401c80030bda145401180190d3a006cafb945900760e6c1cc83b9073a04fc1c081530da25a6c14b89db005637e45a681010142022c29393830b8e075425f86ed29620824014875d05760b5c00a821f02ce01d410b8231011e0dac1f1864703c61014423884d257207ac40887870f0a094c35587070cf60b840fc82610f1d006e011863e8033008c00285150032149c0b4800d0c7e006a020d0cb1f12090486c401b80ee0404a2c94cd027e22da00cc0050bda06fc01c86ed02d2010c07e80f726ae57dc0a9839b07320e741d082bb112653d400c85f7003641e2011c00501e603e407f8097012257dc01d843300560e74056401f800e060400f809101fe03e407980050006019c219802304de2a24070402386f20b3c056849b074a0e74c0a81ab2fa9007e0c0800706f200141dd81bb02e64b940af817b02ee008c02094d5028a000c00686d10092007c014404182e6057c00180050a4e57d436880490051008e1bc8005037605ec97280390046149cc6e95f50086082408f815280470de40b9814525ca00e4011800d02a60fe49c081ff0411008e1bc81bb02ee05cc0a2817b25ca000c0119735014e113a011c00300a1004600a8028800f001c002818100460eec020852701fa03dc00294592bee0e741dc839900061b44b8a87a9002217b41ae803902a637e402c87632c3a649c023802880b3000c3688061008601a400a807526ae0f7c15d86d7260501060c08005000e008c00883bb0bda0d7401c8003287a1854033860f0bf2074c05487630ebe1d640a986d102d20034a1d82970892113c03f86470c524d0c02c8041008f01a410f807513ae1ec2020d18b004e45f433a977d1176230496f87c9045202347dd4023800e06040208023000a149ca1e85d30c2a019c2fb891d013a0d7401c80030da2026c02383870ec612c471c8027025a0f8c377404d8072054a011c041000e00140c080390176013405282090ec6008c08d40a5800a013401080a4809b17dc02696b50a6606b44c840a5807202ec00186d106ba02940308015021214ac03a40a5807202ec00186d11c721ea42248447036a003c314938d26be015454a816681370014a1e85d306ba000c00a81090782102c423884925861fa40f981c680ab02cc02a81a503723fca02acfe30282499a023c5f711ca01547194041800e060405280050162026c30e842b00061b4407f850d00720e1c385899b002a011c05980bd0f32077402084b5183102f606080291b3a02f2060c1b50192061a05eceb90eca26c42098464808f1d8c3b0804713624e5a04dc00301621b4401c80ff070e1c2c00a80610ec6649c04d40b39ff24a2c0d3926a80a3118c5ff80508163001430a80fb01521d8c0b4800d0942112a052c007000a06040018527013a02c431480b3014a12aa059c0b10c520014293809d00061984052800c816300e40028527013a1854054800304220e1c3b186d10e1612bc00a88e5004e2d8460c884517b902a606488df0ec605a2053c629014b4d0ca66805081373e8c8aa819922c901a635f86c118c101860308ff31fb207647fc406180c249240a0924e80c3076c004928a80531ea40144049802a00b61e096e8805300a47f18ff302aa3f62014c0292492069c91d4029801206649334007800a060401c800302a6001c01086d1005200b4293809d1da625fc091943d086605e40cd869d031e174c030826b0d6a1b5c15a8101015e0ccc0b3815d00d20f8c1e0809a805b00a400285f70072054c016943f0c2a019c09380490eae008c2c3409b894e026a034c039000630840398a5a809305cc3d48168805b00142fb803902a603fc0dd817302f200b410582ab11ca02f415280550c6a18a454f868d0ed617242e582ff0e5900b600280ff005a587403480c10ea60122016c0ff037605e40b980f701fa000c01c815300924da43ab818f294e126c069802d066603fc00186d10072054c14b81671f3644ec8939173100a4572024c0ff00061b44bd881671f3645f40a091728083059c0208c1916ca181c5f040418aca4ea436f8b6c805300142fb803902a65c9c03b883f0a4e03fc07e80f7037605ccafb8179027e0e641ce802b03ca171c25f8055021e0aea003c181000a000c00380fd01f21854a3681bb02e614842f683bb03a6050c271807d00f600343ab875d00521a940c8402981f203f400195bf0052059c0e884588053003434e80030da22f7c8c5815d02ea3fac93b925d00823ba2003c181000a00e40a980a501e603fc04e809100ce10cc24d826f000e541c01d80291c5a037201dc13328b100a6001800501fe51b4024809d0122019c01c815301e610cc24d80070c2a541c014952f0076029c18c875d01b900ee001804901fe03cc01c801500750126aa695eb01be57a201dc6d120be00ec18c875d0ea208dc024403b82d65e5447788f72572232c2a18093183a306460d8a6b17f900a604e95070072054c079800501fe10cc24d826f02060244033800700061b4414b8119064604dc550810520be00540b5814b0052) (q (ReplayFast.packedGroup 6 0x42dc01790ad00463e044718307215d00ee0c48359022d00d60c693432c5a01f400b4031800a1494000818d0d2a18543ac81892c5a4d0a016c0050032007429285690002063430a802d15320d649dd818901e603e44bd8e8906321d440178031211a04748ac40318ada1552016c0050a4a00040b1802d001a03cc85990b509f640f2016c0050a4a00a68db8e9e804f00142928615000203c407c800d236e1d8c06180b909f60452011c56929aa058c0c68023013e3e94b16815326860e5c016991a8047058c1bd802d3236010401386fb0101007e00285f90f32184c2b48001031a0014606818502c6000c368801f002a42ea00fc00300321b440118569000206340028c0d030a003c0b1801f2175008e00285ed292e03f4441401fb21a1fd43f481092f9e00da00cc04d000206a40b185690032007c01180290023003c000818d00061b4439080111b5e033c4e5809926b203cc1cc839d029a560415d4029800a15a40009173231a42ec0e18527005203e47279458805345cc0c68cab1f3604ec0d08cdb22761d8c2574023800a1adc00a80cf12f5004600280030da21c8429280cf0132004200fc019000600e400f943519d22ff42ef80010b2e00e40018c4f0d8200142f681630efa23dc4658035110602dc677401f800a00642f6800303a600e400081630ad206340118c6d1836007c0fc80290a4a5b8c6d789cb110620346a494191d4643146888759020e535474d40298072000c63686c1000a1b4403191cb11de1e6495c8070804727bc0004019800600e40008073004600a400c80ab172a2d840518bb0803300e4000812102c60014c9697c507e20fa43f58019110208cc6a48c0d1a2100a6c8687f30fea0dc41b687e916ba38046014023800600040398023321a1fcc3fa837106da4b345ae92f717b1008e0078003007200040b1802305fa0002011c019184231cc5db836f03f2179c03586d2803f33a41b78c1a8033000401c8003000a2e546278cef079230340078cd919d24ed4a3e97cc802353dc230800c801f3ae4002400780060262000c007000a0004007994901aa00441f28525019e370400183bb019a38ac39086b70c6217dc6d783b91396609cb4f86df120224240e88755259a214404c869d080a20349a1800d01e6417c1268ae91cbe2bca008c005001e000401c8525019e370400386b7329203541dd8003163e0fc436f84f711fa039459c400f800e0004002800f000e00e400c8ad90bce000c57e801109e62c7a00cd695000e0362008c005000214942f5860f0022001c01c800300321b0457e4019800e00142fc969501a900460028001329200e40a980070006004456c83c101560014000852501aa2b642f585b32e0e1b7c0e88a590eaa296ca1e83970d3a177c9fe843b15b90046003979511de4ae4008968d01a9004600299490001003eca480d4800f001400085250006652430a8433000e0eec0088019001e02bc07880bf009a01741c381bb037a057c08c8a8900fa01ec006869d0eba54ccc7b82bb0dae008cb738901120a1fa4465801f0dfa000c36080aa804700e4199802d1841007e1e685e70395006e1e096de801f004400c8039001d00660028525086617ac07c809d012e021a008c0031319003e0a980050a4a040427880eb045d001e00280010bd61494a1e8039000e02740328153001e272c067813313b62b3a007c007013a001429286150bd650f4008843b000a001cb4785c30b8a02742f58525287a019401c8153000618541ed800f159e0044a07810508660854ca480190752006c3b182990379006e0828039013a000c00694d50b0601f49cd818b021625fc1ae812d0102009c37b86c10df631bc62e8c7323f24a741958bd0803306ec0da835d0ec60e04c56800d11ca04b4a988081004e1bdc4b1401189565cd4258807d0ec606ea007c2a70562276c1db8807022206d2003c00f0022001429284330c2a17ac01c8153041213c43b181bb037a001c1d4862500a613b2003c00f0022001429286150ec606ec0de810b0bd650f402b81050072000c062875d3292585c0a9843300ba062c075807b315a040450b84e90d822f7c0034011800a149430a803901e603e407d80970122054c07a84170eae1d74312806f03de0222007c0050bd61494a1e8057020a1854b4785c50b86019c01c8003001e03cc07c8cf301f6025c048905f02a6370407a84170d6e09bc03781ef01ae044452b814b0e2e0f6c4cd877926ca23bc95c80b503a22582007c0050bd61494a1e8057020a652401c800302d2003471593572bea2ffc0dd810106ba13a4007815300361b046378c5d189e275c639400f801a53d49ab8027000f020c8c34001807200140c08007003e006400880010a4e03fc07b8153169a0414007801500464d5c00d40238086532c02a401bac6a53d4afa930a801f003c231804300a60e040b94001800a10cc00880190072000c1c0815307b60fe400d800101e603a4075832f01c500061fc810109360274137800103ad006e002800301e203e4c8a80e3001a06ec0b981ef0daa160c03f912080230064002803900061a74afe801b0c2a054c1fc801101e203e460683810eae2d34c2481bb02e607b41ed86d1020a012c0ad80150daa3a042e1803f05760ccc36b87551841004601c801b02a600641fc8005086618541c087572a7a) (ReplayFast.packedGroup 5 0x742e186150012002c1f181bf0002063435783c10816211c9618dd50202031c1ee815f00be005c3ac838b02b20734086816c803b001429380f301f257dc1cc839d094601fc21184fd1c810066002800b0072000c00485ed2d4a016c000801301f2525c35783c1002b61e400e8c8e802745d40c6813501a23e7454c8359033a504c84b400d800a002c01c8003001217b4b52805b0002036c0068f97010a2f949bc8c388013000c00280130012174c2f585ed0bd2182c3688015000a17a42f685eb0ba6000401c800322d60064039877d11f21ef42898c6b135e2eba00cc5d314f9005600080030212005400c801e801300142fb860f01fe149c001968f0da2004c010802300560022011c0ff000a149c00186d1025e00268b98f9b028200240d3917d229a0fac8ae401d8bbe163a009c0050bee004c3098005003a185200fc003006e29f200ec0030da20004002852722f6036c01b918c8033049404a4013ad6a0012006c001031a001407c80130089002e016800d0006002c36891730032000c00586d10002058c2b490bb06b2393c89d819f212900360008023000a0074293800b003e006401c8003005a1b4416d81630ad23a040068f8b1cae06840ce90e121060dec183830b06060bec0a990cd21fe4d9414b865921b600cc1208301323500360c68a9906b2003403e8cdb2832044c01381692a7e0c6452b95bc804f125cb9a400d831a0614167835915321b44255800d0cc2559422781530e520fe418c941900f60d4c3ab980b245d008e002801d0a4e000c00c800b003e00040b18569031a009c0118a9906b200a4255800d0cc2559422787290632644408040298ad200640008163003e002c002801d0a4e00a4011402d8016007c001801500575a5403a402380061b44876802321e5009e0008027216e00a60c6835900fa50640c44027800a149c30a8001031a000c255800d0cc2013cab2875d0ec6113c18c8e47027a42dcc8a8182804701d437b9440803b15a400081630016070c18881f08017000400580190e52007421d81c304e6058c2b4818d004653cc85b40238016001400c8729003a10ec2f585690006008c4bd872108c214940338df300020634080800d322200a2011c0010016001400c8729003a10ec0e182730a4a058c2b4818d01f20cd40118027001a06141ac807b0cfa46dc6c640238002063466d90b6803b00142928a168017001400c801d0a4a00042b4800b004600b401a868b02d1008e005800501f20332005c02d000a00042b48019003a002c01a868b00061c8431494d50062149400f82db02c6063401c806712f6032c05f844d08be00ac462803b1a36))) (q (ReplayFast.packedGroup 4 0x102c42483e3108e000c00683c10a7a002c36886c1227646348b987590ec61d7c0f5802f22fa46243838da304b6005433a864b0c4e22540f0401581de05048b580ff1f35004eca48004800f002c0048039001a001c0078d4c800f002c01c8009000631bcb468905119624049668c1d001a5a8c36092f71a7e024c5d980cf000d0036004800b000200e40018005001a004c6378d45176600943f392c3002a30349da8d12802b002c00980090072000c000800d18de35145d980250fce4ae4b468d4c802700040058009001a000c00280130bf21e64606861307c6005400b86231789005e004800b07c60004504837106ce304a00acc87179634a46b283670079004e00580090072000c02d83e30006003400083c1081221243f497cd0156177cc94400d800a17b4b5281bf0012002c00080390006016c0068c6f1a9a388436f8cb7183a005400982b3055e0aa400b8f0f061a0c1200bc0050bda000c0e98304802b00142f696a5001200e40058d4d01f2525c27b8cea801b00140058039000600242f696a500b6000400b80f9292e1abc1e0800d0dae005200bc0030016002400285ed2d4a00e40a983e30002005c35781d30782003436b82af30f20c1461c40178602006c0af806d00be0dec63185b31a5d0036002800d0a4e18c401c81530032) (q (ReplayFast.packedGroup 2 0xdc400180050012002c3038b6880070034007800b0006002400280ab000e5d7c6474005800e00240058003078200141f186231902004c4044005800e0034723800900160004357800d1c8e001c004800b081621249668005277a33ec00985b31a1100160028015019e25ec004800d007200440a94015800e) (ReplayFast.packedGroup 0 0xd001e002c0048005000e000400185b30c0e2f4a000c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39122 : (runProg 6 (evenMask 217) (s39122,get4 s39122 0) p39122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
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
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h56 h62 h64 h72 h79 h80 h84 h88 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s39122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z6874,(R u1 Z3 1)⟩,⟨Z901,Z4420,(R Z7626 u64 64),Z901⟩,⟨Z1606,(R Z5343 u84 84),Z1606,Z1606⟩,⟨(R (R Z2457 u16 16) u47 47),Z6154,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z139,Z3710,(R Z7181 u108 108),Z139⟩,⟨(R u88 Z1122 88),Z4565,Z7808,(R u88 Z1122 88)⟩,⟨Z1829,Z5475,Z1829,Z1829⟩,⟨(R u49 Z2589 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3882,(R Z7391 u64 64),(R (R u72 Z401 72) u80 80)⟩,⟨Z1344,Z4957,Z1344,Z1344⟩,⟨(R u39 Z1990 39),Z5632,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6546,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4165,(R (R Z7476 u16 16) u80 80),(R Z559 u79 79)⟩,⟨(R u124 Z1449 124),Z5101,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2232,Z5966,Z2232,Z2232⟩,⟨Z3211,(R (R Z6764 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3538,Z6954,(R u65 Z28 65)⟩,⟨Z953,Z4451,(R Z7713 u108 108),Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5372 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z6198,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z194,Z3739,(R Z7265 u108 108),Z194⟩,⟨(R Z1172 u24 24),Z4603,Z7843,(R Z1172 u24 24)⟩,⟨Z1856,Z5520,Z1856,Z1856⟩,⟨(R Z2652 u60 60),Z6366,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z470,Z4075,(R (R Z7415 u16 16) u80 80),Z470⟩,⟨Z1362,Z4982,Z1362,Z1362⟩,⟨Z2067,Z5671,Z2067,Z2067⟩,⟨(R u124 Z2975 124),Z6588,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z585,(R Z4263 u84 84),Z7496,Z585⟩,⟨(R u93 Z1488 93),Z5126,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2255,(R Z6002 u108 108),Z2255,Z2255⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z6791 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,Z7059,(R u1 Z45 1)⟩,⟨Z992,Z4492,Z7742,Z992⟩,⟨Z1753,Z5420,Z1753,Z1753⟩,⟨(R u113 Z2518 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z281,Z3799,(R (R Z7305 u16 16) u80 80),Z281⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4676,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R Z1920 u103 103),Z5546,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6416,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z497,Z4100,(R (R Z7442 u16 16) u80 80),Z497⟩,⟨Z1394,Z5014,Z1394,Z1394⟩,⟨Z2145,Z5720,Z2145,Z2145⟩,⟨(R u124 Z3033 124),(R Z6632 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4310 u84 84),Z7552,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5156,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2319 109),Z6040,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3341,(R Z6817 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,Z7091,(R u1 Z92 1)⟩,⟨Z1065,Z4528,Z7774,Z1065⟩,⟨(R Z1812 u103 103),Z5445,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2551 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3854,Z7348,(R u39 Z316 39)⟩,⟨Z1316,Z4916,Z1316,Z1316⟩,⟨Z1961,Z5593,Z1961,Z1961⟩,⟨(R u56 Z2796 56),Z6502,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u15 Z518 15),Z4140,(R (R Z7458 u16 16) u80 80),(R u15 Z518 15)⟩,⟨Z1415,(R Z5077 u84 84),Z1415,Z1415⟩,⟨(R Z2185 u108 108),Z5778,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3093 124),Z6692,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4349,Z7593,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1555 29),(R Z5318 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),Z6094,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3432,Z6850,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R Z6882 u64 64),(R u1 Z15 1)⟩,⟨Z908,Z4426,Z7692,Z908⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5351 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2469,(R Z6166 u64 64),Z2469,Z2469⟩⟩,⟨⟨(R Z164 u8 8),Z3719,(R (R Z7191 u16 16) u80 80),(R Z164 u8 8)⟩,⟨(R u88 Z1133 88),Z4571,(R Z7816 u64 64),(R u88 Z1133 88)⟩,⟨Z1833,Z5489,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3886,(R (R Z7402 u16 16) u80 80),(R Z429 u13 13)⟩,⟨Z1348,Z4965,Z1348,Z1348⟩,⟨(R (R u39 Z2001 39) u47 47),Z5642,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u49 Z2901 49),Z6556,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z563 u79 79),Z4170,(R (R Z7480 u16 16) u80 80),(R Z563 u79 79)⟩,⟨(R u124 Z1458 124),Z5105,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2237 u108 108),Z5974,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6773,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z6984,(R u65 Z32 65)⟩,⟨Z959,Z4467,Z7718,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5377 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6208 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3759,(R Z7291 u64 64),(R u1 Z206 1)⟩,⟨(R u88 Z1178 88),Z4620,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1865 u108 108),Z5525,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2681,Z6378,Z2681,Z2681⟩⟩,⟨⟨Z476,Z4080,(R (R Z7419 u16 16) u80 80),Z476⟩,⟨Z1370,Z4991,Z1370,Z1370⟩,⟨(R (R Z2077 u103 103) u120 120),Z5687,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2988 124),(R Z6598 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4270 u84 84),Z7516,(R Z591 u16 16)⟩,⟨(R u93 Z1492 93),Z5133,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2265 u60 60),Z6012,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3320,(R Z6799 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R (R Z7069 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z999,Z4510,(R Z7749 u108 108),Z999⟩,⟨Z1760,Z5425,Z1760,Z1760⟩,⟨(R u49 Z2523 49),Z6256,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3827,(R Z7313 u108 108),(R u72 Z285 72)⟩,⟨(R u29 Z1255 29),Z4692,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1937,Z5554,Z1937,Z1937⟩,⟨Z2779,Z6426,Z2779,Z2779⟩⟩,⟨⟨Z501,Z4117,(R (R (R Z7446 u16 16) u80 80) u108 108),Z501⟩,⟨Z1401,Z5023,Z1401,Z1401⟩,⟨Z2152,Z5737,Z2152,Z2152⟩,⟨Z3042,(R Z6642 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4319,Z7558,(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),Z5164,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2323 109),Z6060,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,Z6833,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R Z7136 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z4534,(R (R Z7781 u64 64) u108 108),(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),Z5454,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3861,(R Z7363 u108 108),(R u72 Z329 72)⟩,⟨Z1322,(R Z4939 u84 84),Z1322,Z1322⟩,⟨Z1969,Z5601,Z1969,Z1969⟩,⟨Z2831,Z6510,Z2831,Z2831⟩⟩,⟨⟨(R u15 Z525 15),Z4145,(R (R Z7462 u16 16) u80 80),(R u15 Z525 15)⟩,⟨Z1421,(R Z5082 u84 84),Z1421,Z1421⟩,⟨Z2189,Z5801,Z2189,Z2189⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6704,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4366,(R Z7604 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5326 u84 84),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2356 109),Z6114,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3452,Z6857,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R (R Z6935 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z932 u84 84),Z4432,Z7700,(R Z932 u84 84)⟩,⟨(R u88 Z1641 88),(R Z5356 u84 84),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6178,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z172 72),Z3726,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u72 Z172 72)⟩,⟨(R u88 Z1137 88),Z4587,(R Z7824 u108 108),(R u88 Z1137 88)⟩,⟨Z1837,Z5502,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4058 u84 84),(R (R Z7406 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1353,Z4969,Z1353,Z1353⟩,⟨(R u39 Z2032 39),Z5656,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2933 113),Z6564,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z568,Z4187,(R (R Z7484 u16 16) u80 80),Z568⟩,⟨(R u29 Z1473 29),Z5110,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z5986,Z2241,Z2241⟩,⟨Z3259,(R (R Z6782 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R Z7009 u108 108),(R u1 Z37 1)⟩,⟨Z980,Z4475,Z7728,Z980⟩,⟨Z1730,(R Z5385 u84 84),Z1730,Z1730⟩,⟨(R u113 Z2510 113),Z6218,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z256,Z3764,(R (R Z7297 u16 16) u80 80),Z256⟩,⟨(R u88 Z1182 88),Z4652,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1870 u108 108),Z5532,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2719 113),Z6392,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z483,Z4086,(R (R Z7434 u16 16) u80 80),Z483⟩,⟨Z1381,Z4996,Z1381,Z1381⟩,⟨(R u45 Z2090 45),Z5701,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3012,Z6608,Z3012,Z3012⟩⟩,⟨⟨Z605,(R Z4277 u84 84),(R Z7530 u64 64),Z605⟩,⟨(R u93 Z1496 93),Z5141,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z6020,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3326,(R Z6805 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R (R Z7074 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1009,Z4514,Z7759,Z1009⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R Z6268 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3842,(R Z7319 u64 64),(R u72 Z289 72)⟩,⟨(R u93 Z1286 93),(R Z4905 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1946,Z5571,Z1946,Z1946⟩,⟨(R (R Z2784 u120 120) u126 126),Z6436,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z505,(R Z4128 u84 84),(R (R Z7450 u16 16) u80 80),Z505⟩,⟨Z1407,Z5037,Z1407,Z1407⟩,⟨Z2159,Z5754,Z2159,Z2159⟩,⟨(R u124 Z3079 124),Z6658,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4326,(R Z7566 u64 64),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),Z5178,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2328 109),(R Z6074 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3375,(R Z6838 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R Z7156 u108 108),(R u65 Z117 65)⟩,⟨Z1095,Z4550,(R Z7793 u64 64),Z1095⟩,⟨Z1821,Z5459,Z1821,Z1821⟩,⟨Z2575,(R (R Z6314 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3874,(R Z7377 u108 108),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1329,(R Z4943 u84 84),Z1329,Z1329⟩,⟨Z1974,Z5608,Z1974,Z1974⟩,⟨(R (R Z2837 u103 103) u120 120),Z6520,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z536,Z4151,(R (R (R Z7468 u16 16) u80 80) u108 108),Z536⟩,⟨Z1430,Z5089,Z1430,Z1430⟩,⟨Z2199,Z5842,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4377,(R Z7614 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5331 u84 84),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2362 109),Z6128,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,(R Z6863 u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R (R Z6940 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z941,Z4443,Z7706,Z941⟩,⟨(R Z1655 u80 80),(R Z5364 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z6190,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3733,(R (R Z7199 u16 16) u80 80),(R u72 Z180 72)⟩,⟨Z1160,Z4596,Z7833,Z1160⟩,⟨Z1848,Z5512,Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6358,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z4066,(R (R (R Z7410 u16 16) u64 64) u80 80),Z459⟩,⟨Z1357,Z4974,Z1357,Z1357⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5663,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u62 Z2952 62),Z6578,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z575,(R Z4257 u84 84),(R (R (R Z7488 u16 16) u64 64) u80 80),Z575⟩,⟨(R u93 Z1484 93),Z5118,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2247,Z5994,Z2247,Z2247⟩,⟨(R u124 Z3296 124),(R (R Z6787 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3586,Z7028,(R u1 Z41 1)⟩,⟨(R Z985 u84 84),Z4486,Z7735,(R Z985 u84 84)⟩,⟨Z1737,(R Z5407 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z6226,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3773,(R (R Z7301 u16 16) u80 80),(R Z270 u8 8)⟩,⟨Z1193,Z4671,Z1193,Z1193⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5537,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6408,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z491,Z4095,(R (R Z7438 u16 16) u80 80),Z491⟩,⟨Z1390,Z5005,Z1390,Z1390⟩,⟨(R u109 Z2121 109),Z5712,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3028 124),Z6624,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4292 u84 84),(R Z7538 u64 64),(R Z615 u108 108)⟩,⟨Z1500,Z5148,Z1500,Z1500⟩,⟨(R u109 Z2315 109),(R Z6028 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,Z6812,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3635,(R (R Z7078 u16 16) u80 80),Z88⟩,⟨(R u29 Z1050 29),Z4519,(R Z7769 u108 108),(R u29 Z1050 29)⟩,⟨Z1789,Z5438,Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6278,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z298,Z3848,Z7326,Z298⟩,⟨Z1304,Z4910,Z1304,Z1304⟩,⟨Z1950,Z5587,Z1950,Z1950⟩,⟨(R u56 Z2789 56),Z6494,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z509,Z4134,(R (R (R Z7454 u16 16) u80 80) u108 108),Z509⟩,⟨Z1411,Z5050,Z1411,Z1411⟩,⟨Z2179,Z5768,Z2179,Z2179⟩,⟨(R u124 Z3085 124),Z6668,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z722,Z4341,Z7582,Z722⟩,⟨(R u93 Z1534 93),(R Z5314 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6084,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3417,Z6843,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,Z7167,(R u65 Z127 65)⟩,⟨(R Z1117 u24 24),Z4556,(R Z7801 u108 108),(R Z1117 u24 24)⟩,⟨Z1825,Z5467,Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3878,Z7383,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1335,(R Z4951 u84 84),Z1335,Z1335⟩,⟨(R u39 Z1983 39),Z5618,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2846 56),Z6536,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z547,Z4156,(R (R (R Z7472 u16 16) u80 80) u108 108),Z547⟩,⟨Z1442,Z5093,Z1442,Z1442⟩,⟨(R Z2211 u47 47),Z5958,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6749 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z894,Z4403,Z7619,Z894⟩,⟨(R u93 Z1590 93),(R Z5339 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),(R Z6144 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3464,Z6869,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,Z6875,(R u1 Z9 1)⟩,⟨Z905,Z4422,(R Z7629 u64 64),Z905⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5345 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6156,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z141,Z3715,Z7183,Z141⟩,⟨(R u88 Z1124 88),Z4567,Z7809,(R u88 Z1124 88)⟩,⟨Z1830,Z5476,Z1830,Z1830⟩,⟨(R u49 Z2590 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z406,Z3883,(R (R Z7398 u16 16) u80 80),Z406⟩,⟨Z1345,Z4959,Z1345,Z1345⟩,⟨(R u39 Z1996 39),Z5633,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6548,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z560 u79 79),Z4166,(R (R Z7477 u16 16) u80 80),(R Z560 u79 79)⟩,⟨Z1451,Z5102,Z1451,Z1451⟩,⟨Z2233,Z5968,Z2233,Z2233⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6768,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,(R Z6958 u64 64),(R u65 Z29 65)⟩,⟨Z954,Z4452,(R Z7715 u108 108),Z954⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),Z6200,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,(R Z7273 u108 108),(R u1 Z195 1)⟩,⟨(R Z1173 u24 24),Z4604,(R Z7845 u64 64),(R Z1173 u24 24)⟩,⟨Z1857,Z5521,Z1857,Z1857⟩,⟨(R u124 Z2662 124),Z6368,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z471,Z4076,(R (R (R Z7416 u16 16) u80 80) u108 108),Z471⟩,⟨Z1365,Z4985,Z1365,Z1365⟩,⟨(R u72 Z2069 72),Z5673,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z2976 124),Z6592,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4264 u84 84),Z7498,(R Z586 u16 16)⟩,⟨(R u93 Z1489 93),Z5127,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2257,(R Z6004 u108 108),Z2257,Z2257⟩,⟨Z3317,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R Z7061 u108 108),(R u65 Z62 65)⟩,⟨Z993,Z4494,Z7743,Z993⟩,⟨Z1755,Z5421,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6238,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z282,Z3800,(R (R (R Z7306 u16 16) u64 64) u80 80),Z282⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4689,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1924,Z5550,Z1924,Z1924⟩,⟨(R u56 Z2750 56),Z6420,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z498,Z4102,(R (R (R Z7443 u16 16) u64 64) u80 80),Z498⟩,⟨Z1395,Z5016,Z1395,Z1395⟩,⟨Z2146,Z5724,Z2146,Z2146⟩,⟨(R u124 Z3034 124),(R Z6636 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4312 u84 84),Z7554,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z5158,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,Z6830,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R Z7094 u64 64),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z4531,(R Z7775 u64 64),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),Z5448,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3855,Z7349,(R u15 Z317 15)⟩,⟨Z1317,Z4920,Z1317,Z1317⟩,⟨Z1962,Z5597,Z1962,Z1962⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6504,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u15 Z519 15),Z4142,(R (R Z7459 u16 16) u80 80),(R u15 Z519 15)⟩,⟨Z1416,(R Z5078 u84 84),Z1416,Z1416⟩,⟨(R Z2186 u108 108),Z5782,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3096 124),Z6694,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4350,(R Z7596 u64 64),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5320 u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6102,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3433,Z6851,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R (R Z6917 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z927,Z4428,Z7694,Z927⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5352 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2475,Z6170,Z2475,Z2475⟩⟩,⟨⟨Z165,Z3721,(R (R Z7192 u16 16) u80 80),Z165⟩,⟨(R u88 Z1134 88),Z4572,(R Z7818 u108 108),(R u88 Z1134 88)⟩,⟨Z1834,Z5493,Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4050,(R (R Z7403 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1349,Z4966,Z1349,Z1349⟩,⟨(R (R u39 Z2002 39) u47 47),Z5646,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u113 Z2921 113),Z6558,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z564 u79 79),Z4171,(R (R Z7481 u16 16) u80 80),(R Z564 u79 79)⟩,⟨(R Z1460 u84 84),Z5106,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2238 u108 108),Z5976,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3242,Z6774,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z6987,(R u65 Z34 65)⟩,⟨Z960,Z4468,(R Z7722 u64 64),Z960⟩,⟨Z1712,(R Z5381 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z6210,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R (R Z7293 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u88 Z1179 88),Z4649,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1866 u108 108),Z5526,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),Z6384,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z477,Z4081,(R (R Z7420 u16 16) u80 80),Z477⟩,⟨Z1375,Z4992,Z1375,Z1375⟩,⟨Z2083,Z5688,Z2083,Z2083⟩,⟨Z2992,(R Z6600 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z593,(R Z4274 u84 84),Z7517,Z593⟩,⟨(R u93 Z1493 93),Z5137,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2266 u60 60),Z6014,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3323,Z6800,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R (R Z7071 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1003,Z4511,(R Z7750 u108 108),Z1003⟩,⟨Z1761,Z5426,Z1761,Z1761⟩,⟨(R u49 Z2524 49),Z6258,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3829,Z7314,(R u72 Z286 72)⟩,⟨(R u29 Z1260 29),Z4705,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1940,Z5558,Z1940,Z1940⟩,⟨(R (R Z2781 u120 120) u126 126),Z6428,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z502,Z4118,(R (R Z7447 u16 16) u80 80),Z502⟩,⟨Z1403,Z5024,Z1403,Z1403⟩,⟨Z2156,Z5738,Z2156,Z2156⟩,⟨Z3043,(R Z6644 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R Z696 u13 13),Z4320,(R Z7560 u64 64),(R Z696 u13 13)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5172,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2324 109),Z6062,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,Z6834,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,(R Z7138 u108 108),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),Z4535,Z7782,(R u93 Z1083 93)⟩,⟨Z1818,Z5455,Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3866,Z7364,(R u72 Z332 72)⟩,⟨Z1323,(R Z4940 u84 84),Z1323,Z1323⟩,⟨Z1971,Z5602,Z1971,Z1971⟩,⟨(R (R Z2834 u103 103) u120 120),Z6512,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z529 15),Z4146,(R (R Z7463 u16 16) u80 80),(R u15 Z529 15)⟩,⟨Z1424,(R Z5083 u84 84),Z1424,Z1424⟩,⟨Z2191,Z5806,Z2191,Z2191⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6708 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4369,Z7606,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5328 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),Z6116,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3454,Z6858,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R (R Z6936 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z933 u84 84),Z4434,Z7702,(R Z933 u84 84)⟩,⟨(R u88 Z1643 88),(R Z5357 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2485 u80 80),Z6180,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u72 Z174 72),Z3729,(R (R Z7196 u16 16) u80 80),(R u72 Z174 72)⟩,⟨Z1140,Z4588,(R (R Z7826 u64 64) u108 108),Z1140⟩,⟨Z1838,Z5509,Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4061,(R (R Z7407 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1354,Z4970,Z1354,Z1354⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5657,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2939 113),Z6572,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z569,Z4188,(R (R (R Z7485 u16 16) u64 64) u80 80),Z569⟩,⟨(R u29 Z1474 29),Z5114,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2243,Z5988,Z2243,Z2243⟩,⟨Z3260,(R (R Z6783 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3581,Z7011,(R u1 Z38 1)⟩,⟨Z982,Z4476,(R Z7729 u64 64),Z982⟩,⟨Z1734,(R Z5389 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2511 113),Z6220,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z265,Z3765,(R (R Z7298 u16 16) u80 80),Z265⟩,⟨(R u88 Z1183 88),Z4655,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1871,Z5533,Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z6396,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z486,Z4087,(R (R Z7435 u16 16) u80 80),Z486⟩,⟨Z1383,Z4997,Z1383,Z1383⟩,⟨(R u109 Z2110 109),Z5708,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3018,Z6612,Z3018,Z3018⟩⟩,⟨⟨(R Z612 u80 80),(R Z4280 u84 84),(R Z7532 u108 108),(R Z612 u80 80)⟩,⟨(R u93 Z1497 93),Z5142,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6022,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3327,Z6807,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u65 Z70 65)⟩,⟨(R Z1011 u24 24),Z4515,(R Z7762 u64 64),(R Z1011 u24 24)⟩,⟨(R u39 Z1770 39),Z5434,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2528 49),Z6270,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z3843,Z7321,Z290⟩,⟨(R u93 Z1287 93),Z4906,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1947,Z5572,Z1947,Z1947⟩,⟨(R Z2785 u126 126),Z6440,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z506,Z4130,(R (R Z7451 u16 16) u80 80),Z506⟩,⟨Z1408,Z5041,Z1408,Z1408⟩,⟨Z2161,Z5755,Z2161,Z2161⟩,⟨(R u124 Z3080 124),Z6660,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4329,Z7579,(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),Z5182,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2329,(R Z6076 u108 108),Z2329,Z2329⟩,⟨Z3410,Z6840,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R Z7162 u64 64),(R u65 Z118 65)⟩,⟨Z1101,Z4551,(R Z7795 u64 64),Z1101⟩,⟨Z1822,Z5463,Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3875,(R Z7378 u108 108),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1330,(R Z4945 u84 84),Z1330,Z1330⟩,⟨Z1975,Z5610,Z1975,Z1975⟩,⟨(R (R Z2838 u103 103) u120 120),Z6524,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z541,Z4152,(R (R (R Z7469 u16 16) u80 80) u108 108),Z541⟩,⟨(R Z1437 u60 60),Z5090,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2205,Z5846,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6726,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4378,(R Z7616 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5333 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2364 109),Z6130,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3460,(R Z6864 u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R (R Z6941 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z942,Z4446,Z7707,Z942⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5366 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),Z6192,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z182,Z3735,(R (R Z7200 u16 16) u80 80),Z182⟩,⟨Z1167,Z4599,(R Z7836 u64 64),Z1167⟩,⟨Z1850,Z5514,Z1850,Z1850⟩,⟨Z2626,Z6360,Z2626,Z2626⟩⟩,⟨⟨Z460,Z4067,(R (R Z7412 u16 16) u80 80),Z460⟩,⟨Z1358,Z4978,Z1358,Z1358⟩,⟨(R u56 Z2042 56),Z5665,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 Z2953 62),Z6580,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z579,(R Z4258 u84 84),Z7490,Z579⟩,⟨(R u93 Z1485 93),Z5120,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2249,Z5996,Z2249,Z2249⟩,⟨(R u124 Z3297 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R Z7030 u64 64),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z4487,Z7736,(R Z986 u84 84)⟩,⟨Z1749,(R Z5411 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2515 113),Z6228,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3793,(R (R Z7302 u16 16) u80 80),(R u72 Z275 72)⟩,⟨Z1200,Z4672,Z1200,Z1200⟩,⟨(R u109 Z1905 109),Z5541,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6410,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z492,Z4096,(R (R Z7439 u16 16) u80 80),Z492⟩,⟨Z1391,Z5006,Z1391,Z1391⟩,⟨(R u109 Z2122 109),Z5716,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3029 124),(R Z6626 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4294 u84 84),(R Z7547 u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z5150,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2316 109),Z6032,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3335,Z6813,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R (R Z7080 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u29 Z1051 29),Z4520,Z7770,(R u29 Z1051 29)⟩,⟨Z1799,Z5442,Z1799,Z1799⟩,⟨(R u49 Z2532 49),Z6282,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3849,Z7327,Z300⟩,⟨Z1307,Z4911,Z1307,Z1307⟩,⟨Z1951,Z5588,Z1951,Z1951⟩,⟨(R u56 Z2792 56),Z6496,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z510,Z4135,(R (R Z7455 u16 16) u80 80),Z510⟩,⟨Z1412,(R Z5073 u84 84),Z1412,Z1412⟩,⟨Z2182,Z5769,Z2182,Z2182⟩,⟨(R u124 Z3087 124),(R Z6672 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u15 Z741 15),Z4342,Z7583,(R u15 Z741 15)⟩,⟨(R Z1552 u126 126),(R Z5315 u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2333 45),Z6088,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3422,(R Z6847 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R Z7169 u64 64),(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),Z4562,(R (R Z7802 u64 64) u108 108),(R Z1118 u24 24)⟩,⟨Z1826,Z5468,Z1826,Z1826⟩,⟨(R u49 Z2586 49),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z392 72),Z3879,Z7386,(R u72 Z392 72)⟩,⟨Z1336,Z4952,Z1336,Z1336⟩,⟨(R u39 Z1984 39),Z5619,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2852 56),Z6540,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z548,Z4162,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z548⟩,⟨(R u124 Z1443 124),Z5095,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2212 u47 47),Z5960,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6757 u108 108),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z895,Z4404,Z7620,Z895⟩,⟨(R u93 Z1592 93),(R Z5340 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z6146,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3465,Z6870,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R Z6877 u64 64),(R u1 Z11 1)⟩,⟨Z906,Z4423,(R Z7631 u64 64),Z906⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5346 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6158,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z161,Z3716,(R (R Z7188 u16 16) u80 80),Z161⟩,⟨(R u88 Z1125 88),Z4568,(R Z7811 u64 64),(R u88 Z1125 88)⟩,⟨Z1831,Z5480,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3884,(R (R Z7400 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1346,Z4960,Z1346,Z1346⟩,⟨(R (R u39 Z1998 39) u47 47),Z5637,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6552,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z561 u79 79),Z4167,(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z561 u79 79)⟩,⟨(R u124 Z1452 124),Z5103,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2235,(R (R Z5970 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6770,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,Z6966,(R u65 Z30 65)⟩,⟨Z955,Z4465,(R Z7716 u108 108),Z955⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5375 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2502 49),Z6204,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R (R Z7277 u64 64) u108 108),(R u1 Z200 1)⟩,⟨(R u88 Z1175 88),Z4618,(R Z7847 u64 64),(R u88 Z1175 88)⟩,⟨Z1860,Z5522,Z1860,Z1860⟩,⟨(R u124 Z2668 124),(R Z6374 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z472,Z4078,(R (R Z7417 u16 16) u80 80),Z472⟩,⟨Z1368,Z4986,Z1368,Z1368⟩,⟨(R u72 Z2071 72),Z5674,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2986 124),Z6594,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4266 u84 84),(R Z7500 u64 64),(R Z588 u16 16)⟩,⟨(R u93 Z1490 93),Z5128,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2260,Z6006,Z2260,Z2260⟩,⟨Z3318,Z6793,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7066,(R u65 Z63 65)⟩,⟨Z997,Z4495,(R Z7747 u64 64),Z997⟩,⟨Z1756,Z5422,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6240,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z283,Z3823,Z7309,Z283⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z4690,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1931,Z5552,Z1931,Z1931⟩,⟨(R u62 Z2754 62),(R Z6422 u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z499,Z4103,(R (R Z7444 u16 16) u80 80),Z499⟩,⟨Z1396,Z5020,Z1396,Z1396⟩,⟨Z2150,Z5732,Z2150,Z2150⟩,⟨(R u124 Z3035 124),(R Z6638 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z671,Z4313,(R Z7556 u64 64),Z671⟩,⟨(R u29 Z1506 29),Z5159,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),Z6046,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,Z6831,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,Z7126,(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z4532,(R Z7776 u108 108),(R u93 Z1076 93)⟩,⟨(R Z1814 u103 103),Z5449,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3856,(R Z7361 u64 64),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1318,(R Z4937 u84 84),Z1318,Z1318⟩,⟨Z1963,Z5598,Z1963,Z1963⟩,⟨(R u39 Z2807 39),(R Z6506 u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z522,Z4143,(R (R (R Z7460 u16 16) u64 64) u80 80),Z522⟩,⟨Z1418,(R Z5079 u84 84),Z1418,Z1418⟩,⟨Z2187,Z5796,Z2187,Z2187⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6696,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4351,(R Z7598 u108 108),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1557 29),(R Z5321 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),Z6106,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3434,(R Z6855 u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R (R Z6932 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z930 u84 84),Z4430,(R Z7696 u64 64),(R Z930 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5353 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2482 u108 108),(R (R Z6174 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z166 u8 8),Z3722,(R (R Z7193 u16 16) u80 80),(R Z166 u8 8)⟩,⟨(R u88 Z1135 88),Z4585,(R Z7819 u108 108),(R u88 Z1135 88)⟩,⟨Z1835,Z5494,Z1835,Z1835⟩,⟨(R u113 Z2605 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4051,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u65 Z440 65)⟩,⟨Z1350,Z4967,Z1350,Z1350⟩,⟨Z2030,Z5653,Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z6560,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z565,Z4172,(R (R (R Z7482 u16 16) u64 64) u80 80),Z565⟩,⟨(R u29 Z1468 29),Z5108,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2239 u108 108),Z5978,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3245,(R (R Z6779 u16 16) u80 80),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z35,Z3570,(R Z6994 u108 108),Z35⟩,⟨Z962,Z4471,Z7723,Z962⟩,⟨Z1723,(R Z5383 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z6212,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3762,(R (R Z7294 u16 16) u80 80),Z244⟩,⟨(R u88 Z1180 88),Z4650,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1868 u108 108),Z5527,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),Z6386,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,Z4082,(R (R Z7421 u16 16) u80 80),Z478⟩,⟨Z1376,Z4993,Z1376,Z1376⟩,⟨(R u45 Z2084 45),Z5693,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2997 u126 126),(R Z6604 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z594,(R Z4275 u84 84),Z7518,Z594⟩,⟨(R u93 Z1494 93),Z5138,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2267 u60 60),Z6016,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3324,Z6801,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R (R Z7072 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1004,Z4512,(R (R Z7753 u64 64) u108 108),Z1004⟩,⟨Z1762,Z5430,Z1762,Z1762⟩,⟨(R u49 Z2525 49),Z6264,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3830,Z7315,(R u72 Z287 72)⟩,⟨(R u29 Z1261 29),Z4707,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1943,Z5566,Z1943,Z1943⟩,⟨(R (R Z2782 u120 120) u126 126),Z6432,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z503,Z4119,(R (R Z7448 u16 16) u80 80),Z503⟩,⟨Z1405,Z5028,Z1405,Z1405⟩,⟨Z2157,Z5742,Z2157,Z2157⟩,⟨Z3044,(R Z6648 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z714,Z4322,(R Z7563 u64 64),Z714⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5173,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2325 109),Z6068,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,Z6835,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,Z7143,(R u65 Z115 65)⟩,⟨(R u93 Z1088 93),Z4536,Z7785,(R u93 Z1088 93)⟩,⟨Z1819,Z5457,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3868,(R Z7370 u108 108),(R (R Z352 u79 79) u103 103)⟩,⟨Z1327,(R Z4941 u84 84),Z1327,Z1327⟩,⟨Z1972,Z5603,Z1972,Z1972⟩,⟨(R Z2835 u120 120),Z6516,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u15 Z530 15),Z4147,(R (R Z7464 u16 16) u80 80),(R u15 Z530 15)⟩,⟨Z1425,(R Z5087 u84 84),Z1425,Z1425⟩,⟨Z2197,Z5810,Z2197,Z2197⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6710 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4373,Z7607,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5329 u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2359 109),Z6118,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,Z6859,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R (R Z6937 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z934,Z4436,Z7703,Z934⟩,⟨(R u88 Z1647 88),(R Z5358 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6182,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z176,Z3730,(R (R Z7197 u16 16) u80 80),Z176⟩,⟨Z1146,Z4594,(R (R Z7829 u64 64) u108 108),Z1146⟩,⟨Z1845,Z5510,Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z6350,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4062,(R (R Z7408 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1355,Z4972,Z1355,Z1355⟩,⟨(R u39 Z2035 39),Z5658,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2942,(R Z6574 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z573,(R Z4254 u84 84),(R (R Z7486 u16 16) u80 80),Z573⟩,⟨(R u29 Z1477 29),Z5116,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2244,Z5990,Z2244,Z2244⟩,⟨Z3261,(R (R Z6784 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3582,(R Z7017 u108 108),(R u1 Z39 1)⟩,⟨(R Z983 u84 84),Z4479,(R Z7731 u64 64),(R Z983 u84 84)⟩,⟨Z1735,(R Z5398 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z6222,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3767,(R (R Z7299 u16 16) u80 80),Z267⟩,⟨(R u88 Z1184 88),Z4656,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5535,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2731,(R Z6398 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z488,Z4088,(R (R Z7436 u16 16) u80 80),Z488⟩,⟨Z1388,Z5002,Z1388,Z1388⟩,⟨(R u109 Z2115 109),Z5710,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3020 u60 60),Z6616,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4286 u84 84),Z7534,(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),Z5143,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),Z6024,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z6810,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R (R Z7076 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1042,Z4516,(R Z7765 u64 64),Z1042⟩,⟨(R u39 Z1782 39),Z5436,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2529 49),Z6272,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,Z3845,Z7323,Z291⟩,⟨(R u93 Z1292 93),Z4907,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1948,Z5576,Z1948,Z1948⟩,⟨(R (R Z2786 u120 120) u126 126),Z6444,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z507,Z4131,(R (R (R Z7452 u16 16) u64 64) u80 80),Z507⟩,⟨Z1409,Z5042,Z1409,Z1409⟩,⟨Z2170,Z5756,Z2170,Z2170⟩,⟨(R u124 Z3082 124),Z6664,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4334,Z7580,(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z5186,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),Z6078,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3412,(R Z6841 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3679,Z7163,(R u65 Z125 65)⟩,⟨Z1105,Z4552,(R Z7797 u108 108),Z1105⟩,⟨Z1823,Z5464,Z1823,Z1823⟩,⟨(R u49 Z2577 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3876,(R Z7379 u108 108),(R u72 Z386 72)⟩,⟨Z1332,(R Z4946 u84 84),Z1332,Z1332⟩,⟨Z1976,Z5611,Z1976,Z1976⟩,⟨(R u56 Z2841 56),Z6528,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z542,Z4154,(R (R (R Z7470 u16 16) u80 80) u108 108),Z542⟩,⟨(R Z1439 u60 60),Z5091,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2209,Z5954,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4393,(R (R Z7617 u64 64) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5334 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2381 u126 126),Z6134,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3462,(R Z6865 u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R (R Z6942 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z943,Z4447,Z7710,Z943⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5367 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2493 49),Z6194,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3737,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u72 Z185 72)⟩,⟨(R Z1170 u24 24),Z4600,Z7838,(R Z1170 u24 24)⟩,⟨Z1851,Z5515,Z1851,Z1851⟩,⟨Z2628,Z6362,Z2628,Z2628⟩⟩,⟨⟨Z465,Z4070,(R (R Z7413 u16 16) u80 80),Z465⟩,⟨Z1359,Z4979,Z1359,Z1359⟩,⟨(R u56 Z2044 56),Z5666,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z2965 62),Z6584,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z580,(R Z4260 u84 84),(R Z7494 u108 108),Z580⟩,⟨(R u93 Z1486 93),Z5121,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2251,Z5998,Z2251,Z2251⟩,⟨Z3300,(R (R Z6789 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R (R Z7053 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z988,Z4488,(R Z7740 u64 64),Z988⟩,⟨Z1750,Z5418,Z1750,Z1750⟩,⟨(R u113 Z2516 113),(R Z6232 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3794,(R (R Z7303 u16 16) u80 80),(R u72 Z276 72)⟩,⟨(R u88 Z1229 88),Z4674,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z1906 109),Z5542,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2746 56),Z6412,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z495,Z4098,(R (R Z7440 u16 16) u80 80),Z495⟩,⟨Z1392,Z5007,Z1392,Z1392⟩,⟨Z2136,Z5718,Z2136,Z2136⟩,⟨(R u124 Z3031 124),(R Z6628 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4295 u84 84),(R Z7550 u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z5151,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z6034,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,Z6814,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨(R u29 Z1056 29),Z4526,Z7771,(R u29 Z1056 29)⟩,⟨Z1800,Z5443,Z1800,Z1800⟩,⟨(R u113 Z2549 113),Z6284,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3850,Z7344,(R u15 Z314 15)⟩,⟨Z1309,Z4914,Z1309,Z1309⟩,⟨Z1956,Z5589,Z1956,Z1956⟩,⟨(R u56 Z2794 56),Z6498,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z511,Z4138,(R (R Z7456 u16 16) u80 80),Z511⟩,⟨Z1413,(R Z5075 u84 84),Z1413,Z1413⟩,⟨(R Z2183 u108 108),Z5773,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3089 124),Z6676,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4345,Z7584,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1553,(R Z5316 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z6090,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3427,Z6848,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,(R (R Z7173 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),Z4563,Z7803,(R Z1119 u24 24)⟩,⟨Z1827,Z5472,Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3880,(R Z7387 u64 64),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1341,Z4955,Z1341,Z1341⟩,⟨(R u39 Z1987 39),Z5620,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z6542 u108 108),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z554,Z4163,(R (R Z7474 u16 16) u80 80),Z554⟩,⟨Z1445,Z5096,Z1445,Z1445⟩,⟨Z2229,Z5962,Z2229,Z2229⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6761,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z896,Z4418,(R Z7622 u64 64),Z896⟩,⟨(R u93 Z1594 93),(R Z5341 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z6148,Z2435,Z2435⟩,⟨Z3467,Z6871,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3496,(R Z6880 u64 64),(R u1 Z14 1)⟩,⟨Z907,Z4425,Z7689,Z907⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5347 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6162,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z163 u8 8),Z3718,(R (R Z7189 u16 16) u80 80),(R Z163 u8 8)⟩,⟨(R u88 Z1132 88),Z4569,(R Z7814 u64 64),(R u88 Z1132 88)⟩,⟨Z1832,Z5488,Z1832,Z1832⟩,⟨(R u113 Z2602 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3885,(R (R Z7401 u16 16) u80 80),(R u1 Z421 1)⟩,⟨Z1347,Z4961,Z1347,Z1347⟩,⟨(R (R u39 Z1999 39) u47 47),Z5638,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u49 Z2895 49),Z6554,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z562,Z4168,(R (R Z7479 u16 16) u80 80),Z562⟩,⟨(R u124 Z1455 124),Z5104,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2236 u108 108),(R (R Z5972 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6772 u108 108),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3543,Z6982,(R u65 Z31 65)⟩,⟨Z957,Z4466,(R (R Z7717 u64 64) u108 108),Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5376 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6206 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3758,(R Z7286 u64 64),(R u1 Z201 1)⟩,⟨(R u88 Z1177 88),Z4619,(R Z7850 u64 64),(R u88 Z1177 88)⟩,⟨Z1863,Z5523,Z1863,Z1863⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6376 u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z475,Z4079,(R (R Z7418 u16 16) u80 80),Z475⟩,⟨Z1369,Z4990,Z1369,Z1369⟩,⟨(R u72 Z2074 72),Z5675,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z2987 124),Z6596,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4269 u84 84),(R Z7515 u108 108),(R Z590 u16 16)⟩,⟨(R u93 Z1491 93),Z5132,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2263 u60 60),Z6008,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3319,Z6795,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R (R Z7068 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z998,Z4496,(R Z7748 u108 108),Z998⟩,⟨Z1759,Z5424,Z1759,Z1759⟩,⟨Z2522,Z6254,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z284 72),Z3826,Z7311,(R u72 Z284 72)⟩,⟨Z1254,Z4691,Z1254,Z1254⟩,⟨Z1936,Z5553,Z1936,Z1936⟩,⟨Z2770,(R Z6424 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z500,Z4104,(R (R Z7445 u16 16) u80 80),Z500⟩,⟨Z1400,Z5022,Z1400,Z1400⟩,⟨Z2151,Z5733,Z2151,Z2151⟩,⟨Z3038,(R Z6640 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4317,Z7557,(R (R Z694 u13 13) u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5160,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2322 109),Z6052,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3355,(R Z6832 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R Z7127 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z4533,(R Z7777 u108 108),(R u93 Z1077 93)⟩,⟨Z1815,Z5453,Z1815,Z1815⟩,⟨(R u113 Z2554 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3857,Z7362,(R u39 (R u15 Z320 15) 39)⟩,⟨Z1321,(R Z4938 u84 84),Z1321,Z1321⟩,⟨Z1967,Z5599,Z1967,Z1967⟩,⟨Z2828,(R Z6508 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u15 Z524 15),Z4144,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u15 Z524 15)⟩,⟨Z1419,(R Z5081 u84 84),Z1419,Z1419⟩,⟨(R Z2188 u108 108),Z5797,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3100 124),(R Z6700 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4352,Z7603,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5322 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6112 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3451,(R Z6856 u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R (R Z6933 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z931 u84 84),Z4431,(R Z7698 u108 108),(R Z931 u84 84)⟩,⟨(R u88 Z1637 88),(R Z5354 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6176 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z167 u8 8),Z3725,(R (R Z7194 u16 16) u80 80),(R Z167 u8 8)⟩,⟨(R u88 Z1136 88),Z4586,(R Z7823 u108 108),(R u88 Z1136 88)⟩,⟨Z1836,Z5498,Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4052,(R (R Z7405 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1352,Z4968,Z1352,Z1352⟩,⟨(R u39 Z2031 39),Z5654,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2928 113),Z6562,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z567,Z4186,(R (R Z7483 u16 16) u80 80),Z567⟩,⟨(R u29 Z1470 29),Z5109,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2240 u108 108),Z5980,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3258,(R (R Z6780 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,Z6996,(R u1 Z36 1)⟩,⟨Z979,Z4472,(R Z7726 u64 64),Z979⟩,⟨Z1729,(R Z5384 u84 84),Z1729,Z1729⟩,⟨(R u113 Z2509 113),Z6216,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3763,(R (R Z7296 u16 16) u80 80),Z247⟩,⟨(R u88 Z1181 88),Z4651,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1869 u108 108),Z5531,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2713 113),Z6388,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z481,Z4083,(R (R (R Z7422 u16 16) u64 64) u80 80),Z481⟩,⟨Z1380,Z4995,Z1380,Z1380⟩,⟨(R u45 Z2089 45),Z5697,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2999,Z6606,Z2999,Z2999⟩⟩,⟨⟨Z599,(R Z4276 u84 84),(R Z7521 u64 64),Z599⟩,⟨(R u93 Z1495 93),Z5139,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2268 u60 60),Z6018,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3325,Z6803,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R (R Z7073 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1005,Z4513,Z7754,Z1005⟩,⟨Z1763,Z5432,Z1763,Z1763⟩,⟨(R u49 Z2526 49),(R Z6266 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3831,Z7318,(R u72 Z288 72)⟩,⟨(R u93 Z1281 93),Z4708,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1945,Z5567,Z1945,Z1945⟩,⟨(R Z2783 u120 120),Z6434,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z504,(R Z4126 u84 84),(R (R Z7449 u16 16) u80 80),Z504⟩,⟨Z1406,Z5036,Z1406,Z1406⟩,⟨Z2158,Z5746,Z2158,Z2158⟩,⟨Z3051,Z6656,Z3051,Z3051⟩⟩,⟨⟨Z715,Z4325,(R Z7565 u64 64),Z715⟩,⟨(R u93 Z1527 93),Z5177,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2326 109),Z6072,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3373,Z6837,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3674,Z7148,(R u65 Z116 65)⟩,⟨Z1091,Z4549,(R Z7790 u64 64),Z1091⟩,⟨Z1820,Z5458,Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3873,Z7375,(R u72 Z380 72)⟩,⟨Z1328,(R Z4942 u84 84),Z1328,Z1328⟩,⟨Z1973,Z5607,Z1973,Z1973⟩,⟨(R (R Z2836 u103 103) u120 120),Z6518,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),Z4148,(R (R Z7466 u16 16) u80 80),(R u15 Z531 15)⟩,⟨Z1427,Z5088,Z1427,Z1427⟩,⟨Z2198,Z5838,Z2198,Z2198⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6712 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4374,(R Z7611 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5330 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),Z6126,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,(R Z6862 u64 64),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R (R Z6938 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z936,Z4442,(R Z7704 u64 64),Z936⟩,⟨(R u88 Z1650 88),(R Z5363 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6184,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z178 72),Z3732,(R (R Z7198 u16 16) u80 80),(R u72 Z178 72)⟩,⟨Z1148,Z4595,(R (R Z7831 u64 64) u108 108),Z1148⟩,⟨Z1847,Z5511,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6352,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z4065,(R (R Z7409 u16 16) u80 80),Z455⟩,⟨Z1356,Z4973,Z1356,Z1356⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5662,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2946,(R Z6576 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z574,(R Z4256 u84 84),(R (R (R Z7487 u16 16) u64 64) u80 80),Z574⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5117,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2246,Z5992,Z2246,Z2246⟩,⟨Z3263,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,Z7022,(R u1 Z40 1)⟩,⟨(R Z984 u84 84),Z4480,(R Z7734 u108 108),(R Z984 u84 84)⟩,⟨Z1736,(R Z5403 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z6224,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3769,(R (R (R Z7300 u16 16) u80 80) u108 108),(R Z269 u8 8)⟩,⟨Z1187,Z4670,Z1187,Z1187⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5536,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2734,Z6406,Z2734,Z2734⟩⟩,⟨⟨Z489,Z4094,(R (R (R Z7437 u16 16) u80 80) u108 108),Z489⟩,⟨Z1389,Z5003,Z1389,Z1389⟩,⟨(R u109 Z2116 109),Z5711,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3023 u60 60),Z6620,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4288 u84 84),Z7537,(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),Z5147,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2314 109),(R Z6026 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3331,(R Z6811 u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z87,Z3633,(R (R Z7077 u16 16) u80 80),Z87⟩,⟨(R u29 Z1044 29),Z4518,(R Z7767 u64 64),(R u29 Z1044 29)⟩,⟨(R u39 Z1783 39),Z5437,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2530 49),Z6276,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3847,(R Z7325 u108 108),Z293⟩,⟨(R u93 Z1293 93),Z4909,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1949,Z5580,Z1949,Z1949⟩,⟨Z2787,(R Z6446 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z508,Z4132,(R (R Z7453 u16 16) u80 80),Z508⟩,⟨Z1410,Z5046,Z1410,Z1410⟩,⟨Z2171,Z5760,Z2171,Z2171⟩,⟨(R u124 Z3083 124),Z6666,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4336,(R Z7581 u108 108),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5313 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2331 45),Z6080,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3413,Z6842,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R Z7166 u64 64),(R u65 Z126 65)⟩,⟨Z1114,Z4555,(R Z7798 u108 108),Z1114⟩,⟨Z1824,Z5466,Z1824,Z1824⟩,⟨(R u49 Z2578 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3877,(R (R Z7382 u64 64) u108 108),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1333,(R Z4947 u84 84),Z1333,Z1333⟩,⟨(R u39 Z1981 39),Z5616,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u56 Z2843 56),Z6534,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z546,Z4155,(R (R (R Z7471 u16 16) u80 80) u108 108),Z546⟩,⟨Z1440,Z5092,Z1440,Z1440⟩,⟨(R Z2210 u47 47),Z5956,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6748,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z883,Z4402,Z7618,Z883⟩,⟨(R u93 Z1583 93),(R Z5335 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),(R Z6142 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R (R Z6868 u64 64) u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R (R Z6944 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z945,Z4449,(R Z7711 u64 64),Z945⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5368 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2494 49),Z6196,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3738,(R Z7247 u64 64),(R Z191 u84 84)⟩,⟨(R Z1171 u24 24),Z4602,(R Z7839 u64 64),(R Z1171 u24 24)⟩,⟨Z1854,Z5516,Z1854,Z1854⟩,⟨(R u56 Z2647 56),Z6364,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z466,Z4074,(R (R Z7414 u16 16) u80 80),Z466⟩,⟨Z1360,Z4980,Z1360,Z1360⟩,⟨(R u56 Z2047 56),Z5667,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2970 u60 60),Z6586,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z581,(R Z4262 u84 84),Z7495,Z581⟩,⟨(R u93 Z1487 93),Z5122,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2253,Z6000,Z2253,Z2253⟩,⟨(R u124 Z3309 124),(R (R Z6790 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,Z7057,(R u1 Z44 1)⟩,⟨Z991,Z4490,(R Z7741 u108 108),Z991⟩,⟨Z1751,Z5419,Z1751,Z1751⟩,⟨(R u113 Z2517 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3797,(R (R Z7304 u16 16) u80 80),(R u72 Z277 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4675,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u109 Z1917 109),Z5545,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6414,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z496,Z4099,(R (R Z7441 u16 16) u80 80),Z496⟩,⟨Z1393,Z5011,Z1393,Z1393⟩,⟨Z2138,Z5719,Z2138,Z2138⟩,⟨(R u124 Z3032 124),(R Z6630 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4296 u84 84),(R (R Z7551 u64 64) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5152,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2318 109),Z6036,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,Z6815,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z7089,(R u1 Z91 1)⟩,⟨(R u29 Z1057 29),Z4527,Z7772,(R u29 Z1057 29)⟩,⟨Z1801,Z5444,Z1801,Z1801⟩,⟨(R u113 Z2550 113),Z6286,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3852,(R Z7346 u108 108),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1311,Z4915,Z1311,Z1311⟩,⟨Z1957,Z5591,Z1957,Z1957⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6500,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z512,Z4139,(R (R Z7457 u16 16) u80 80),Z512⟩,⟨Z1414,(R Z5076 u84 84),Z1414,Z1414⟩,⟨(R Z2184 u108 108),Z5774,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3091 124),Z6680,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4347,(R Z7587 u64 64),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1554 29),(R Z5317 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6092,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3430,(R Z6849 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,Z7177,(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),Z4564,Z7804,(R Z1121 u24 24)⟩,⟨Z1828,Z5474,Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3881,Z7389,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1343,Z4956,Z1343,Z1343⟩,⟨(R u39 Z1989 39),Z5624,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 (R Z2863 u24 24) 56),(R Z6544 u108 108),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z558,Z4164,(R (R Z7475 u16 16) u80 80),Z558⟩,⟨(R u124 Z1446 124),Z5097,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2230,Z5964,Z2230,Z2230⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6763 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z897,Z4419,Z7623,Z897⟩,⟨(R Z1604 u79 79),(R Z5342 u84 84),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6152,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3488,(R Z6873 u64 64),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39122 ok39122)
