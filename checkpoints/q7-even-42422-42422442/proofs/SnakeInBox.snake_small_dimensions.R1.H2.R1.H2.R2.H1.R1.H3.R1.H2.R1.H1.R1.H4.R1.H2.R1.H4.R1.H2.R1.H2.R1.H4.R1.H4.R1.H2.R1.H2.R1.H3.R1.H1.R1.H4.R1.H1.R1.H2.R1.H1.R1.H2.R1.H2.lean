import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s38643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 6124985639985762959368) (lf 57349)) (node (lf 61026049810471) (lf 918844288233209928) (lf 108857020432432) (lf 61026049810471)) (node (lf 1062970472097464460) (lf 9371954891426951331886) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091565) (lf 9372026971011221946454) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 4899020807) (lf 3260771) (lf 828744804203675660) (lf 4899020807)) (node (lf 11437512780695877238806) (lf 136347495596099) (lf 1071965570347958342) (lf 11437512780695877238806)) (node (lf 9076770979996205891734) (lf 9372080995515052818484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056519836713138) (lf 747682759824424974) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 98966046916740) (lf 963864884029186092) (lf 747678907372978196) (lf 98966046916740)) (node (lf 499757) (lf 7527091331768779194412) (lf 499757) (lf 499757)) (node (lf 1585320401457348688) (lf 8855355995265201438784) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 206716307161204) (lf 1130533259848810532) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1368103) (lf 1008905279020367907) (lf 1062931982679932950) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 810743596075876398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 1080976068271784012) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 138003206422598) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3162439) (lf 747672310303211528) (lf 1597579)) (node (lf 1071961176664260750) (lf 1144024267454660680) (lf 15972810800) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 9371765743541136310324) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856700463) (lf 129752774959212) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5167489035) (lf 3482023) (lf 107761535320076) (lf 5167489035)) (node (lf 9076653869361651925158) (lf 1135024762163740739) (lf 130856380121168) (lf 9076653869361651925158)) (node (lf 778323) (lf 9371846809433940754486) (lf 778323) (lf 778323)) (node (lf 136905641320629) (lf 16845488142) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 963870385950048390) (lf 819750793317302307) (lf 8560172037099036901396) (lf 963870385950048390)) (node (lf 516151) (lf 9371810775139363586092) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 1144019866924777536) (lf 1892581) (lf 1892581)) (node (lf 1121530463204868280) (lf 1107976778201088038) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12416508041) (lf 100060793061411) (lf 891802890870849572) (lf 12416508041)) (node (lf 44535120437257) (lf 9297978763947629002798) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860028488) (lf 9298167931624653324364) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473693) (lf 130852286480464) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 8560172030501967134728) (lf 10000343173)) (node (lf 12282388627) (lf 1135019264605519939) (lf 1769656) (lf 12282388627)) (node (lf 14430134419) (lf 9298059832039456702516) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 698136016963354636) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5301723143) (lf 3473789) (lf 81373390077966) (lf 5301723143)) (node (lf 516157) (lf 1117024659922944112) (lf 15571026024) (lf 516157)) (node (lf 1663131) (lf 963870381587464246) (lf 1663131) (lf 1663131)) (node (lf 69827109511271) (lf 1071941933398343700) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 4228046863) (lf 95663149309998) (lf 8707908119275567382548) (lf 4228046863)) (node (lf 1441187619047702576) (lf 94563637772332) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 918844280381472840) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703804) (lf 1269808) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11745468587) (lf 900825489529700416) (lf 8707908128071660404772) (lf 11745468587)) (node (lf 972888033719779464) (lf 8855337970971087274030) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449976939) (lf 1144031961552699470) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 1062977065811017832) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 1044953869933412360) (lf 4764852231)) (node (lf 134702859493557) (lf 138549404860494) (lf 1071964470836330564) (lf 134702859493557)) (node (lf 12618104419007622332438) (lf 1080962874132299828) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 111225344864161882050265136) (lf 137998105182220) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 9530114062) (lf 12013723795)) (node (lf 2056383) (lf 7895990184446622285868) (lf 2056383) (lf 2056383)) (node (lf 138553499295948) (lf 9372026953419035902006) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775308983) (lf 1071941933532561430) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1466531) (lf 864790095440904244) (lf 101165136740374) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 9298122878036193493036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 1117002666804412488) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 138003206406212) (lf 3162371) (lf 3162371))) (node (node (lf 130303739125925) (lf 1008911880586788928) (lf 1108004266729979942) (lf 130303739125925)) (node (lf 59928820162573) (lf 1135002771931119662) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 1080987063388209236) (lf 68726792429645) (lf 68726792429645)) (node (lf 3244337) (lf 15973179502) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 972858892499451912) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169894) (lf 109956800512035) (lf 1071965570347876400) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 9298276001523035996206) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307497500845) (lf 9150666047623862812768) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1122437) (lf 3211625) (lf 972867688861040652) (lf 1122437)) (node (lf 105015777091751) (lf 139646433132579) (lf 1044953874094161990) (lf 105015777091751)) (node (lf 136904298930391) (lf 7896071254737473241142) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329415221) (lf 1130511268139532302) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 188435) (lf 1008913530458210348) (lf 118757188304916) (lf 188435)) (node (lf 12953559213) (lf 8855256905078282829868) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818512) (lf 105558754050112) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775554745) (lf 11007123492) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10847144912192639614982) (lf 1080971125033140276) (lf 1044953870872936470) (lf 10847144912192639614982)) (node (lf 963880284776317062) (lf 9150395804158429397038) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 963882476215369804) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 1130534361642156102) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3342663) (lf 118756382998536) (lf 1089541)) (node (lf 62125695688749) (lf 112161125466188) (lf 1044942878038360132) (lf 62125695688749)) (node (lf 62127843418185) (lf 864790090139303988) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291503) (lf 738675560167014408) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887797121270128132100) (lf 3252619) (lf 108861046964236) (lf 9887797121270128132100)) (node (lf 9076653868811560468630) (lf 1080987066810892384) (lf 1062977062656868432) (lf 9076653868811560468630)) (node (lf 1827037) (lf 8265060179407863906358) (lf 1827037) (lf 1827037)) (node (lf 136905641205941) (lf 738671711003901972) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 153933104447496) (lf 864786790463569966) (lf 972886381095862292) (lf 153933104447496)) (node (lf 1040447) (lf 7896107278036934131756) (lf 1040447) (lf 1040447)) (node (lf 1876131) (lf 9298122889031309770816) (lf 1876131) (lf 1876131)) (node (lf 1007723) (lf 138001863180336) (lf 1007723) (lf 1007723))) (node (node (lf 15637880997) (lf 100061195821110) (lf 12349374500) (lf 15637880997)) (node (lf 12101424440460528091144) (lf 864786791604420654) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16712016103) (lf 9372062994310682837068) (lf 16712016103) (lf 16712016103)) (node (lf 3408159) (lf 135250333057104) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3293521) (lf 891787498379329544) (lf 11074117765)) (node (lf 1482805) (lf 10939433038) (lf 15973417070) (lf 1482805)) (node (lf 64327135043605) (lf 7896125296833490157620) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 698140415009931276) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3383707) (lf 747675608838094862) (lf 11745222791)) (node (lf 516139) (lf 1144046259834699888) (lf 129757942218856) (lf 516139)) (node (lf 6510321741) (lf 1144014369366638646) (lf 6510321741) (lf 6510321741)) (node (lf 69826975260759) (lf 1130538756333289492) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 157236471513102) (lf 1008901984982138926) (lf 134150351650836) (lf 157236471513102)) (node (lf 12953559225) (lf 1116987273641574444) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 9298077857433082495048) (lf 7852630117) (lf 7852630117)) (node (lf 2089087) (lf 12349300816) (lf 2089087) (lf 2089087))) (node (node (lf 15772016811) (lf 918839882200670272) (lf 91264834207782) (lf 15772016811)) (node (lf 1663051) (lf 918829986730311726) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1144037459110920270) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 1108013062084804712) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9003074032256896827400) (lf 9597689991)) (node (lf 134702322458773) (lf 139651063988302) (lf 1044953873959944260) (lf 134702322458773)) (node (lf 119311441748119) (lf 8265105214304626065460) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 1130533258238197772) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 172051) (lf 900814488306286627) (lf 6051207677487115059220) (lf 172051)) (node (lf 1400987) (lf 9297942734051098345516) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 900825483825446976) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323415) (lf 10403102742) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10773348927598900822020) (lf 900827139937992756) (lf 12349259798) (lf 10773348927598900822020)) (node (lf 125907840344261) (lf 9298167914032467279916) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 8855401035659521736776) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 1071964473856475204) (lf 3227907) (lf 3227907))) (node (node (lf 1062952877763674276) (lf 1080969471201927232) (lf 130853024677926) (lf 1062952877763674276)) (node (lf 100344237589254090412032012) (lf 1080959575597416494) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630434348) (lf 1117024657037197396) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3326259) (lf 16375832692) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 6124994647185017716744) (lf 1335429)) (node (lf 96218744414351) (lf 963880284506996808) (lf 129749620490288) (lf 96218744414351)) (node (lf 61028197523471) (lf 7527091336166825705524) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855504637150434525356) (lf 9372063005305799114848) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2885787659) (lf 3391851) (lf 76971183046668) (lf 2885787659)) (node (lf 135802102669479) (lf 1008923970718318659) (lf 9076843028238220197958) (lf 135802102669479)) (node (lf 136354476007638) (lf 9298023804341949300790) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528305913909) (lf 137998239399950) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5838921751) (lf 1116999921515298860) (lf 891813891221798932) (lf 5838921751)) (node (lf 16980091053) (lf 7527136367765052981292) (lf 16980091053) (lf 16980091053)) (node (lf 123709958095064) (lf 1116998268757852224) (lf 123709958095064) (lf 123709958095064)) (node (lf 136905641238745) (lf 882796796832153638) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15503581351) (lf 1135014320561684532) (lf 8707908120375079010326) (lf 15503581351)) (node (lf 1646665) (lf 7379517380278345973806) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1135019264605585484) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 13288824902) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 891813890416492552) (lf 4630585349)) (node (lf 1369155863667154990) (lf 1008918477656555596) (lf 108863999836230) (lf 1369155863667154990)) (node (lf 12396716465226540220488) (lf 9150449850652492824628) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192090799) (lf 891797947497889800) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13758472325) (lf 3449251) (lf 1098955282677628940) (lf 13758472325)) (node (lf 12953526455) (lf 1117015865977405536) (lf 15570108496) (lf 12953526455)) (node (lf 1810587) (lf 9371864823832450269238) (lf 1810587) (lf 1810587)) (node (lf 1135043461982863540) (lf 101165472841748) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 18790645768) (lf 900815587818102830) (lf 1044916484390387732) (lf 18790645768)) (node (lf 12819292335) (lf 9298059827641410191404) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 9298167925027583557696) (lf 1892515) (lf 1892515)) (node (lf 2056427) (lf 16844980272) (lf 2056427) (lf 2056427))) (node (node (lf 127555698213028) (lf 1008906378532118582) (lf 107763145932836) (lf 127555698213028)) (node (lf 128107668906183) (lf 9150449847353957941294) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175145189) (lf 131948912214094) (lf 16175145189) (lf 16175145189)) (node (lf 3522847) (lf 2056272) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 9002902895471056437256) (lf 13221798021)) (node (lf 11363464594523139899412) (lf 117658683621454) (lf 8560181070686570725444) (lf 11363464594523139899412)) (node (lf 12544308434414017740820) (lf 98961684283444) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856913489) (lf 747682759690207244) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171593) (lf 3506559) (lf 8781532962685419290638) (lf 1171593)) (node (lf 1564861) (lf 1144052854756982908) (lf 135255768875116) (lf 1564861)) (node (lf 8389369941) (lf 9298122883533751631926) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672243) (lf 747682760361295894) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1335331) (lf 1080959579020197934) (lf 972868789043773462) (lf 1335331)) (node (lf 614467) (lf 1008900880974118956) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1008916274136858696) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544365527102) (lf 130854233006190) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 24741897609229) (lf 107215269249088) (lf 882796791798988838) (lf 24741897609229)) (node (lf 13758980235) (lf 8855355985369596788782) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1135043453861691470) (lf 1941613) (lf 1941613)) (node (lf 3457325) (lf 1130534364192292972) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 135249057988616) (lf 10134610055)) (node (lf 9002839869819446395028) (lf 117660831105108) (lf 9076843027138708570180) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 9371909858729212428340) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 1130537656284774412) (lf 7986913395) (lf 7986913395))) (node (node (lf 434197) (lf 918841537910636588) (lf 7231799298206673846292) (lf 434197)) (node (lf 1548349) (lf 7527082324569524437036) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 8855337980866691924032) (lf 778327) (lf 778327)) (node (lf 9372063017957968363734) (lf 137999715532836) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15369347237) (lf 98966985883700) (lf 8707745990788493377558) (lf 15369347237)) (node (lf 918844288368394372) (lf 9372026947921477763116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274535) (lf 9298167929425630068808) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 1107993270875504708) (lf 3350935) (lf 3350935))) (node (node (lf 1062952877763625100) (lf 1116998268757762112) (lf 1507376) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 8265105211006091182126) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 1144050653250650196) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506485) (lf 6051162634893771505672) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 82472499068936) (lf 1335431)) (node (lf 131403384938639) (lf 1080973874818842696) (lf 129756868476976) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 8264961099116549947444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 9372081028500401651824) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3342701) (lf 101164465651724) (lf 13624270987)) (node (lf 105015642742935) (lf 1117010366271782998) (lf 134153707094086) (lf 105015642742935)) (node (lf 778333) (lf 7896107283534492270646) (lf 778333) (lf 778333)) (node (lf 112434676557187077582258228) (lf 1071941932995690510) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 118209782145159) (lf 1144021519279570988) (lf 12349243412) (lf 118209782145159)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 1008911876090396736) (lf 827427) (lf 827427)) (node (lf 1121531563521933528) (lf 1044926383417786406) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8486322024707295297670) (lf 864791188510081078) (lf 130851950936086) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 7896026214343152943150) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196226605860044900) (lf 9150548943038434689100) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490073) (lf 16846094416) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3539277) (lf 12349145096) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 1080976073842098252) (lf 129754720993360) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 900818886755680308) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 1130533257969762312) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171471) (lf 3375485) (lf 8707908114877520871436) (lf 1171471)) (node (lf 136902151184565) (lf 1144037461594194016) (lf 16375513168) (lf 136902151184565)) (node (lf 1826971) (lf 1080963973643878454) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 1130512368053829652) (lf 2023543) (lf 2023543))) (node (node (lf 156136825323532) (lf 95662746484771) (lf 9932767252) (lf 156136825323532)) (node (lf 1581121) (lf 8265060173910305767468) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 9372026958916594040896) (lf 1990851) (lf 1990851)) (node (lf 14020088513050138345532) (lf 138004547862576) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127555698196616) (lf 1135007169977540662) (lf 11006509092) (lf 127555698196616)) (node (lf 119310502109321) (lf 900815588220796974) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712081641) (lf 1008923970718318670) (lf 16712081641) (lf 16712081641)) (node (lf 3260709) (lf 138004682965102) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 1062924286098538504) (lf 2617319431)) (node (lf 101716973740197) (lf 123158389325902) (lf 108864805060676) (lf 101716973740197)) (node (lf 65426781003799) (lf 1135006070466002996) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129722695729) (lf 882790748511567884) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3422740499) (lf 783720904101576748) (lf 8560181040999756775438) (lf 3422740499)) (node (lf 2056381) (lf 6715398563727063498796) (lf 2056381) (lf 2056381)) (node (lf 1024093) (lf 9298167919530025418806) (lf 1024093) (lf 1024093)) (node (lf 140204444672215) (lf 891797948437413910) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 417827) (lf 1135014320159031342) (lf 118757322522646) (lf 417827)) (node (lf 1663171) (lf 1144008871808499756) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1144024264971239496) (lf 15638241477) (lf 15638241477)) (node (lf 1148555360443678910) (lf 1130512371275055172) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 59926672416781) (lf 107215269298240) (lf 118758396526630) (lf 59926672416781)) (node (lf 42336231399437) (lf 95663149400110) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722662989) (lf 1080981565829988436) (lf 62129722662989) (lf 62129722662989)) (node (lf 3457327) (lf 1099009161364930670) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 7231790286609372577804) (lf 13355901063)) (node (lf 65424633258007) (lf 131948912214083) (lf 134153572876356) (lf 65424633258007)) (node (lf 135804116066455) (lf 9371954894725486215220) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 16845471756) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704687637) (lf 94563637682220) (lf 8559964871516177481748) (lf 5704687637)) (node (lf 8389140541) (lf 8264952087519248678956) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 918839882334961728) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957162926262) (lf 1130512369127571492) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99517413499013) (lf 107214463991860) (lf 8560181045397803286550) (lf 99517413499013)) (node (lf 1630279) (lf 7084360467899201519662) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 9372081006510169096264) (lf 7986798663) (lf 7986798663)) (node (lf 3514795) (lf 16845930564) (lf 3514795) (lf 3514795))) (node (node (lf 26941189316623) (lf 1144019869408149568) (lf 1044942872669356080) (lf 26941189316623)) (node (lf 130305886822541) (lf 9371909855430677545006) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 9298167937122211463254) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 8559919828922833928200) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3473723) (lf 7231790284410349322248) (lf 90117)) (node (lf 61026049810447) (lf 109962102161480) (lf 118760543928368) (lf 61026049810447)) (node (lf 8707854107422429315212) (lf 9150666020136072118318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 9298276023513268551766) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 4899020805) (lf 3309923) (lf 82472767504396) (lf 4899020805)) (node (lf 11437512784544503480342) (lf 138549404860500) (lf 1098987168514834502) (lf 11437512784544503480342)) (node (lf 9076798002144061472918) (lf 7379562420672666271798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 85221681004558) (lf 2007157) (lf 2007157))) (node (node (lf 98966046916740) (lf 1008900880973791267) (lf 91269397528596) (lf 98966046916740)) (node (lf 8389107757) (lf 819749695416352812) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 9150503900445091135552) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 206716307161192) (lf 1071946881670430756) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 56628003266567) (lf 1008905283517022260) (lf 1071939182068891670) (lf 56628003266567)) (node (lf 127008023060679) (lf 7896017207143898185774) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 1117004865827618892) (lf 15638257863) (lf 15638257863)) (node (lf 3227913) (lf 1044943975603830854) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3211591) (lf 8707610875103090622472) (lf 1335443)) (node (lf 1071961176664227982) (lf 1144024269602144328) (lf 16509747248) (lf 1071961176664227982)) (node (lf 62127843434569) (lf 7379562419573154644020) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 130852286586990) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3020005381) (lf 3277173) (lf 891789697402585100) (lf 3020005381)) (node (lf 9076653869361651925142) (lf 1144031964036055126) (lf 134154915053648) (lf 9076653869361651925142)) (node (lf 1007711) (lf 918834384776822838) (lf 1007711) (lf 1007711)) (node (lf 139104664576181) (lf 698140415546802196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117659959222406) (lf 819750800632234030) (lf 8707745989688981749780) (lf 117659959222406)) (node (lf 8523341879) (lf 7527172396562072010796) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 8265105220901695832128) (lf 1925349) (lf 1925349)) (node (lf 1024123) (lf 11141341222) (lf 1024123) (lf 1024123))) (node (node (lf 15637880999) (lf 100060793167926) (lf 118758262046756) (lf 15637880999)) (node (lf 57729259970569) (lf 9371765740242601426990) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 9371954907919625748556) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 138004682096720) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 8707745983091911983112) (lf 11074084997)) (node (lf 16308953267) (lf 1135019269370642508) (lf 15570763880) (lf 16308953267)) (node (lf 16309182611) (lf 9371846808334429126708) (lf 16309182611) (lf 16309182611)) (node (lf 1144046262788374702) (lf 1130481581190922252) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5301985295) (lf 3506557) (lf 828744804337893390) (lf 5301985295)) (node (lf 499763) (lf 1117024662070427760) (lf 15839461484) (lf 499763)) (node (lf 9224371956932425629850) (lf 1008906378532257846) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511255) (lf 1130534358286712852) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 157234323701774) (lf 107214061338670) (lf 9003056024455457079316) (lf 157234323701774)) (node (lf 175926223028272) (lf 963864884029276204) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852597349) (lf 918844280784126024) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054572732) (lf 2056240) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11611234443) (lf 900825483422752832) (lf 127554355527716) (lf 11611234443)) (node (lf 1044945627757707400) (lf 9150485876150976970798) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 109412288176133265261412394) (lf 1080987063388209230) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3227943) (lf 1130533264412213352) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 14496628744) (lf 2617434119)) (node (lf 101716973625493) (lf 138546787237955) (lf 1098986069003206724) (lf 101716973625493)) (node (lf 12618104422856248573974) (lf 1116991671688134708) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 132507192107241) (lf 118757658820620) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 127552879132686) (lf 14161207443)) (node (lf 1466539) (lf 8264925065921484406828) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 9372062982216054931510) (lf 1826911) (lf 1826911)) (node (lf 140204310421719) (lf 1130534358420930582) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1351717) (lf 864790088998453300) (lf 118759605059606) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9371909854331165917228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1135017065582329928) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 1044942876092203076) (lf 3187075) (lf 3187075))) (node (node (lf 130303739076749) (lf 1008911876090257472) (lf 8707908129171172032550) (lf 130303739076749)) (node (lf 59929625468997) (lf 1144009971320078382) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792429613) (lf 1117015860944044116) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309873) (lf 16846274670) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 8559955857719852957704) (lf 1106053)) (node (lf 91277957880799342247591950) (lf 109956800512067) (lf 13288128560) (lf 91277957880799342247591950)) (node (lf 61028331806735) (lf 9372062977818008420398) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 9298240000213807661152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13490004101) (lf 3228009) (lf 90169349013516) (lf 13490004101)) (node (lf 105015777091735) (lf 139648916504660) (lf 1108004268877463622) (lf 105015777091735)) (node (lf 136903762043081) (lf 8265006136212335362102) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727597867109) (lf 891797947900542990) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 188423) (lf 1080958479508570156) (lf 1098959680723877908) (lf 188423)) (node (lf 16980123837) (lf 9297978762848117375020) (lf 16980123837) (lf 16980123837)) (node (lf 193520556802128) (lf 963875879145553984) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775456473) (lf 16845668388) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88859811120685952352403462) (lf 1116991674574110772) (lf 1071975468637208598) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 9297969756748374245422) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 1008918473160163404) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 1130537660177088582) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3375433) (lf 1071931485487235080) (lf 872488965)) (node (lf 62126769446959) (lf 112155823800387) (lf 1062957276547874884) (lf 62126769446959)) (node (lf 62128917192781) (lf 7896071253637961613364) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438094895) (lf 747682759421771784) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11610988683) (lf 3277175) (lf 118756651696140) (lf 11610988683)) (node (lf 106115288719541) (lf 1080987063388209219) (lf 1071984262045827152) (lf 106115288719541)) (node (lf 1810643) (lf 8855355989767643299894) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 747682760227078164) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 153933104447496) (lf 878307492130979886) (lf 8560181044298291658772) (lf 153933104447496)) (node (lf 12953575607) (lf 8265042159511796252716) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 9371909865326282195008) (lf 1925351) (lf 1925351)) (node (lf 2072827) (lf 108862053597232) (lf 2072827) (lf 2072827))) (node (node (lf 15637717129) (lf 963870386754863158) (lf 7305793448880598712356) (lf 15637717129)) (node (lf 119310502125765) (lf 7896071250339426730030) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257865) (lf 9372081008709192351820) (lf 15638257865) (lf 15638257865)) (node (lf 3440927) (lf 138005219033168) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3227987) (lf 972886380290555912) (lf 13221601413)) (node (lf 64324987412517) (lf 5637783619) (lf 16376070260) (lf 64324987412517)) (node (lf 12544308438262509879364) (lf 8265060178308352278580) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856946281) (lf 1130485979237498892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95667109314694) (lf 3408255) (lf 91268994875406) (lf 95667109314694)) (node (lf 1007679) (lf 1135043456478969976) (lf 130857453863016) (lf 1007679)) (node (lf 8389402717) (lf 8265105215404137693238) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162455) (lf 10403086356) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1288081174635397134) (lf 1008901980485607470) (lf 828752501456273430) (lf 1288081174635397134)) (node (lf 106115624304824) (lf 1135001672419491884) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 9371864833728054919240) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902529118) (lf 14497022107) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8633859947400709554314) (lf 918841539252813888) (lf 11140464678) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 918829987132964910) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1117024657037197390) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 15570526312) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 129751499767816) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 117653516222499) (lf 1062968272469459012) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 8855401024664405458996) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175186156) (lf 1071941932861472780) (lf 16175186156) (lf 16175186156))) (node (node (lf 3556941843) (lf 900814494413422636) (lf 6124994653782087483412) (lf 3556941843)) (node (lf 2056363) (lf 9371729710346070769708) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 900825484228100160) (lf 794719) (lf 794719)) (node (lf 140204310323383) (lf 16845553686) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414894044026257412) (lf 918833290969448500) (lf 7305793441184017317910) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 9371954890327439704108) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 9298122893429356281928) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 1130534361507938372) (lf 3293443) (lf 3293443))) (node (node (lf 1062944631225090188) (lf 1080971125838446656) (lf 12348686384) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 1116988373153251374) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623227781164) (lf 1135039055815114836) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3375413) (lf 16846323828) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 828744803935240200) (lf 1597573)) (node (lf 131403384971431) (lf 1008916274136809507) (lf 130849266335792) (lf 131403384971431)) (node (lf 100949364644900102929465414) (lf 819754093462863924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368015970476) (lf 9372081019704308629600) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9597722763) (lf 3195245) (lf 118756651433996) (lf 9597722763)) (node (lf 100617327796375) (lf 1008923977362178134) (lf 127556637229126) (lf 100617327796375)) (node (lf 136354006221000) (lf 9371810780636921724982) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329300533) (lf 118757658837006) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3691175955) (lf 1135001675037114412) (lf 101165002522644) (lf 3691175955)) (node (lf 1135012671898681516) (lf 864785691690139692) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 843877) (lf 1135012667535769664) (lf 843877) (lf 843877)) (node (lf 136905641238713) (lf 891803996086911014) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15503646887) (lf 1144013272338382900) (lf 127553416003606) (lf 15503646887)) (node (lf 44535120453701) (lf 7527091332868290822190) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 1144026463994544204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408153) (lf 13288562758) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3440973) (lf 101164197216264) (lf 1409392645)) (node (lf 1369155863667154988) (lf 1008918473160097859) (lf 13289062470) (lf 1369155863667154988)) (node (lf 12396716473473078771788) (lf 9298023803242437673012) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 140203907735783) (lf 85221278613512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13758734477) (lf 3539321) (lf 9395896332) (lf 13758734477)) (node (lf 136902151184567) (lf 1135030262339436640) (lf 1071986461069115472) (lf 136902151184567)) (node (lf 1827027) (lf 100061195911222) (lf 1827027) (lf 1827027)) (node (lf 1117027414004498612) (lf 882790749048438804) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1269907) (lf 900827139535339566) (lf 1062930883168305172) (lf 1269907)) (node (lf 17114325175) (lf 9371846803936382615596) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 9371954901322555981888) (lf 1990891) (lf 1990891)) (node (lf 2072701) (lf 16846094384) (lf 2072701) (lf 2072701))) (node (node (lf 127554490237064) (lf 1008913531129298998) (lf 8560181053094384680996) (lf 127554490237064)) (node (lf 119310502125705) (lf 9298023799943902789678) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712016101) (lf 136347495596110) (lf 16712016101) (lf 16712016101)) (node (lf 3178789) (lf 127557845606504) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3391829) (lf 108860778528776) (lf 1105927)) (node (lf 11363716799950764785700) (lf 117653516173379) (lf 8707755023276515573828) (lf 11363716799950764785700)) (node (lf 102762974726246480931749908) (lf 963869282075787316) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913457) (lf 85221546786828) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155209) (lf 3539327) (lf 107761669537806) (lf 1155209)) (node (lf 1548467) (lf 1144052852273938499) (lf 135255903092846) (lf 1548467)) (node (lf 761941) (lf 9371909859828724056118) (lf 761941) (lf 761941)) (node (lf 136905775538391) (lf 85222217875478) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 303139) (lf 1080971124630487086) (lf 91269531746326) (lf 303139)) (node (lf 680003) (lf 1080958476085788716) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1080973869248528456) (lf 6778560549) (lf 6778560549)) (node (lf 115457101795695841518534718) (lf 135252279517302) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 59926403964941) (lf 105558753935395) (lf 107763280150566) (lf 59926403964941)) (node (lf 15772246155) (lf 9150503890549486485550) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930667) (lf 1144050653250650190) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506477) (lf 1130537662727225452) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 5534689831825006821388) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 123156241842260) (lf 127556503011396) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 8855446060660679245876) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852679251) (lf 1107970729880502284) (lf 7852679251) (lf 7852679251))) (node (node (lf 696341) (lf 94568939372588) (lf 7305586274501646270484) (lf 696341)) (node (lf 4362575925) (lf 810742496161595436) (lf 4362575925) (lf 4362575925)) (node (lf 8523604047) (lf 9150485886046581620800) (lf 8523604047) (lf 8523604047)) (node (lf 9372063017957968363702) (lf 101166076878884) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12148056197) (lf 107214463942708) (lf 8781532967083465801750) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 9372062976718496792620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 9371954905720602493000) (lf 7986864231) (lf 7986864231)) (node (lf 3416479) (lf 1130538759554515012) (lf 3416479) (lf 3416479))) (node (node (lf 1433647) (lf 1135012670153392192) (lf 891820483057057840) (lf 1433647)) (node (lf 130305886871693) (lf 8855401021365870575662) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 1144052852273938516) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522869) (lf 630578717843881992) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 8707601867903835865096) (lf 1597575)) (node (lf 855780147877691534) (lf 1117002669690388552) (lf 1769520) (lf 855780147877691534)) (node (lf 44535523156041) (lf 8855256909476329340980) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856897071) (lf 9372081032898448162936) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7453250302387237781643) (lf 3244399) (lf 1062950676525318156) (lf 7453250302387237781643)) (node (lf 135802505322663) (lf 1117010363385823299) (lf 135253218738246) (lf 135802505322663)) (node (lf 761939) (lf 8265042165009354391606) (lf 761939) (lf 761939)) (node (lf 112434528969722038816768052) (lf 1130534357884059662) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 100065692762246) (lf 810743593928343587) (lf 7305793440084505690132) (lf 100065692762246)) (node (lf 532543) (lf 8855301941074556616748) (lf 532543) (lf 532543)) (node (lf 876647) (lf 1080969471202066496) (lf 876647) (lf 876647)) (node (lf 1121531563521933496) (lf 1062940781927301158) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416508069) (lf 878307492667850806) (lf 134150485868566) (lf 12416508069)) (node (lf 44535120453641) (lf 8264961095818015064110) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 9371909871923351961676) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375389) (lf 127553751547984) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 7305793433487435923464) (lf 4630683653)) (node (lf 12282405043) (lf 1117004868713644108) (lf 130854232637520) (lf 12282405043)) (node (lf 5839167571) (lf 900818887158333492) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 1071941932593037320) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3154239499) (lf 3391869) (lf 127552744914956) (lf 3154239499)) (node (lf 16711622837) (lf 1144037459110920259) (lf 16509747280) (lf 16711622837)) (node (lf 1728715) (lf 1116992771199713334) (lf 1728715) (lf 1728715)) (node (lf 69827109511283) (lf 85222083919892) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 156136825651220) (lf 95668451000366) (lf 1044953870738718740) (lf 156136825651220)) (node (lf 1441187619047702576) (lf 8855355984270085161004) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 9298276011418640646208) (lf 1990819) (lf 1990819)) (node (lf 114852565098911132447113276) (lf 130852286480432) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400875) (lf 1135014320695902262) (lf 1044953871812460580) (lf 1400875)) (node (lf 128106595131529) (lf 900815588623450158) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 1080981565829988430) (lf 16175145161) (lf 16175145161)) (node (lf 3309861) (lf 138005085618292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 1071931485487497224) (lf 4764803079)) (node (lf 134702591025331) (lf 131954482479182) (lf 118760409792580) (lf 134702591025331)) (node (lf 65426780905495) (lf 1144013269854961716) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722499121) (lf 891797947766325260) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570224147) (lf 878297596391964716) (lf 108861181181966) (lf 5570224147)) (node (lf 1564851) (lf 7379481350381815316524) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 9371954895824997842998) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672183) (lf 1130512368188047382) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351843) (lf 1144009973803499566) (lf 10066722838) (lf 1351843)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 963880277192114248) (lf 15638241445) (lf 15638241445)) (node (lf 1148555360443547838) (lf 107762542051396) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 59926403915789) (lf 963875884313002048) (lf 1071947978161913894) (lf 59926403915789)) (node (lf 59928551710733) (lf 1008901980485697582) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 1117010363385823316) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506479) (lf 1130537662861443182) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 666609716033650700) (lf 13356032135)) (node (lf 65424633159703) (lf 131954482479188) (lf 118760544010310) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 9150666023434607001652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662515) (lf 698139315632504846) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966046916740) (lf 107213927120940) (lf 82473304375316) (lf 98966046916740)) (node (lf 4094074925) (lf 8855247897879028072492) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 918839882737614912) (lf 17114603743) (lf 17114603743)) (node (lf 9372058511608756486326) (lf 118758262923300) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229502117) (lf 963869287243235380) (lf 108861718052886) (lf 125906229502117)) (node (lf 47834058006599) (lf 7379508373079091216430) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 112155823816780) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 108862053679174) (lf 3547567) (lf 3547567))) (node (node (lf 61026184060967) (lf 1144019866924638272) (lf 1062957271447273520) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 8855446057362144362542) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823949) (lf 9371954913417183887446) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506487) (lf 8707493781512778776584) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 7305577260705321746440) (lf 90119)) (node (lf 34637770711055) (lf 109956397858883) (lf 1044943972181000240) (lf 34637770711055)) (node (lf 1062970472097415308) (lf 9298239972726016966702) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127590605) (lf 9372062999808240975958) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1188989884648439812) (lf 3342691) (lf 828752500785184780) (lf 1188989884648439812)) (node (lf 101717107957927) (lf 138546787287107) (lf 1107994367903793222) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 864791189248278582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867123) (lf 101165472792590) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12080816260) (lf 1008900885470511148) (lf 101165002260500) (lf 12080816260)) (node (lf 1024061) (lf 7896026213243641315372) (lf 1024061) (lf 1024061)) (node (lf 193520556818524) (lf 9298077853035035983936) (lf 193520556818524) (lf 193520556818524)) (node (lf 206716307144808) (lf 1098968479434702884) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10846928735012479320070) (lf 1008905279020490804) (lf 1098960780235767830) (lf 10846928735012479320070)) (node (lf 118210990497927) (lf 8264952088618760306734) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 1135019264605536332) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 1062958374113345606) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3227975) (lf 91268592222216) (lf 1597587)) (node (lf 8781505959233624260750) (lf 112161125417036) (lf 891820490707484740) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 7527136372163099492404) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438324271) (lf 698134917183275016) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5167489029) (lf 3309941) (lf 8560181039900245147660) (lf 5167489029)) (node (lf 9076626847213796245654) (lf 1144031961552699459) (lf 135254426697808) (lf 9076626847213796245654)) (node (lf 680011) (lf 918834385179476022) (lf 680011) (lf 680011)) (node (lf 139104933028069) (lf 675621316220600340) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 963870385950048390) (lf 878301994572759086) (lf 107762072190996) (lf 963870385950048390)) (node (lf 516143) (lf 900814488709169196) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 8855401031261475225664) (lf 1990885) (lf 1990885)) (node (lf 1040507) (lf 16845684774) (lf 1040507) (lf 1040507))) (node (node (lf 15637733513) (lf 107214598160438) (lf 11006246948) (lf 15637733513)) (node (lf 57729796874249) (lf 7379562416274619760686) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 9150666036628746534988) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522845) (lf 134150821412944) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 9002893888271801679880) (lf 13221568645)) (node (lf 16308920467) (lf 1144026466477916236) (lf 1071986466035187820) (lf 16308920467)) (node (lf 1089988771729391762) (lf 918833285265195060) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1144046262788341934) (lf 698139315498287116) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9961593105863866925062) (lf 3539325) (lf 82472901722126) (lf 9961593105863866925062)) (node (lf 1007677) (lf 1135039058432458864) (lf 15973679214) (lf 1007677)) (node (lf 1810525) (lf 1080963973643927606) (lf 1810525) (lf 1810525)) (node (lf 69827109511223) (lf 1098963531162615828) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 157236471185422) (lf 963865988708352046) (lf 127553281785876) (lf 157236471185422)) (node (lf 175926223011888) (lf 1008900880974069804) (lf 175926223011888) (lf 175926223011888)) (node (lf 7047258181) (lf 8265060189303468556360) (lf 7047258181) (lf 7047258181)) (node (lf 1139548160517701820) (lf 107764488822852) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15772000427) (lf 900827140743299136) (lf 129753378816036) (lf 15772000427)) (node (lf 1044953874296258696) (lf 9298059828740921819182) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 1117015860944044110) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 1071984265065775208) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 8707908112678497615880) (lf 4764917767)) (node (lf 134702591025317) (lf 138551552344142) (lf 1107993268392165444) (lf 134702591025317)) (node (lf 119311441748167) (lf 1135006070466052148) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990184) (lf 1044920335097200652) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7748434236364146507923) (lf 864785690951942188) (lf 129751902421006) (lf 7748434236364146507923)) (node (lf 1466523) (lf 8855220876281263800364) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 9372080996614564446262) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421687) (lf 1107970730551590934) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10773132750418740527108) (lf 878307492533633076) (lf 1044936278686892054) (lf 10773132750418740527108)) (node (lf 97926681115941660810297348) (lf 8855446056262632734764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1144024264971288648) (lf 16443547813) (lf 16443547813)) (node (lf 3195139) (lf 1062957274601717828) (lf 3195139) (lf 3195139))) (node (node (lf 130304812884109) (lf 1008913531800387648) (lf 127554489745446) (lf 130304812884109)) (node (lf 59928551661581) (lf 963865983540953134) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1135030259721961556) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326257) (lf 1108019659154571380) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 9076464691784659927048) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 109964249694280) (lf 14496170032) (lf 91277957943850287122169870)) (node (lf 43435743043599) (lf 9372080992216517935150) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368016167116) (lf 9372026976508780085344) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1646729) (lf 3309929) (lf 101164465389580) (lf 1646729)) (node (lf 135802505339063) (lf 139646433132611) (lf 14497136710) (lf 135802505339063)) (node (lf 136904298930377) (lf 8855301946572114755638) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727597867093) (lf 1130512367651176462) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 450583) (lf 1080971124496269356) (lf 9932505108) (lf 450583)) (node (lf 12685058221) (lf 9371765739143089799212) (lf 12685058221) (lf 12685058221)) (node (lf 15101321433) (lf 1008911876090347584) (lf 15101321433) (lf 15101321433)) (node (lf 136905775456441) (lf 91269867372582) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282355879) (lf 1135006073083625524) (lf 1108004265656238102) (lf 12282355879)) (node (lf 8486466154191170060422) (lf 9371756733043346669614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 1080976068271833164) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 1107994370387132486) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3408201) (lf 9127198728) (lf 1409359877)) (node (lf 62126769446957) (lf 112163272949836) (lf 1107993272821661764) (lf 62126769446957)) (node (lf 62128917192777) (lf 8265006135112823734324) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 85221278351368) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13758472331) (lf 3342711) (lf 1062926485121794060) (lf 13758472331)) (node (lf 12416639157) (lf 1080987068958376032) (lf 1099005860212703312) (lf 12416639157)) (node (lf 1810635) (lf 9150503894947532996662) (lf 1810635) (lf 1810635)) (node (lf 1135043461982863588) (lf 85222083657748) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 18790662164) (lf 900815587817930787) (lf 108861583835156) (lf 18790662164)) (node (lf 12953575599) (lf 8855337969871575646252) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 8855446067257749012544) (lf 1990887) (lf 1990887)) (node (lf 2089211) (lf 138001997414448) (lf 2089211) (lf 2089211))) (node (node (lf 15637880969) (lf 1008906378532012067) (lf 972885282657959972) (lf 15637880969)) (node (lf 128106595147973) (lf 8265006131814288850990) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 117653516222542) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473695) (lf 1269840) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3293523) (lf 8560181037701221892104) (lf 11074183301)) (node (lf 64324987412501) (lf 13086916686) (lf 891820483728162884) (lf 64324987412501)) (node (lf 12544200348022960848916) (lf 8855355988668131672116) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856946257) (lf 738675560435449868) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9597722761) (lf 3441023) (lf 78070694674446) (lf 9597722761)) (node (lf 417835) (lf 1135043458626453624) (lf 135255500439656) (lf 417835)) (node (lf 794717) (lf 8855401025763917086774) (lf 794717) (lf 794717)) (node (lf 69826975031351) (lf 16845537300) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1843393) (lf 1008913530592428078) (lf 90170020102166) (lf 1843393)) (node (lf 565315) (lf 1144008871808450604) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 109956800561224) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544902529086) (lf 127555698122856) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1417261) (lf 105564055650368) (lf 882806693175001126) (lf 1417261)) (node (lf 7181279307) (lf 7896125293534955274286) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 1135039055815114830) (lf 16040943787) (lf 16040943787)) (node (lf 3375405) (lf 16846225512) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 130851011411976) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 117658683621460) (lf 14497120324) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 9150548929844295155764) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175186152) (lf 1130534357749841932) (lf 16175186152) (lf 16175186152))) (node (node (lf 5704425491) (lf 900827139401121836) (lf 675621311187435540) (lf 5704425491)) (node (lf 2056347) (lf 6715425585324827770924) (lf 2056347) (lf 2056347)) (node (lf 6376054863) (lf 7896107289032050409536) (lf 6376054863) (lf 6376054863)) (node (lf 140204310192311) (lf 747687708499165220) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12148121765) (lf 918841538447507508) (lf 882787995705966614) (lf 12148121765)) (node (lf 125907571875973) (lf 9150666019036560490540) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 9371909869724328706120) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 1098986071620747332) (lf 3318163) (lf 3318163))) (node (node (lf 1062952877763674252) (lf 1116998268757737507) (lf 14497022000) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 1135002771931168814) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091627) (lf 1144046255204073556) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391797) (lf 16510050422) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 7305586267904576503816) (lf 1138823)) (node (lf 131403384971407) (lf 1008916280780783688) (lf 655408) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 819754093865517108) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 9298276037806919712880) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624254603) (lf 3244397) (lf 9395634188) (lf 13624254603)) (node (lf 135801968418983) (lf 1080981569252753494) (lf 129755660517446) (lf 135801968418983)) (node (lf 1117015867454570696) (lf 900819986267308086) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727329169461) (lf 1044920335231418382) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 1135014320024813612) (lf 118759605043220) (lf 5838921751)) (node (lf 1564735) (lf 864785692092792876) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 1144019866924728384) (lf 876645) (lf 876645)) (node (lf 136905641107641) (lf 91269867634726) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 100617059360903) (lf 1144021519816441908) (lf 129752439291926) (lf 100617059360903)) (node (lf 57729259987013) (lf 819750794927980590) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 8265105227498765598796) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 16845946950) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 1044936277747367944) (lf 2483134469)) (node (lf 1466419) (lf 1008918479804039244) (lf 14497022032) (lf 1466419)) (node (lf 12396716473473078771784) (lf 9371810779537410097204) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192058031) (lf 1044920334828765192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835717) (lf 3187075) (lf 1044953870201847820) (lf 112711552835717)) (node (lf 16711622839) (lf 1135030259721961539) (lf 15838576720) (lf 16711622839)) (node (lf 1827019) (lf 963870381587415094) (lf 1827019) (lf 1827019)) (node (lf 1135041812513980596) (lf 1130511268542185492) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269899) (lf 918829992434565166) (lf 1098959680724140052) (lf 1269899)) (node (lf 17114325167) (lf 918828887218683948) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 9150666030031676768320) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675347516) (lf 127553751547952) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1044936279761125512) (lf 1116992774085738550) (lf 8707755005684329529380) (lf 1044936279761125512)) (node (lf 128106595147913) (lf 9371810776238875213870) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 138546787287118) (lf 15638241481) (lf 15638241481)) (node (lf 3195173) (lf 138004548747372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 118756383260680) (lf 1006706695)) (node (lf 11363716799950764785684) (lf 117660831105102) (lf 9002902928456405270596) (lf 11363716799950764785684)) (node (lf 12544308438262509764628) (lf 1008905279020580916) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129856716849) (lf 137998104920076) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9530605704) (lf 100066497421366) (lf 891790796914212878) (lf 9530605704)) (node (lf 1548459) (lf 1144052856904466556) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 8855446061760190873654) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538359) (lf 882790749182656534) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 319523) (lf 1116988376039227438) (lf 101165136478230) (lf 319523)) (node (lf 1614019) (lf 1116987273641623596) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1117002666804363336) (lf 15906709733) (lf 15906709733)) (node (lf 140204310388927) (lf 2056376) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 26941055082509) (lf 105564055699520) (lf 891803991053746214) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 9298077843139431333934) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478797) (lf 1144052852273938510) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359023) (lf 15838961772) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 6051198665889813790732) (lf 13355835527)) (node (lf 9002857885867424645268) (lf 123151745450051) (lf 129755526299716) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 9150593965840568942644) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896979) (lf 1130538755796418572) (lf 7986896979) (lf 7986896979))) (node (node (lf 5704687637) (lf 107213927071788) (lf 675621313334919188) (lf 5704687637)) (node (lf 4362575917) (lf 810742496564248620) (lf 4362575917) (lf 4362575917)) (node (lf 778319) (lf 9298059838636526469184) (lf 778319) (lf 778319)) (node (lf 9372063017957968232630) (lf 882795697320525860) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15369412773) (lf 98966985932852) (lf 107762206408726) (lf 15369412773)) (node (lf 1026930679425286276) (lf 9372080991117006307372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 9298239987019668127816) (lf 7449927751) (lf 7449927751)) (node (lf 3449251) (lf 13154607172) (lf 3449251) (lf 3449251))) (node (node (lf 26941189349415) (lf 1135012667535679552) (lf 107757508788272) (lf 26941189349415)) (node (lf 130306960629957) (lf 9150548926545760272430) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 8855446079352376918102) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359031) (lf 630578719991365640) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 90169080578056) (lf 1204363)) (node (lf 1071961176664260774) (lf 1117002671837872200) (lf 15570108464) (lf 1071961176664260774)) (node (lf 53331750412365) (lf 9150404814656219037748) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 90170356359204) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155085) (lf 3285391) (lf 972885281047347212) (lf 1155085)) (node (lf 135801968320663) (lf 1117010368419266646) (lf 127557845188688) (lf 135801968320663)) (node (lf 761931) (lf 8855337975369133785142) (lf 761931) (lf 761931)) (node (lf 112434676557187076642734132) (lf 1107970730014720014) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 117657878806662) (lf 810743601377476654) (lf 882786896194338836) (lf 117657878806662)) (node (lf 8523358271) (lf 9150449846254446313516) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 1116998268757901376) (lf 843843) (lf 843843)) (node (lf 1121531563521802424) (lf 1071947981182058534) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11208532105) (lf 900827140072210486) (lf 135249997512726) (lf 11208532105)) (node (lf 57729259986953) (lf 8855256906177794457646) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 8855446073854818779212) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391773) (lf 129752774836304) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 882780299124572168) (lf 4630814725)) (node (lf 12148170899) (lf 1117004870861127756) (lf 134152767570000) (lf 12148170899)) (node (lf 102158438002440724053245970) (lf 8265042163909842763828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1144046262788374758) (lf 10402988040) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5301723147) (lf 3416479) (lf 129751768203276) (lf 5301723147)) (node (lf 16711688377) (lf 1144037463741677664) (lf 1071984269159415912) (lf 16711688377)) (node (lf 1728667) (lf 1135007169977630774) (lf 1728667) (lf 1728667)) (node (lf 66528440377431) (lf 118757658886164) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 156136825651212) (lf 107214061289518) (lf 1098997066267262996) (lf 156136825651212)) (node (lf 1441187619047702576) (lf 9150503889449974857772) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 9372062987713613070400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104664527037) (lf 138004682096688) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3154485291) (lf 1144014371850010678) (lf 1062968270321975332) (lf 3154485291)) (node (lf 128107668906121) (lf 7896107279136445759534) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712016073) (lf 1117010363385823310) (lf 16712016073) (lf 16712016073)) (node (lf 3326245) (lf 1769595) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 1098953083654373384) (lf 1543626759)) (node (lf 134702322573477) (lf 136350381572174) (lf 1044942872669454404) (lf 134702322573477)) (node (lf 12617996332616565440534) (lf 963869282075836468) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 62129454063665) (lf 1130512367516958732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 810742494416699427) (lf 1044913185855504398) (lf 10134659219)) (node (lf 1564843) (lf 7527055302971760164908) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 9150666024534118629430) (lf 16980386013) (lf 16980386013)) (node (lf 136905775440087) (lf 85222218137622) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1368227) (lf 1144021519413788718) (lf 882806692101259286) (lf 1368227)) (node (lf 1613893) (lf 8855401020266358947884) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1008916274136907848) (lf 16443613413) (lf 16443613413)) (node (lf 1148555359906676926) (lf 138001863278660) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 90673421238059478307651620) (lf 963875879145463872) (lf 11140726822) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 1080959575597367342) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 1135024762163740756) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178801) (lf 1108016360619688046) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 972858892767887372) (lf 7305658333200028598407)) (node (lf 11437260579116744491030) (lf 136347495596067) (lf 1044943972181082182) (lf 11437260579116744491030)) (node (lf 8191327264458147414166) (lf 9298239976024551850036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 698140415144149006) (lf 16577880275) (lf 16577880275))) (node (node (lf 10000416900) (lf 963864884028997667) (lf 972867689397911572) (lf 10000416900)) (node (lf 499765) (lf 9297969755648862617644) (lf 499765) (lf 499765)) (node (lf 17114587351) (lf 7896125303430559924288) (lf 17114587351) (lf 17114587351)) (node (lf 2039929) (lf 1044925283906158628) (lf 2039929) (lf 2039929))) (node (node (lf 125905692565637) (lf 963869282075697204) (lf 118757322784790) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 7527082325669036064814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 963882476215320652) (lf 6912794663) (lf 6912794663)) (node (lf 3383707) (lf 138001997496390) (lf 3383707) (lf 3383707))) (node (node (lf 61026184060943) (lf 1144021520621748288) (lf 1071964470836232240) (lf 61026184060943)) (node (lf 990904631520952460) (lf 9150593962542034059310) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823917) (lf 9150666042126304673878) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359035) (lf 78074452492296) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548871) (lf 3522875) (lf 666607517010395144) (lf 548871)) (node (lf 61026049777679) (lf 109964249645128) (lf 1062958370958917680) (lf 61026049777679)) (node (lf 61028331806791) (lf 9372026949020989390894) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590573) (lf 9372081014206750490710) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1122439) (lf 3178857) (lf 7305649320498383061004) (lf 1122439)) (node (lf 135802102669491) (lf 138551552344148) (lf 13288210502) (lf 135802102669491)) (node (lf 123709622509769) (lf 864791189650931766) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528306159701) (lf 882790748645785614) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237015) (lf 1008900880973979692) (lf 81369229557780) (lf 1237015)) (node (lf 12953559221) (lf 8264961094718503436332) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 9371864829330008408128) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554793) (lf 1107975678689460260) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10847144907794593103878) (lf 1008913530995081268) (lf 10066984982) (lf 10847144907794593103878)) (node (lf 1035945575462789314) (lf 8855247898978539700270) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 1144026463994495052) (lf 16577847527) (lf 16577847527)) (node (lf 3326217) (lf 1071965573368102982) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 74772159791112) (lf 7158066364012550996100)) (node (lf 35737416622125) (lf 112163272900684) (lf 107764488208452) (lf 35737416622125)) (node (lf 53331750395977) (lf 864790089736650804) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 698139315229851656) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5167751181) (lf 3342709) (lf 8707754992490189996044) (lf 5167751181)) (node (lf 9076653869361651826838) (lf 1144031966183538774) (lf 1769552) (lf 9076653869361651826838)) (node (lf 12765696389844770111562) (lf 7896125297933001785398) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104933028021) (lf 738675560972320788) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1543675913) (lf 864786796906020910) (lf 891794095449096212) (lf 1543675913)) (node (lf 8523341871) (lf 900814489111822380) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 9150548936441364922432) (lf 1876163) (lf 1876163)) (node (lf 1007731) (lf 107762541953072) (lf 1007731) (lf 1007731))) (node (node (lf 12416491657) (lf 100066497560630) (lf 1062950678135930916) (lf 12416491657)) (node (lf 12101532530700077023300) (lf 864786791201767470) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16175145191) (lf 9372026965513663807564) (lf 16175145191) (lf 16175145191)) (node (lf 3359007) (lf 138005084799056) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 107761266884616) (lf 10000375941)) (node (lf 8929043885775664726162) (lf 1144026468625399884) (lf 15839199340) (lf 8929043885775664726162)) (node (lf 64327135158341) (lf 918833285667848244) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144045712696983726) (lf 666609718919331852) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222795) (lf 3359103) (lf 6125057700878335901710) (lf 11745222795)) (node (lf 516147) (lf 1135039060579942512) (lf 16376332404) (lf 516147)) (node (lf 6510321749) (lf 1135007169977679926) (lf 6510321749) (lf 6510321749)) (node (lf 66528440148023) (lf 1107970730417373204) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 157236471513110) (lf 963865983540813870) (lf 129752305074196) (lf 157236471513110)) (node (lf 12953575609) (lf 1080958476085739564) (lf 12953575609) (lf 12953575609)) (node (lf 7047258149) (lf 8855355999663247949896) (lf 7047258149) (lf 7047258149)) (node (lf 9335178535360133824700) (lf 108864000450630) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745452171) (lf 918839888039215168) (lf 130852890460196) (lf 11745452171)) (node (lf 1044953874296242312) (lf 9371846805035894243374) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726091) (lf 1135030259721961550) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 1099005862830047336) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 127552476479496) (lf 4765048839)) (node (lf 134702591025301) (lf 139646433083459) (lf 13153992772) (lf 134702591025301)) (node (lf 135804250415315) (lf 1144013269855010868) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507124990184) (lf 1062934733606715404) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1220629) (lf 878307491996762156) (lf 130851414065166) (lf 1220629)) (node (lf 2056371) (lf 9150368781461153497132) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 7527172407557188288576) (lf 6510338127) (lf 6510338127)) (node (lf 135805995245751) (lf 1130538756467507222) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10773348923200854310916) (lf 900818892459933748) (lf 1107986673470193686) (lf 10773348923200854310916)) (node (lf 97926681115943859833552900) (lf 9150593961442522431532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 8265105225299742343240) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 1130533261996294212) (lf 3219847) (lf 3219847))) (node (node (lf 846771849111306380) (lf 1080969474624847936) (lf 129753513033766) (lf 846771849111306380)) (node (lf 100344827939109294114947140) (lf 1008901980485746734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 1144037459110920276) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277107) (lf 1130538762775740532) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 81372987424776) (lf 1204357)) (node (lf 91277957943850287122137102) (lf 963880282359513160) (lf 127550328799280) (lf 91277957943850287122137102)) (node (lf 61028197556239) (lf 7084369478396991160372) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368016167084) (lf 9298276029010826690656) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1006739467) (lf 3342697) (lf 891789696731316236) (lf 1006739467)) (node (lf 101717107859607) (lf 139651063988308) (lf 8707908146763358076998) (lf 101717107859607)) (node (lf 123159866687688) (lf 9150449851752004452406) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727597867061) (lf 85221681266702) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 712727) (lf 1116987276527599660) (lf 882806691967041556) (lf 712727)) (node (lf 16980091061) (lf 7379562415175108132908) (lf 16980091061) (lf 16980091061)) (node (lf 15101305049) (lf 1080969471202017344) (lf 15101305049) (lf 15101305049)) (node (lf 136905775325369) (lf 101166211096614) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11745419399) (lf 1135006070465912884) (lf 14496743446) (lf 11745419399)) (node (lf 1035945575395639430) (lf 7084369475098456277038) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1117004865827668044) (lf 16577781927) (lf 16577781927)) (node (lf 3244303) (lf 1130538759688732742) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 882806691161735176) (lf 2483101701)) (node (lf 1369155862660497452) (lf 963882483530252364) (lf 13154844740) (lf 1369155862660497452)) (node (lf 12396644407632502292552) (lf 8855301945472603127860) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203907735787) (lf 882790748243132424) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11610988677) (lf 3424633) (lf 1071933684510752780) (lf 11610988677)) (node (lf 136901614297269) (lf 1117015860944044099) (lf 1108013059601662032) (lf 136901614297269)) (node (lf 2056413) (lf 9298077847537477845046) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513076) (lf 81372115238932) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 18790662152) (lf 900815593925050414) (lf 118757188567060) (lf 18790662152)) (node (lf 17114341567) (lf 9150485875051465343020) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 9150593972437638709312) (lf 1892547) (lf 1892547)) (node (lf 2056435) (lf 10402529328) (lf 2056435) (lf 2056435))) (node (node (lf 101166211170440) (lf 1008906383028650038) (lf 8560172045895129923620) (lf 101166211170440)) (node (lf 110514274869385) (lf 8855301942174068244526) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 123151745450062) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490079) (lf 1007696) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 8707754990291166740488) (lf 13221666949)) (node (lf 64324987297813) (lf 117653516173347) (lf 972886384317087812) (lf 64324987297813)) (node (lf 12544308438262509879316) (lf 9371864822732938641460) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856946225) (lf 1130493675819008012) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171597) (lf 3473791) (lf 9529851918) (lf 1171597)) (node (lf 11585104751533025017898) (lf 1144050655733727352) (lf 130857722298476) (lf 11585104751533025017898)) (node (lf 6241820749) (lf 9150548930943806783542) (lf 6241820749) (lf 6241820749)) (node (lf 113038991888536552793096246) (lf 738675561106538518) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1835200) (lf 1080959575597105187) (lf 7305658333195195957270) (lf 1835200)) (node (lf 581699) (lf 963864884029325356) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 963880277192065096) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902398014) (lf 129754721378412) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 26941055131685) (lf 105558351306816) (lf 101166210482214) (lf 26941055131685)) (node (lf 15772262603) (lf 8265060175009817395246) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1144046255204073550) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391789) (lf 1071986464089030764) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 134149546344456) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 117653516222531) (lf 8707908145663846449220) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 9298122882434240004148) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175169768) (lf 1098963530625744908) (lf 16175169768) (lf 16175169768))) (node (node (lf 172037) (lf 918828892922937388) (lf 828744804740546580) (lf 172037)) (node (lf 9224227824150015983770) (lf 7379508371979579588652) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 8265042170506912530496) (lf 8523604055) (lf 8523604055)) (node (lf 135805189939383) (lf 90170355744804) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11611185285) (lf 98961281417251) (lf 8560172038198548529174) (lf 11611185285)) (node (lf 1026932878649893058) (lf 9298239971626505338924) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274567) (lf 9150593976835685220424) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 1130537660042870852) (lf 3326211) (lf 3326211))) (node (node (lf 8707709974640019669132) (lf 1116998271643877440) (lf 129754720993328) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 1144009971320127534) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 1135043453861691476) (lf 132507057873101) (lf 132507057873101)) (node (lf 3424565) (lf 16846340214) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8707538817509052563464) (lf 1204359)) (node (lf 105015105872015) (lf 1080973872671359048) (lf 127557845188656) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 7896026217641687826484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007367613317292) (lf 9372063014101892137072) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11476787339) (lf 3309933) (lf 882806691430170636) (lf 11476787339)) (node (lf 135801968418967) (lf 1080981571400237142) (lf 130855172161606) (lf 135801968418967)) (node (lf 136354476007624) (lf 900819986669961270) (lf 136354476007624) (lf 136354476007624)) (node (lf 112434676557187077582389300) (lf 1062934733740933134) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 118209782145171) (lf 1144008874291871788) (lf 1071957876316946452) (lf 118209782145171)) (node (lf 4362592311) (lf 7896071249239915102252) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 963875879145603136) (lf 942181) (lf 942181)) (node (lf 136904835801273) (lf 118758397141030) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 127005875364007) (lf 864791194952532022) (lf 9003083047152732979222) (lf 127005875364007)) (node (lf 40136939708425) (lf 819750795330633774) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 8855401037858544992332) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473689) (lf 14496784464) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 1062950676256882696) (lf 4630618117)) (node (lf 3691421747) (lf 1080976071694614604) (lf 127555697705040) (lf 3691421747)) (node (lf 12396716473473078755400) (lf 7527172400960118521908) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735727) (lf 1062934733338279944) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918828891447050372) (lf 3219847) (lf 1062968268711362572) (lf 918828891447050372)) (node (lf 12953526453) (lf 1135030264486920288) (lf 15972810832) (lf 12953526453)) (node (lf 2056415) (lf 1008906378532208694) (lf 2056415) (lf 2056415)) (node (lf 1135043461982748852) (lf 891797948303196180) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 156134677839884) (lf 918841538044854318) (lf 1107966880113098772) (lf 156134677839884)) (node (lf 1144019871287656622) (lf 918828887621337132) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925283) (lf 9298239982621621616704) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675216444) (lf 129752774836272) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127555698213000) (lf 1135007172595253302) (lf 108862657576996) (lf 127555698213000)) (node (lf 128107668906181) (lf 7527172397661583638574) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 139646433132622) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227941) (lf 130856380489838) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 1044909887320621064) (lf 1543577607)) (node (lf 11363716799950764670996) (lf 123151745400899) (lf 9076689904751377694788) (lf 11363716799950764670996)) (node (lf 1761367) (lf 1080962874132250676) (lf 1761367) (lf 1761367)) (node (lf 62129722695761) (lf 101165472776204) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 136350381572163) (lf 972886380693209102) (lf 1543675923)) (node (lf 1548443) (lf 6641611587432091074604) (lf 1548443) (lf 1548443)) (node (lf 761933) (lf 9150593966940080570422) (lf 761933) (lf 761933)) (node (lf 140204444672231) (lf 1130511268676403222) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 352291) (lf 1135002774548742190) (lf 82468741185558) (lf 352291)) (node (lf 1630403) (lf 1135001672419541036) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1135017065582280776) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443678942) (lf 891820488761327684) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 59926672416805) (lf 105558753960000) (lf 972886382303821862) (lf 59926672416805)) (node (lf 1679437) (lf 9371864819434403758126) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 1008923970718318676) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408175) (lf 16846258284) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 666609713886167052) (lf 11208417415)) (node (lf 1499191) (lf 123158389325908) (lf 130855037943876) (lf 1499191)) (node (lf 122609976533143) (lf 9298167918430513791028) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896691) (lf 10403020812) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556941829) (lf 94568939421740) (lf 972859992816402452) (lf 3556941829)) (node (lf 532541) (lf 7896017206044386557996) (lf 532541) (lf 532541)) (node (lf 1040479) (lf 9371846814931498893376) (lf 1040479) (lf 1040479)) (node (lf 9150697582724241866934) (lf 891802896575283236) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15369281669) (lf 98961684193332) (lf 891795194960723990) (lf 15369281669)) (node (lf 1026932878448541828) (lf 6715425586424339398702) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 9372026963314640552008) (lf 7449927719) (lf 7449927719)) (node (lf 3482023) (lf 13154345028) (lf 3482023) (lf 3482023))) (node (node (lf 26941189349391) (lf 1135014321366990912) (lf 118760409694256) (lf 26941189349391)) (node (lf 121509793800333) (lf 9298122879135705120814) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 9150593984532266614870) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408183) (lf 972854494452875272) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 7305658325498614562824) (lf 1335435)) (node (lf 1071952929991475342) (lf 1135017070347386952) (lf 15838576688) (lf 1071952929991475342)) (node (lf 62127843434573) (lf 9297978767246163886132) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574767) (lf 10402881584) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3020005387) (lf 3457393) (lf 8560172032700990390284) (lf 3020005387)) (node (lf 7010591510958326464662) (lf 1135024764781297750) (lf 129756868477008) (lf 7010591510958326464662)) (node (lf 1007709) (lf 9298059833138968330294) (lf 1007709) (lf 1007709)) (node (lf 139104933028083) (lf 1130538755930636302) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117659959222418) (lf 878300895061114926) (lf 972885281584218132) (lf 117659959222418)) (node (lf 4228309039) (lf 9298023798844391161900) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 1135012667535818816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531562716496056) (lf 1098969578946330662) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15637733541) (lf 918834390481076278) (lf 101166076002340) (lf 15637733541)) (node (lf 57729796874309) (lf 9150404811357684154414) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044872) (lf 9150593979034708475980) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440925) (lf 138004547862608) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 972885280778911752) (lf 9463472261)) (node (lf 16308936883) (lf 1135019267223158860) (lf 1507408) (lf 16308936883)) (node (lf 16309215443) (lf 8855337974269622157364) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 16845438984) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3154239495) (lf 3441021) (lf 5534689832924518449166) (lf 3154239495)) (node (lf 1116998273120780468) (lf 1117024657037197347) (lf 1108013066178445416) (lf 1116998273120780468)) (node (lf 2056395) (lf 1144014369366589494) (lf 2056395) (lf 2056395)) (node (lf 66528440377399) (lf 1044920335634071572) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1279072875734794252) (lf 95668451049518) (lf 14496727060) (lf 1279072875734794252)) (node (lf 175926223028284) (lf 9371864818334892130348) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 9372081002112122585152) (lf 1876069) (lf 1876069)) (node (lf 1139548161054703836) (lf 135250333057072) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 90068884478223274941366282) (lf 1144021519950659638) (lf 14496858148) (lf 90068884478223274941366282)) (node (lf 1044953874296258756) (lf 8265042160611307880494) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9150666052579048063176) (lf 1135024762163740750) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162407) (lf 2056408) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 9127460872) (lf 2617368583)) (node (lf 134702322573461) (lf 136352529055822) (lf 1062957271447371844) (lf 134702322573461)) (node (lf 12618104422856248672278) (lf 1008905279020630068) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13577312605488510992464) (lf 85221547048972) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 1071934784022380558) (lf 14161191059)) (node (lf 1564827) (lf 783720898397323308) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 9298239977124063477814) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440055) (lf 1044920335768289302) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1400995) (lf 819754099167117364) (lf 891813891356016662) (lf 1400995)) (node (lf 46734412161093) (lf 9150548925446248644652) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1080973869248577608) (lf 15906676933) (lf 15906676933)) (node (lf 9408965512754617893054) (lf 118760410406980) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 90673421238059478307651596) (lf 963877535526600768) (lf 1044953871946678310) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 1116988373153202222) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 1144031961552699476) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211569) (lf 1130538762373087342) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3228003) (lf 81373255860236) (lf 1122313)) (node (lf 11437512784544503578646) (lf 136350381572180) (lf 1062958370958999622) (lf 11437512784544503578646)) (node (lf 9076798002144061571222) (lf 9372026952319524274228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 738675560569667598) (lf 16577880243) (lf 16577880243))) (node (node (lf 12080816274) (lf 963864889196724268) (lf 90169885884436) (lf 12080816274)) (node (lf 8389107765) (lf 9371756731943835041836) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 8265060184905422045248) (lf 1843297) (lf 1843297)) (node (lf 66528440393833) (lf 1062939682415673380) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8412526040113556504708) (lf 963877534721294388) (lf 1044917583902015510) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 810743595673223214) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1008918473160114252) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 118760544624710) (lf 3178761) (lf 3178761))) (node (node (lf 25841409253391) (lf 918844280247222307) (lf 13153894448) (lf 25841409253391)) (node (lf 1062962225558880396) (lf 9298167915131978907694) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091597) (lf 9298239994716249522262) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391803) (lf 5534689829625983565832) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p38643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f0a97cc00b00364be2a21c00b002e03f2a20c86b0f8950fe25a83fa88db14cc323446988da11a4261543da7a2221a241c1fb030d120624084b309054db603d936ca87719dc2b1853ca873158c9ee543786aa4be2a14c27b285150d62bc845b06fd50ce4358784854f1634037838c854b0a9416d82a6a8530554a1454318f861e3e454878ea85f11c41c6542d801e002c08d542b80160472a14c57100c60622a13c6770e121bda1c3c357070d09d603a838a84e309d41698270a84b4b940a346b788de0e1a091c4af09520ccc3ad411f8246005c08f46b18db64e6230bc6b70a4a1ac2309c6170a46184aa11c8c10fa322843e854218d1e1a4468f541f8ade1672a0ec56702fd506e2e2863e851b158c3574287851a0a1c177541986620a7aa0bc0dd0239223e404888ea82b157c99a54138ade15c48ea416782a600d40ed8166a8230374080540f8b8a185237cc6770d651bd637a852d0df1503690892130c96483a9eac2cf27aa22e2a05c15d0333163c0cc5409865a4d82a03c35509b60dda403c8d3059e205c40347f991621fe2a02c15f0386009a9f3c05b27cd500e0f98640a803006429e53ff8afa0df61a7837ca7fb0d3c033837e8f731ee4451c89d11454fee11d82eea7f3013c07e53f782ba162c29e53f5a5ea1dfa9f9c0e308d211129ecc39b27b14fc604287b58f6a4fbe45b87808fc322a43f053ed8b36061c9f5d2f5110d21264358848a7c722d43ee53d9a7b24f8c04253e9a7a2210a9f3c34f06fa4f96042882127c722d43bf53e18382086a9efc44b117e21564588854a7bb0d541dc804506e94f6e29e872f0cfa130a9ecc34f02aa1efc41081890d8e0dfa9ebc3b70b7d4f5646487fc9177054c9a1816a8ee722ec3b9886f0a0922be17b833e8eeb1dd44574363869a0d8a83cc035007a41e29e9c7b327a322d441053cf896213041fe53cd82a6059a39ac7230e694f2e10d8640a78b1cbc9e253c9869a15141cf8362a78f1e343db53c58cf2130a9e1c0dd01f94f0639684fd0dda1d6a9dfc7590522088a9dec321021a051a9ddc325018605229dcc5b70cdd4e4e18c9392a76f0c0c2f28738a76b141c1a0887510ee204a3a2c72d065e13ec3ad8587061613743a285c502094ece27d93b18e5a0cbc3ae53af88be21743d553ad89be1d129d5c4252753187495b41058e561d0c3a286770aba14f207fc0ff001e04123b3c04f06e11d9600487670ec94e9e2e583d4871f01e41c753a58e5a1b443ad84b30d014e8e28387512743231c436479591621e521c7c35708f216341c7539f866a1d7a9cec55906dd4e6e2a38166a7330ccc3ac539784860bba9cac23b05414e4e17c8340a723007408e538f916a221a9c6c0dd02411d7e396875ea7170d540ad8051004d4e262af83f506dd4e1e1d69346914b157c1fa83768edb1db445253859d363a642615383a6fa22229c0c56700a20dca9bfc86b10394df645b87b4a6f7092415f53478b064de23dec04d04d204023b8c7710f79026e09a809a8f4f4d1c3d3438986ae0e229bcc35707154dde2c4859104394db61ab936ca6eb13ac27a8b44a6cb4d943d353738c32088220ac41525e71ddc3d6477d8efa1e9a41fd2f3107d4dc62e2863ca6df1cb40cc858b0b1e1d7a9b6c59107154dae0ae8198a6d3038408d536781ba046a9b2c8c910d94d8e29986aea6c30704110535f86ae0e3a9aed3490a0d4d6e1ab8591071d4d660ae859103314d5e30183fea6ab070430081ec8f1b22a43c6483b919220ea44ac8a911291fce26d83fc8ef71dec3f9535389ba4d46187934f8e561d129a6c8b71031001e00380010a96179c1b188951152206a42cc8c910b14d2e3ce886e8eef1ddc41f47cf917a1f3a3bec77d10da141a9a4d2ef10dd4d1e46488b8a68b16ec1e3485d8eea21729a1c81d10d61eea9a0c4df08054cfe184931ea67b16f41e3533b8fde22c43cf47598e5a1d6299cc819116e222299bc68f05fe1cda99ac5c50c1d4cce3f788b1117d4cc60e0821ca65f16042df532d8a5a14cc31e532b8a42148c31e53298ef2230a993c09d0ba24c7a992c5870de5227e3bb889ea6130c049845323918e22e298dc2fd2635089615482e304494c860af816105dd4c7639284f3063a187498e833ea63f07040f652dd8e4a4b7298ed2d90ea14b7630e92dca5f71c8c97d531b8e4613643478736a6334c0419f5317901a1e7645e879c8f934c0419e47638ec61f240df531582da4c4e18681e68fdb22f43f6531186b20d6c261530f8876117a986c25926094c2e1ab858900f20e2a984c4d90bba1ce2983c23b260b070418682eea607136409d5301a5de203297fc319062e2e4297ec23704fd4bee26c8736a5f3158c1ba52f78f664bd645a87be8c8b4b641a146438c8614ac32248158ef6205243dc76310f6147a979c8a1119d1f6645087d88fab23243ea52f181ba009a977c8bd11754ba639292e8a5db202c975c8c90f4d4ba627a861d06521d44973c14925cb23443d7c8770f5d231e46488c6a5c702740f652e185a60a8224ec8c7119e1df43bb88b9107e1ce424e8416a5bf0c340f452dd863a13cc3a892db86824b6646388c910151de63bc87a2a15f42b4848864f215d0d1621284e70a0d0d0e1a282c106854b5e26682f702754b561e783fa8a174b546d2841d1b95142628584990a114b56212842b1b05) (ReplayFast.packedGroup 6 0x53463d2813ca8db0cac1a54843806e0f7c42148458a0a200c437484388622114421934d27a251b2412c061290207f441254cf839214f2a66c28f023d532e295860ca99313fc0a754c786660bbaa62c4dd0e7d530e2af8376a82f01aca0b54c18b124d7aa5fc8050f354dbe02f936ea35f50d432e91aea97b136c1fd53b7806e4edaa5dc54f06c952e6087810d19314c260479308831715f40fc818a818b0b44154400980120312a42c0450ab20dca984c1f926111c1e2c0870729091e3e289836280131e3c00454b7908e206a2d0c22d25b9167e2d085130b3d528603783889df33bdc77c84c2844b0cc4112549185c60aa2a3ec3df06c551b61b1851306f94ce6035811ca3674ce49ff51afa7d64ffa8d5d1af23660e7c8d5546589fe1252a23c80b067d50ee9758146a86b017ca5054318ae2061a9ffc5450b354fb62c4838ca7b315bc32e837d27d210d29ebd44128a14b86970834aa77f15542df53b787be4f228d7c399072646ba464c8c927fd4ece2af8372a73716cc38587110d0214f29b7d4b50afa07e446453378afe4dc2984c0c52862061a464c8290f7e061a0c5d47d031522f62c8838c916f15ec9ec48b5899a141224ec723093922c619993be915715c49f648a98aea511a450c15d26dd227602a94a09123193ca48488580b2512a441c3552875220638a946490ff019ca364877869e50d243ac153273521ae39193b68e8b1d149d948698ab24f5a39dc7230e7505ae0a9816a82cb054c0b2416982a605a21b0c34d06c10d9e1a68366831705540c5418582aa06121bfc34f06fd061e0aa81868e9b1c943a647538e4a1d4a3a7c7250e9d1d2e392874a90cf1c8c98448178e464cda39bc7230e6d0e061a783808e731c8c39c47518e4a1d423d8c8170f611e9640b87a4906f21dc43a480990ee20da3ccc8770f3108e640482388edf20243b747e590121f923c3c8090f0d1ffe43587fe8ed721ac3b5482790d6209a41ac8a1106920be450882e8fdf22c43f745c3917a170a401c8bd10051f2e45e87ca906322f44184805919220123fac8c90fe91da644e876890cb227445541bf915206fa423c8a9108d1e2e45b878a8ec322d43b045c39122170a28fc8850a3d218e441851e90c3220428f484f90fe147a253c869094d213643284a69097219c253480590c2129a401c863094d10f6427843c9003212c21e47ff909a10f2167c805059d1fa640082ce8fcf200c16747cb8ffe0b3a11cc7e904711da63f38238837f1f2c0df40098ed200223b0c76100111dae3b580088edf1dbc00454b58afa019c204837ca96716241c3548180c25202a28c06728a109d61ab8274a83b056ca0e41678a9a059a9f9c35b27e54ffe03393fea0f300e483c53a786b24e9a9d6c72b27594eee27a93ba8ecf0d543b3538986aa4e22452c35511494e761aa939c81cb04cc07246818e5e1a020e5c15f03951d5e39687568eb71cb43ad475d8e5a1d721eac35907a905fe0ad817e86e30d541b8437786aa0dda2e7c7310b9d1d0e39587428e831cac3a0473f8e561cfa1c6c3570719091e0b08246888b0d6c22247478e561d1a97dc30525f50dce1aa837286df0d541b753c186664f029acc07b26b14e061aa9380a18f018403390c683e30b8c16e82a083d707ac16a81f0a9630ebc9bc54af8b1a4de2a34c06f26f1516e037938f8b124de2153c3b306ae11bc15353078b8a18320c4c56f03124e3ca0f48218abe51a23e3c331260d1e8e3d182cf10ee20123dfc8090f8d06260aa834f0f7e20840c4945b06fd0a1614282eea7db05540fd865327d950f6a1e859a8d6f163435b4853917a214aa4dc709293552b698b833aa957163c148942686cb0d341b254a98e2a124aa53c1550311511e0aa9481040e511a0ccc07702ba0a740cc448382aa120aa52c5212947510c9bc54a18ae2512aa4fc07526bd52762a2856b0ca6166aa4dc6770ac65192a4cc04f2785525e0168084a92b22343c2c86b0f0a02129adc07b26b5223e3c3888f0b35524e44787868fc71e14117886b0fc550be03c942e8717160c1ab839107154e8e27493a2912722dc449489b9152226aa48c1d90a960f94a38548fa7c608baa46c0cb03e608baa45c01d019551d60aa94748ffb23243fe82cea8c7160ca315489861a09caa25c1552895521e042857d069e1e1c3c2880910d620a43e2837f02225142a42c6770de1520e2aa85c50cc61842a40c57508220df2a3fc5330c810ed61ab8583076a0e2aa3ed431018921f6367887d0f8d51ee18481e686eb0d541ba547986fa2096062878f104951de2918640a8eb061c11893e3a7c61efaa39c2d5043551a61aa804b28d151c62e085e6a85f160c1ab83b1285d51be2978531004d51b61a7827b286a5144a20d441104d51ae1ab855500960eb4a34c3f906e5519e1fb83f10985518e2ac94628cf71b4429e429b8cf60bba14ac29505360bba456c66328bd21f640488ac903b22dc43e851e8edb1db440e546584ce1acaa26c5592899518e1d685bea8c30d340188364a8bf1714320545d8cc615fc320545b88ae09dc090544d86aa5132a2cc6630c81515e3ce87a8a7df07241774819a7de2062a2ac1550af609ec0c454538b060d5c1d8838aa89b013ca26545182aa15f40c4544f90de140aa26c3b706e9512e0fc8186a89307cc0655447904e51040c35445808e)) (q (ReplayFast.packedGroup 6 0x12c409a815d004e0d5420196571cce598477f819b1e9d59861aa8f6503aa23c4b2fc3df1f3959761aa8f650aa600dc1ab8f85034a38dc1cb9654acb70d5c7c283551eca0e5443a88ed0f760234a198e372cb3016c0425657896213041aa84032c9e12c426083550806075c47896571cb20f7472f565786aa5942b2ac05b2a79594e1aa8f74ac9f0d54b2781d911e259461f283e11eb5593eb238e4cac9b39ac733854105ae0ba40f68e5302660b7c09a8e51043a07ecb2581d71c9a056c9c580271cb20d5c72d8067072a22aab25c133026a236c46c8026ac93075c72656478336395ab22c10f0289590e053813c82ef16ec0d9815b004e05dc29e56418c6a4de22f7c5ef0bf614f2b1fc41d0992029c09e954f2c6558f639885cb098558ee2669570ac7313a439284cd100558de1349616ac6b0d541ac83faac6713241f556318bf217b429e562f8d461aac29e562d89d255649d08504ac5713942748d2aac5314b429086b2ac4f0f1c1e0858326bd55661919558ac4b4d2c2825623a696141ab10c1492c3f4d942825057a4ba415c1cb927ca0630e4c1d09030ac3b075c12b561b831a087ab0cc43b089d077e17a822703bd565616a82d1031e5652b0bc56502fd585619a96138db2088e27e875a843f088c16e821e90d713249ae886a83bf06f40ef56118bfe0feab07c43b100958360c682a4ac1718dcafe56098d721d6ab03c331031a58160f8821cac07156c0bf5601902a129aaffc4fb2bfb0cd43ae55fba5b21d3aafcc4dd269d57de2658816abeb110407255f386164d3aaf8c4ab08fd08360de80c30419573eae788beabdf187caf6c32909ee1d42af5c4fd2761127630e849d2b1d56160739584abd3135439c55e78e4a1b1411b88070e9d579633e8444aacb1c04ab2874ea6e702e49b955e38fb60832af0c6db0eb51fde3e587f704f91f6e3d787daabbf187c3a655dd831a0872129c23704a555662749558abb706f411481deabb3135443555d7859a073c12953338d2a4ccaaeac2c704a9574e2dc81b887d70f2c1f555d18d4e1d0aae7c855089d57360ca9418a58f185c96355cb8dca1bacae4c5fd0be214f2ac5c4ef2b15571e18e874eab1f13ccac755c5918a559aae1c2ff0d2a1cdaacdc4dd062213ec199934f0eb61d742fa959aab3f0c44acf55b7815e56daae0c1c1066a0882adfc4f50652563aadec16d04d556ee2c285beab73187c3a855b78156009aadac16d035d56ce370847eab6312d420055af8382032aad6c55f06e91f263e487368ef709543bd8856ab5713dcaad555189a21c04aa88736867b0cf49808738ab5312ec20055a78622569626e8742ab470f2c1f3533385fe4ccc39b55a18ff21eaaacfc4dd2af9567631b8335043a01cc110559b8b0e0412accc8c70ea1565e0ca95958192086aac9c7a510ad564640a88b2ab1f18743a8558da5de1cdaac5c6c30e9d052e27a80c30295562618284d90ba21ce2ac3c16d04d95616341826eab070f2c20b558181ce09c2abfc073004d55162929544aafb18049a7557b906e1402abcc603016607b2abbc2670c2d508e2ee886728460772abad3c50d6555ce3158750aae303c409d5333a666095241fc751107e105aab7c2e303d155b616e81e8aad713443468736aad313ccaad55678d1a4beaab2c7751199558e42a844aaac30cb4110555f8d9a1d3aaaec11104fd556e19195598d8a1d3aaabc24b0ff9555611b87fcaaa70bec26780a701f204faaa8c775117d04a6aa48128aa9f20d43d0554d917e1dd4382554b87aa130aaa4c79d0f25551e0f381c50c195516299860ca29f041c35c82a2a03f063410d5015968e029c6c0501180f20e22032d14f202a019c0329010a02b453c80f80632029453e02b805900b6453aaa1c55329cd4bc603892f0aa8303749c5553f8afa061aa9ed3f129cd54ee37e859ea91701cca6c412580e2522c092553982225142a9bc02f27e254823f3c57100b250c4a538237063e08343ec87e6aa6b15c42a3865d0b3554ce27d875aaa6301d49c7552f84c603faa5dc44929751e163c287c48f9b09240b442058a8e00bc2b880550f021dfc9be92f510ea05a444e9431294e08dc17d81ff040a1ff43e681dea9ab4df4a6a547f8a5a51faa85c5672a1554b63e283910f0954ae3da8168a9ab53540b4552980960dc2a93c3ab06e954962b18376aa4711dc9af55218a8e539aa8fc56700a20dda9d3c46b012a4e9aa8ec7e1045d546e2b7839d005e54662a3888eaa2f17340e555158a66148c35955138a8e15ac32994dd29cd5446015950f80aa0212a86c471075622f2a85c05106e9223e447808488d711ac23284c2aa130f5c1b1550784c603eaa1ec56b0ca2101ca1e550586ca0d8c267843b07d620d442544838aee120aa81c079268d54061eb94ff8aa60d8aa3ec55328f953be2ba802b29dd53f61e785cea9f708ec15154f9903e1e1c04254f7809653d62ac8374a9e702149fa8186a9e315d4a77c40727cd53b632e83990b3553ae3b094e98f1202a2a1ed43d06f94c2602f9308a9cf00d40ea93cca9cb12a423f54e38a424de2a70c30d263d537e05983fea9bb4df4444859aa7b310249ec51af80ce15f424143b580de0ed2202c571235d0ffe1ff84ad0809536e2be806703f6101c46454d98432535e2c5936aa36746cc9db54d5849203faa69c69f0a79) (q (ReplayFast.packedGroup 6 0x399c57880f11d61399e1f28f449c5b04d4448c2190195176603f80d4800f17640f98177000e00a4716864f1122389402280431cb25924726854b045e4f349be87de9123193c0ec822f0fbe224c9be889102ce399c02880451c51399e71780431de938b60448e3a800f0ba416f85d9043a07cc0bb8029000e5924716854d279a1edc3f0822f0c9e3f82003c2e905be176410e822102ee013409a8133271607cc01480071d9e193c7338eff03b208bc3ef889311223e1675981271daa3d147b2c28f28593bfe72c83971dfd399e327813502664e2c04287810f064d343f0822f03b239642a58e9706c5001e09a81332716399c09a81332716001c7674f37851e3d1a003c19b0c9e170472b8f4503b20f940034ecf83363d42733c05b07223bfc7678e671f0d3bfe1c88e671cb53b3e32781d9045e1f7c44988911eae399e2c882749c5b59247268f030c9e08bc3ef889311223bd456ec04f1d4e225e09981271de63b3c147811a8bb305dc16b82e903da1764b2488970c9e2b747168e291cce15dc7764e678bb22b747168e2905ae0ba40f68177112e193cb2480291cce4dac77f81a31de53c6e27596209dff00a43278e291cce06e477e828f1d9e015c77f80850746049c77a804f1d4d3bfe2b585410c9e130425c84b1097a1e0ca1987e1111a236c2cd8e7f07220e7413a8ef89ccf15a42c885851dee3bf402d8541073a223a716ce2d05ae0ba40f681770bb2225c2e096490c9e15340b387b7112a179c1f087e111b604d40658e8e9c5b2b7416b82e903da05dc2ec88972c9200a47268e250a9a4f343d992f51c5a394471bc059090538b63278e4d0a9a00a49e6937d111238b473281a31cad38b62b5859b07460e7472c8e5b1cc6013ca868e279c8a049c7244add811205da46dc1fd045d225eb248f031cd600a426084b102ce1edc3c684011f420f8426084b9096212f409a8add015202ec06593848bb305dc16b82e903da130409984b1026a4e2c02684030bb23da47358ec107ca07640b980f115e1176625884c1026a04cc9c5840302ee0b5c17481ed0c9e0134021813502664e2c01481730bb2076444b8e2f11b63c442bbc1fb0aee016411793e3030d236e09a81332716066c7a2489783b20f942a5889115ba2bc444b81fb26fe0d8c1b380f91d56389c0cf83a31d7d176632785c1008638942ec96471ca1176609a81fb0aee01640c387c3113618b40658e410816397a0bbc2d705d207b4260813305be12c409a817711b6056c0b1938b1c5a009c20183570bb238dc0ec964f1cd6396472d8e512c9a087432781fb1cca254c0d585bb1c4a0e5c4994e3786ae12c4260840305d20b7c7338fcf1eca3e1471b821d1e3607ec05389369c6f15d401b819d033e38dc7e0839700b60214329949327fd176616b82e903da236c09a8133096213049c5840311de592c16b82e903da12c426081350266236c9c5840302b6009c716816302ee0b7cb27821d0bb1236e0bb82d705d207b409982df026a3cdc46d964911de3bfc10e815d004e0d5474b83552c97399cb2f8f649dff592409981352c9659842ec8fcf1dfe07ec01a8f1b02ba009cb2d965d1f811766b258135019604cc09a965902ba009c1aa85d8acc3592c09a8e6b03fa032c7205649acc2592473348db9e6e05dc16b82e903da130409982df096204d42018355004e057410e96572cb2592cb3088db1ccd59860ea81d91dfd5966b2c81fd03f23c72b2cc4c1097212c425e8e8103f64e12b2bc13501953cde0bb82d705d207b4260813305be12c409a8f371ca63cec777965703b6100c1aa802702ba0874786964b040e032c741417785ae0ba40f684c1096205dc79b8e531c5a1004b2bceef03b623bc1f08f2e9c5b394c79b84c1026612c409a815b2716009c2018f2706ae0f942a580371e56595c5008363011a207c71687872cb1595e1ca83971e6a06ac71656559e2207e474348db9ca2390472681f903ae592a0bbc8db098204cc258813502ee075c0ec8e4d02b64e2c01384031cb20d5c72d8e971cbe196c1c98a39140253ce04685bb07853e7609a80cb03e653ca0bbc2d705d207b446d8177096213042018e9711dd3d3e18d833e91df04cc09a88ef11e2009a74bce9707c20f7472c4e979cbe0f947ad45d991ea23c40618e8707ca39020bbc8db05ae0ba40f68f4f098204cc258813506aa4e2c013853111e63a5c20088ef2cae02341c885370a6214ec099813502ee242c2ec841f1cbe38cc8dc8f7b014a595274bc13502660d540138529098212c4b3048db85ae0ba40f68f4f098204cc25881351cce236c013815b0a523bfc0ea8e971eca23cc7ce966188020dca7cec2d705d207b426084b11f3a10044774f9d8a6e14c429d8133026a02340bb890b083e3e72b2bd379075f0ebc1d681b29d2f0b5c17481ed02b63bfc73381d5098212c41ae84032cbe23ba710c08d0365236e16b82e903da3d3c78d8e670c3204d41aa83571eca3e1401b857d00ce236c77f81d50aa64f3471087b291b73c6c1ab8f8500ce15f41aa8f65006e04d446d8fc1035638dc1cb80850efe388697a944b030e512474b48db9e360d5c7c280670afa0d547b280371c420ba416f83950a8a595c9bf882706ca0d8c9db837d06fe133c1ec843b09da200c41e8417017207e410d80a711b5595e2be888d29da3e727a7c4c10266) (ReplayFast.packedGroup 6 0x12c49c38e5100b2389cb3383fd2a6e02143bf92f5090605bc73556679c4e4e1c72880591e822214099813527160eb47e78f371cd6398e04293f50905389e9c38e5f110a0e8472c8e63289a50bc7135387910a0e2c9c356659e2a0e84788565f9f420e847b4416f800a1554174813305ae04d40b753879e822214002855506ae1304174813305ae12c409a938707fa597c0b7c5c50cc618440f3815b02de009ab31c69f0e85597e015965f00b202143bf92f50906514c7db565facbe04d4099835702b6009c02696619d56049c768942f1e2d597e015965f1e2a3c44776947daa864d0ca3e565f8056016404287810efe4df497a84831e06550c7b45387a70e221256ec3ad1f9d22161bc80071e8204cc09a8e651c6a3e6c78c802b00b2597c7e288851ec64e2c77e80d51efe54f42898f9c910b016401583df074202143c0877f269a4bd41b18513110a061c56e8e94acbf01640158133026a19540fd84830f861f143f09433045e02140ea83a11dfa4e2c7b156519eca3b7ab27c21d2cad54de01580311cb14d8e9b1860ea78f4f1c0545513a5ee061a7d2c2d7096251ba79bc02f00563932749c04d2c6d38c697a88851d29001e749800707223cdc71983991f9e38c279bc0071d260e441d2839d1f9e3dea749c007026604d4749938b1d7b3af41d183a51eb53af6719839f1c5d3a4e0038f411c7a04cc09a83a3074a0e747ad8f971cbe3e848dc8f7b06aa194c0ea95210f6e1f8411781fb1e2a0574a8680271dba013c0938eba9a8f3edca4e8f5e942f3a4c02b96491cf9224676c8f370235001e7a08e3d000e398c72f865d2cbe59947268547005e598ca19888d0b3615a42b696512c9d001e7a08e3d1122285c6a38006942f13042588135026622449c583fd000a15840ad8ebd06ae009c50b85c502de18426a3c65d1f592b760f99656942f13042588135026622449c583fd1e8238f475e8595142e197456e8f5f078e0f7c6a34add9e8238f44488a170cba59ca50bc13502664e2c7cb8fa11eb6194cb3648919e8238f47d28891142e5484a8996750f7659a4a19865d2cd63e8250bcf411c7a3e9444883571d7a165409981351df646e432e95371e0615ac8d98ef50756285c0138add036554de7a091b91df638f47d288912cd61e049a693b71dea0eac7e7d53101a93e9601581350ade016c9f39537237253bc7d24ebd9e8238f400281350c92599c0158ebd000e22442b7805b2a364f9c8dc84071f4b10247818e7f1f3a032c10c8eec9123165426084b9096212f477c95372a26016402a80571f0e3c4c7458ed929b20a3c0dc41739eae546c77a4007805616542608133096204d49c583fd078605cc7ab8f5b0ade4f9ca7784091ed23a1c448800682e700ac0b98f7b0ade016cb30417382b604cc09a83df236628042b7802702e6013461b80f11d6d3af671e80051e82599c2ca84c1026612c409a83571f4a3e5cb3a8efb02b64e2c0138f5f07fa0f1c02683df1f9e3af2b3ad5372a26016402a8fb71e2e38b47494fa5800a3d0471e96670b2a3e94336567386ae04cc09a815b2716009c026966d1d6659c6b2481271da959be2998614acdb0d5cb378889269a59b49db81272c923b72b37d49d27fe15a42b696511fb93e96324966906ae00ac09981350b8a1624b35878128664d344468f0902b615849c5966d0a7a3dd49db93ff297615b47d286771f5159b6099813502b64e2c013804d1d764edc759566b80565444042805900ae59247688e2d1cf959a60ea95212a6e1edc02a80570fc208bc0f996492cae39f2b33c6491cc6397cb2f83572cca39342a3802f2cc61e04a19934d26fa22340b495351ca20574b33859b1cb215ac2b683ab1cd6593c23793ecaccf19242cf86fd04923934017854705ae12c41b2949d27fe1a4473585690ada39bc2e2964f020a185ab31c08500ae598ab32d65f06ae04cc09a815b004e013472281272cc75924724565f826604d472d965f0ade016c9c58e5900625986a4a93feacbf393472d951b80b6546ab2ec0671155596e2088824aca311bc9af54ab88de52aab27ce731e0e54dca89805900aa3f747908e2d1d39593602d837eac9717149fb5649826611c408e56478a8a151c79380511ddd58860bc81e6a8df39dc3a153e387760dd27f0c133026a51ba7e7c0f31a853f062958614800b3d040028fd482ef023c054400582ee00140448e3c9d2f03cc59b4e778aae1c442df4005800a39da733c05b026a032c10c8e51167715f47ce488f80b619642a0839d0ade223a003cf631f823c42002c00503b201fc0bb800707c23a5c7cd80510cb246e4a9087b70fc208bc0f9965701a9001e73384c109621004002807f000e05dc01482d705d207b409a80d516763e6c7bd95310722032c10c8f151f8301642b88f9c9677076459d4f7f87220e94a988f829d9f03cc75b4e67898212c4200800503b205dc16b82e903da399c7678b3b8cb619bc59d4ecf80b60de403f8133026a3e6c32c951b073a46e4591938b0785399e02d83e11d2e3e6c02886592a3646e2002c00702ee399c2a694e70f6e1e340ec80291d9e02a4002953d072201fc06a95311f5a0e6c7c84eff9efe0e6c7cb4ecf8a9a00a41f096511d9e0e441d6953d00b63dea767c3d72739399e0ec817705ae0ba40f684c1026612c409a8f09271601340b981a90806)))) (q (q (ReplayFast.packedGroup 6 0x3eb40038f41000a0b7c10d88eb02de59645018a25006a075459d95210f6e1eec3c6937f1c4a4edcb2a4e258abe0114046837307ae05dc74580451fc252c259dce9503f23c62512ceed03f239fa501c5c528b905be7a088eb05be0ba410d851905ae27fc0f3800702de14c446c81d5014e3bdc49a94b1279d05be003816f126f04cc09a8355008a009a0b7cfad0a32001c2608133096204d41fe816f11dd23ae28c80071cb602247f0808d26f114667d680071e820ba409982df026a14641b0821b11d63944720840903f224ec477c089004d23ae16f82e906c2086c260851905ae27fc0f38fad000e3d0400284b1126e23ac1fe8b3b07be23bc50181d501162c8a501ceed218e39fc2be8409011e07e4a3c48ef826604d401388ef1c4a2892475c2df05d2086c49b8133026a0114013808d11d6280c712c1d5081239fa49bc3931676011449b4b3b9dea3a1c78881d5081207e456f4937872256b23f1c2e905be593a28cc3610a6a0b5c17489ff03ce001429384c109620d541fe86110c923eb47a082df043614643f19659290624da4ffcfad000e3d0400284c105d204cc16f84b1026a056c9c5804307fa3f84013816f06c2086c28c87e32cb2517c3248663126f24dc78c8e811e220e642048061108524de2be81f91d0e0e4c8d98e948fc724dc49e83df08123a1a28cce511c8210240fc893c86c30344003416f86ae001c7a08e5b1eae0f7c06883571e260ba416f821b1d1607e449b4007800e3eb2076cebb024e3b7204fc57d27cd001e71e8e25013e3d04003816f06c20014076841b0fc6236c1ef8e5b0a3227fa46dcf5700b6101c2048f691d0e1714331857f0c82086459d8f108fc7027c71e8e2501da107c20d8f4107ae001c0b78361000a1304174813305ae12e416f84b1097a04d41aa938b03ce520c4ff87e31df23e1c0ea88db08161f7c745937d0196059410e815d004e03c40278eb68fc7130425c84b1097a04d402d840708123c0c9c281d5019602140f987e293ff27fc72d4e25826604d479b938b2a6d03b671e816f01da396c1cd93e70aea39ac73380d481db027c1ef8f751c7a00ac7a0809f07ae001c0b78361000a0ba409982d7026a4e2c0f3948301da405432a84291e063e1c02d93e70a2654f2076c3d70aaa16ec1b7409f9c7a00147a0800702de0d842aa84c105d204cc16b84b9096212f409a809f07220e6c1d08eff1cb63d5ca26938b1d6e079c77c81d501da236c7c385c50cc615fc7d2860e91b704d432a88db045e512474540ed80561f7c9be80f102c9027e7a0800702de0d8404f80ed1cb527fe2038e6a81db016c7a08133026a03b4726938b2a6e396404287810f064d3442383631c4a144c73593e70a3310247338e4081db016c00285551e820ba416b8163005e079c04287810efe1e0c9a693d1108e53fc72c8e251cd6171433194830c1e03b472894b50afa3e74720409f9e82001c0b78361000a130417482d7096200ac28c816315ba079c04f83fd1eae520ca778f68813f027c7a0851905ae0ba40b181e702de38ac47780d5009e2cdc74b89ff1d6d38ae1aa82d705d2058c0f38f4102de04cc09a8e2b004e035447b8f9101fa27fa715c2d705d2058c0f38f4102de013c1b58b2701aa27fc7674e298f6a05924ffc02b026a016ca77953d010a144c3c0937d02ca032c7ce80f91d563b040c694d88a333d04003816f06c2001426082e905ae12e425884bd13fe079c77c805b00561554a7780851e061dfc2e2866329064f4430793cf01da14624ffcf41000e05bc1b089ff1c4f06a47a349ff8056016c9f28f41000e05bc1b0802b13fd389632a8407086127fe02d819f03523c3ca5a857d1f3a3a1204fc02b1e820014003816f06c207544ff87810efe4f4471281a91e8e016c04f4e25898212e425884bd1df23bcc0d1851980b63bb4a5a857d1f3a39fa076c3550afe04cc16b84b1026a05749fb802706d6598c2df409fa9de0d3c9a681cd0056130409984b1026a4e2c1fe94831ed20d8c28c854f1fb23a4c760809f01d927fe7a0800702de0d843c5805b00b23c4c0d18f468f1700ac04247659db2049c75b438b9e0606a47a84361898204cc25881351cca38d47cd8f8300560e6c1a7805b07161e2c0ea8efd02b64e2c1fe83c31ec627fc500809f004e013475f80ed0f020212076d34d0eca03b41b0478b9cca38d47cd8f8307160e6c2608133096204d43c58efd02b64e2c1fe83c316462804013804d02f23afc0788c368f170e2c02d839b005604d4a7780852a7a3f143c085130f1605dc74a8f9d0196086478c438b80b60e6c0158133026a0f7c7b1938b1dfa0754042953d0f06144c3f093e70812107ca468e9482df001c0b7838b1c6a389409a813306ae0574013804f1d7e049c76f950d1f6538967a08007071638d40b78f63026a04cc1ab815d004e00a47328f9b15ba3bf40cd8f4c95bb0e84a3e438b82de068c1c548859ebe0e847cb438ba68e0ec416b82df069612c425c8511029d05be442838b110a0d5c2608133096204d47128add27160ff40b74add800a221471286630b8a155426082e905ae12c40f38add07fa1842712ce271c5638cc71288851e820ba409982d705be04d410e8e3b03f61954717938b075a079c71481d515b538be7198e25098212c41fe8e2f07be2edc2dd8bd09c4f3d0444283570982) (q (ReplayFast.packedGroup 6 0x22a67288891816e078c7244727915222447ea8f7b00b602143c0934d0e4e0f5cb278e508e4f016c042878126fa4d347ea809d026a02dc0e681e310ea1c9c724d4c31de922a644888a90f02021402d8e2380aa033c74548a98cba02747ea84c1097212c425e8135269a4df471188a927920f5c05b81cd03c621d43938ef89c473f5470ec55f116f0fe41bb48a99faa05cc7ab81630ade4f9c067840913fd22467ea85c5015e02c40248047009602744488781010a016c02c80571e263b647b28f4691233f549be88911d6605cc77a86490a8e05a4308824f0aba3db2448d37d269a15141b287271d6e0d8477b47278a8a0d3402d856f010a4f9c3bf943327a222341bf8e650e4e1ca470e815310f514667ea81351e56016c2b78519010a1e04a19934d26fa2234448889b016e591c2cd864929a9226e1eb83f91e5e4f2479348919faa07340f188751ddd146609a88b680031764099851902ba22a40008e231f0e15ac329889b293a2234a19808500a6015c448489b9faa04cc09a8f5706aa012c013889b00a65462711c09d1faa04d402d856f27ce02143c0877f28664d349be93d1111a0dfc7318e231cce39947b48e4907f221d40e680b69ccb13b42b7854529da39941b14e679c4613b42b7809d009601247b48f030a8a53fca768e6587965412731cfd50ca6101ca4e951b1ca6012c02481729ca7394409a80b703c646e2728c3f91eb500060ae8fd5026604d40008029000600c4017802d1c92194c44d965b13fe01cc013835502e63acc0f196371eda150ca1e8f5a9137130425c84b1097a04d477c889b1ead392609a8f6911363c0a4ffc1351d0e226c73f48a98a3217647ea81351e563cec2b788a91cce22de01489fe91533cac0ae80731cca04cc09a80290062009c1aa8f268a3317647ea8135116e01642b885191e563cec4548e830c5a3b3c9f389ff806200bc7938eef11370fe40f180b68c5b016400580291f39146645b85d90a323e1c26084b9096212f47d0936f019e4e1228cc57100b23f5409a81fb0ca6120c4558e2b0f861f1428a8545039a226ca19862d010a00a405b83f90a323d6a45bc5d900fe3f547868f131e3a016c329951b1dda15840f18049036e05fc1328f1f1e2a150ca1e45d9800a53742ec8073116e54444ff8e511e263c74a778f1493ff00142ec8073116e5374a8889ff00e2398ca9b802b005a394c72d8e491cd63914b2e85431cae526c7374e638ae2001402980850efe4bd4a188e6303f63cac732cecf27cd398e00280530ae202143bf92f5294e09dc9e882df00e212e47c38ee11f6e21fc1bf8fdd08ae3d44387875d0de927fe00280531e6a399478c8fc50056398a45bce731faa171400285d900e201cca6e8ee527ca22dc7c18f191dbe21fca468fc8916f53742ec8ee5000a014c00588b70f8a50cc4ff8084916f53742ec8e731dca4f947ea85c5000a01c4039945f291a22dc7898ed928523e3245bc0050bb201c403980531c9222dc01580850efe4f44769865d1e2a3b7443f8fa89da73b4c43b8f3e9dcb3dfc7cd839d1ef539ce7ea85c5000a1764038807329ba014c7398ee50192521a772c0050bb201cc00c801b00fe3f5429e8561036539ce3248587116e3e0c72d8f131db23dec7c6802b074a1e14a1448b79c9200ac45b95431e323b7c43f8fc8916f15a41ce951b010a1dfca1993d1111a167c2cd86fd0a8639cc7688edd116e3b92739c8771e0e3f947a982652c5139267328e491ca239cc1ce887ea90f0014005948713ff00ac4ff8e56a90f001402994dd0bb201cc0388f912cae550c78c94871dbd595e2968fd50c921714002805309720b7c1ce856f010a50cc44686470b361d6c2a186771fd1595608284b905be1d6ab27c54506c556ae0c78640aa2354441ce954387363e6aa88cf83074a3deaa86ce7f29023c0a733ce671e563a0c79a8f3b0ad6541e20893e6a9bb001403f8e5ea9b33c6478e949d1e21397e03a80d482273a3c76e8e5f1e2a5364015808f03f2044aa6cc0852a2227fa9aed35d0e71001e0998135000d535616b84b10c2618442ae8742a96304cc09a85350a6e009aa47c0d3000952362c38640a8fb53543c0411382261dfa9fad3f5030951e697b93cca8bb04cc09a815d00f6009a9f8c553007a14769f893cc8227055497a8187030a14740898760a8930e942b89518a7cb032400253d989ee05229c3c0752cad3dfe1cd8f7ea68752dc1b151b38a82166a863c073019540567978fa11fc3120c78a4fa589723c3e16f875c9de7136418287389d9f3cbc2038f2a9d2f4eec749d2ed067d399e79a839d1e55396671d840b08123e1a726c80d0675390626c87389c77130425c84b1097a3a3c9c284071d1538d61cc93d89c5f13dcad592e5277938ae0fd948f090538961ec8804944b02e406a49ff826600b479b95071c8924de3298a1891df00f42a98e252a85001e2938529004d0016003800511de06847a448ef800e00140ae89371e8204cc09a89ff034a0674512835711dd28965128f631dfa3e0c1ef803703aa154c9e683931c4b4d0c1b14a25898212e425884bd0cba289471293b72366207c2b787712a423be2712cf571dea15bc59dd5210a8e5372512c399073e3d5a4ffc007000a068472b48ebaa3a1eda28ccf57080e3da21b0c0f902d105be37082a2800b0d8428c82e913fe) (ReplayFast.packedGroup 6 0x12c4b2a409f800a3f54000809f071601cc2bf85c50cc6016c042877f25ea19040f9953f1e450e2e2bf85c50cc60ba416f93cb0afe198c2e295ab0009027e02d8f410002027c25e85130aea39aca9e838a897b130425c84b1097a4f9c316938508123e82316c40708223a3a04fc05b010a1dfc97a800500e6027c31684071fc118b602d80850efe4f4400280730a320dfc03892f51e3a54e477045198aea15f478e409f813e4f9c2ba8f1c840b006400d85550b8a198c2bf853d0b7e18f425c82df0da21d6a05acf4100520004102862d016a14643f181a31e8e3d4474285752a0d21de3c0877f26fa4f441be85130aea4f3478147e380161e3e0678004816b00043168585001600147ea85550b8a198c05a462d8c5a081400580051faa00042aa878f001600140258f111e260e5c0148f1d0fc615d4a838e808c5b081400580051faa00042aa85190c5a1e3e2e286630afe02d63c780b4903715f4464478f8b8a004400986f985ae12c4b2a863c8c5b0604014800b0fc617647458e8f29b63a622ecc059030202143bf92f527a2120c80a94b51f0d1466005800500960d861b0839707423dea1b0cf5707363d6a102c00b000a00041b094530b06011c025800b040a012c4428059009200a47ea80850f021dfc9a692f5090614641b18efb1f6e0f5c9f881cd290514660248fd50a26154c0c38f0303e60044009855505ae12c42e286630c7e595405ac60d016a183a102c2051d650d8600083610a32068c7a545198016514a1b0c001001600140239660840b59c47af400180fe3f542ec80010722208475e80010bb23f541c888211ec60e847cd40018bb2000479a82051ec600c41b08f190df23e0c28c857d00b202143168e310efd146600083611e3201642ec82051ec600c403f8fd50a32021477e87810ac2078c0bf934d036e098c1328ebf29763f1a37cc00106c23c6402c85d91e6a08147b180311faa04d437c800b00ea146474a80851dfa1e043bf81e3269a4bd405b944b07ae1e3a37cc3570002176409981350df23bf43f3c15b0092009a37cc5d906c2000478c8059040a3d8c01880850f024df49a685530a320d940b4804701ea3afa1b0c0010bb21be41ab945d06c23d3402b965086c300042ec82051ec61be41ab945d00923bf42a980471d7e01ec01880850f024d349be836106c91be61028f6300623f5409a8f8300b61be477e81e3009202dc1eb80851f361e049a68363019e144c74a872788124f9a37cc05b040a3d8c28c80471d7e154c02d80311faa02143c0877f1e9a4d349be93d1297605a47e38fb30492157438a86b30cee3f2443b96508a3308147b182318aa600c409a808527e21e040e6934d2a1202da102cfd502e7157c02588b6800317647ea813502e600040148031005e22a2000c1730002176410282310a320d5ca2e804b1eb508c6029807b046108160b98001040a1be4029823180ea3cbc1188f148df308140b985199e2a016479785711f3a08c67478785113908162ec800106ae517402381731d7600042ec854502e608143c0934d26fa0d9403d835728ba01242a28360840b0d5ca2e8047009215143f3807b010a08147168fa1293a3cba102c0551d1d05ce00085d902e61464005804b008e012410287270cba1be47168f850a8a1f9ca4e93ff0b3e3c0c760856d0dfa3f747a88291281607cc448881b103e1f843b8823102d20ce49bd4891a93a52ec7ec94ab1a8d1f9e0058889111a4d349be943306ca021402b83611d463d94758436186c2225a37cc65d0096012402383571faa1be477a8eb31d0e151c02a80850f0250cc9be888d02d2166c127856d0ad63db47b887e71ed11be632e800b0092011c37c881f269a1e1c444808527fe015402b856d1cfa3a7414e942c8df3197437c8781010a015450b46f98a8a0d949be86f9111a50cc04280551cfe0d8473d46f9a6fa15141b28fd527fe167c2b686fd11223a9c763816904921a44762855d0df122469ff856d293a4df42a2836506ae3f54a5d83611e063c1c78287e78b8a19dc2ae93f68e4f17640b98519009601240238eef1e4e591c75680cf1d0601540428781269a4df41b08364840b1464005817300020814042805900ae3b44b248f16840b176428c8049008e012c008817300020274a19888d0e4e1f9c02c82048fcf50cc4468781269a0d5c7ea8f0d1e225364755865d0b8a1624a5d93ff1e3e15b42ae8f210cee14f2102c5470f024df40b4887505f650cc446877f25ea54d4a2494311c3e19440de82050fcd1c9e77a8eef1dda151432e85710b3514660b9800106ae17647ea8133026a517428c83d707f21c9c44880850f021dfc9a692f511364f2477a8f1102b62274013807513fd2246099813500a60164013815b1dd91c9e2ec81730a3200041ab945d0e4e3f541fc83d70f0250cc9a6888d11364f24a9a8f108a3300041ab945d02e6176409a80b7039a146443a87bb28661c9e042805900aa033c74045199faa04d405b81e306ae51747778eed0cba01642b880850efe50cc97a888d113a50c49ff851882e700041ab85d900fe3f540148031005e00b4a2e8e1d02e514664ff81f3270d05ce77a8eb30ac2078c0bf8263036d00062ec8fd50002171428c8727005200c4017802d1c92197444883f902e63acc2b081e302fe098c7a24891826a2242724ce531fa9))) (q (ReplayFast.packedGroup 6 0x3c0c005804526be0f120e5c3cf07a2072a78ec04b078d3c6699094cf05dd3c5e98b83429e2b05b40d94f13847e0bba788c23f04e507be0f782729e1b22543db4efd861a3bf2450c07711413c1e74993bc9e0b4bb419d467d8cfa14f2781c3c7077e01bc9af4eff83820c34000930d03cd3bf60f4825905dd3bee34d88a310c13be631d853c9def1b9429e4ef5902a0cfa777c31b02913bb631c94fc9dcb18dc3334ee18f62226a76fc1151dbb13c40a34ed98bb657a276ac17503713b4e0e092de9da314f44048197054107be17181ee90131b5436f853c8fa720243e94ecf82da06e231ac1c103d118c631886350a793b16182942290870e4c421418b80ce062a760c72527450d861cc83609d7f15c48d94ebd860258fa758c2fb2bad3ab61cc943c9d5715bca764405873e1012753c3272b7110c62a18430871715441c54add805e2b7274ec41d2c653a6627896449d2b0bf4ab84e8f861a561a400c05f28951ffe1a987fe8e530d4c400443d86a610f22e1c7290b8508e60ac82388ed305643b4476382ae1d8a0dfc157037d3a2e1808e5a9c9313dc7244e238646388a44bc30f112d1f9e18287e69d0f00f4a7f4e8580ce54fa741c4d12b8500ee01d94ba9d031624a914e7f809e549a35bc3570d6d1d962b087649cfb0d5ca2e4e73861657e2737c3bb290922f603d88bc9cd70144a0e4e6586524bac4638e649ccf56fc9d083449ccb13dc72481470d72041c23f4e63866a18ec0c893309cbf132421585069cb7135cb214e5789ae0cfc98b96429ca7133417e8505269658ea728d3811042079a724c3290e9d38c618284d90f3a4bbc09d958525f538b626880f3060a04ea713c18d2831388e277955e9c3f1b5436f85ee9c3b13ec199875a9a8f136c2884a1789d214124ffc4e51169236e9d7814691930b7416881e8916f13c40878146915b13ac3928507274621b430c92eb281202e40a448a98a0a4e843a7489d8662407a44dc3cb099e129a44bc6a70e81224617182d3110b05b40f44877843a0884049957e904b0c34ab7826c90370be4ab547e789b204f23f1c04f2b591f0e30593ac8f0b0cd431b87588cf71b5c33d47658092078c0bf43f587de0fd426142838aba592a140c283058e0a0237cc4f5082a05122ecc0592861146602783768a2704cc09a87e6897b17142c4863c886315b437f859c8717093c0b4436180ce50f2172c00b26f108c697c9378840b01c4065411381661832000c1130001061e2af93dc8227021ca4740ed80ce206a05ac57d00ce4bd4a01818680e7034c0d74001800238f2001c03d0aa64f32000c00300e63bfc7ea800300e60e44000807f06c22084a26800501aa01c4076839b0ec9027e2088f7a80e701fc0398e5f000901ce0678fd506ae02d4a2e800105d20b7c10d820500060e44000950306ae02d4a2e8f412cb20b7c174821b00060e447ea882105ca5994442965f0d6e0aa47d683a11d0e3b547b8840b04f62e52001c0031e8202d4000809f02263dec1c5819f1dee00bc2188f870caa01cc1188f5680e705747ea8133026a0d541fc8027016e014c03981cd010a3a2c3c181fd2a3910c608980031faa000404f838b033e3bdc2c2815d016a15542e2866304623d5c1aa83f90a7a12f430642319c4608c21c5c00302260004713811300063c4c02c8f41013e3f540008ef7005e02143bf92f509063e1c2e286630afe033c17482df2795044e04f80cf06ae02d4a2e811300b20154740411385be0d5c05a945d05d2086c7a0813502660e2c013815b2962027c0008fd528d6160ca2c81128717027c0008fd528d60d5c05a945d1e820ba416f813500a601d410d82052cb2044c0f181a9016e0f5c7a28031010a1e043bf934d25ea0d8c28981871e4508162c188ac822708140898f5b202a00c43c24205826a3c0c7b4802f27e202140e68781016e4d34a804113826a195408981cd016e0f5c10284830f861f1442394330862021420580311d0d08167768f11005e53e4a7f41139c563bb49f88f10813f01fc0028e5f016a3d0400180050226027c029801900363f54000855500fe396c01580850efe4bd406a80731e26120c7c385c50cc615fc1c5411380a6006c7bd945d00f201d40898f48813f0f5c002807f0a32397c002805300063d040008fd51cb6081401580850efe1e0c97a8847013d14669e7800300020eb47c8409f80a63e1c32a848308623c4c0398e588007000404f802b00063cdc0d48e5680073f5400080b5013e00bc01880031e82155428c91b91dea0d541fc80cf13fe4dbc20488251dda3c0c0ae85850b8a198c1c5c63d0716183228ccfd5000202d404f80311e8204d40f1819f016e0fe47288f1126de033c743409f8df2027c02d83791e8202d40008519033e033c042877f27a254342ec8e3b1cb252047d045d980b602143c0934d1faa04d49f388770aea073405b83d707f253fc7b44519819e14641bc93e71c7639642ec8f148df3027c7ea80010aaa171433186f90c1a02cc30746f9800215fc7ea86630b8a027c02d80b50aaa0ba416f8135097a18b40428781269a1904067821b27ee1be405b819f07ae594ca7f83631cfe46e428987268df33f5404f81cd03c60d540008f0900b602143c0937d06f23f549e693f10a263d6c46d93e68c5b006ca0044bd8afe198c2e285390a761be21c5c5c505ae) (q (ReplayFast.packedGroup 6 0x1a02b55c44301c95aa682f9139024e461ab53d2eb118e3ecaac2c4ef2b095a96341873aad4759849948e82ad43541474a568582b605740d8567785660d2a166c2cd046a59daa0ed41d2d0a3002b24c0f92c915076a0e8bfb2d3f18745ed541d8c3e5072b4ec8cb0f3a3a52b4dc31d067d5a662ff873ead2f043c096568d89be5a32b4ac5bb0cdd59e60d89679036d5a4e2788dfaad230cb4b47c2bd06955a3630286a50e7d17ae19985eaa9a7137c9d687430be61814a69568b86560ac41a5568981f21a4412a56878b0614f2b42d4191c19396e16982a28fa3576c3e88e5aad0708dc3d18e5a8fd31fbc3f45681831a0892b3fc5bd036d59f6198818d056259f43d788d11c9257b435c86192c0959f6158832909ee4f640a380b9020e55beab7889ca5c30cac36d92e0acf70c843fa92eb04fa050c0c080b9043555be1718e26842b55bc3cf4097842a025a0e7c1cf0ff959e60219616acef0a840c08208accb599498147998f321fc2b3ac07f02614d8e2ae9362ace70c6c19d567184820bba164d2eb118e3f241718fb2841f070499388cb0f523eca105c20f0592082ab36c643249159ae2ad81eaacd3193439c56678ba20ffab32c7a5118a4c6a981c4d91d2946a698191a9049e4beab30c2fd09a603e409d533389b203e4999565f901a4dea993c30509b21e7497793269f670ca47d9565d8f363a5276fc3211dbd4c9e3f393270e71596e191958eacb31e7409d56578f3e1fbc12855a1822a13c413f95a1028d59563f787aaaca706ec3fe5651865a0d2ab24d33b04a954f646187791d29516626c830528b21f9a024c049008e09aa34ec69d1c221b1c6fd469d8d8a1b346fb4699aa7a202a28bc69d0a2e1a62b23c31d2b1d3be631c8ef8ac8b16ec0dc5643861e004cb17963f84de0134136563789ee0ca40a353d986524f62743c3911d0d2ab6556812eac670cfc9769386abf317946ce55e987060f12ac0c6832b01556e18e84f3067e4b64aad55e38c3202e410f55e18a6614ac37b55df8aba183aaebc58f0ded57164698750a33f057c0ae821ca11b47bc8cf81db2119570ead0827cab7357b419484f725cd56c65838b6b1c5e2d9aad5c5610c1d56163668752a7df1cc49f754b1918e52c4392832125d6231c9ec958501721ff40dd8220ab0f18745a25585864613dc7248279028d3c4e3978f12aa2f0c3cae84097812e545aaaec6c72ab955fe22084c2aae70bd41a055718f5655be3ca812c946328c451a80269f9313dc19492eb118e3f22ab6c3332bc1557e135856504dd3c8e0de8f22aaa313542ed873aaa3354643d5554991a21d4aaa1c1b1037201b49b541cb83960bbaa9fc8d10f5e22daa9ec8c71c9154e618e8340aa6f01c408d5535ab1e2d12a93c5b70e41548e98092faaa3b134c0798454aa331e54095543d81e650f2a89c31f064e336a791c6211e4554463bc88d0aa1b0cbc1a555098b7219baa2cc7a528b1541e2ae85570cc9541698b833eaa031b1ca7fc43b11b713c446d54f9aa9204c2a76c4d329d920fe279883ea9df134c17b94ed81e604ea034c06900da086aa6ec2e304ba07a2a6dd56d06954dbe395830d1dfa07a425882650e8d096618f936e83c30c3412c81e0a9b303ccb0c54d786ee547c02581e6a9ab14bc29a863ca99f004c01280fca9770c3435586070e813f6635c81071fb152d63008666a9631864af64f219e421eaaa55c3052605526e2c281b8a90f04348625485887e1b4c3508f3ea84b0ca427b94252bd952061ca9048a7970ca49e5547784760a7aa35d02d221a049c8ad545da5d64e1a7cec30509b23e7279acf350fcd5166462873a83c3078417754538d5a09b2a25c5a70a79512617181e6a87b0c1498187a52b8950c63d788d11c91508e27883291c460454a12541d8c56370aa0cc6211b9104a618281292605502e3fa879aa807230ca00c7791c594f2e0e0821b266202e430c93cb27b120960bd8824a7cf06e40d8806d28154f9603694d6a79f039c13953cba5ca57b2793c3351e4d4ebe086827ea747041c154538789ee4ef29c2c4d507c21ce29bdc317067d4dce0e281e88f731ee434d475f847a037413545eb8dda1d7a2f4c601112d14562f585150bd14dbe36295dea61b161c37d51b38d7218643a9514f82da07aa793c63b0c723c9a80fc6db02461d0a80ac6a902ea09c27f2c60303d53f862ff93ac9fbb13ccab94ef580c6544a469cef511a53f66a128e489f9339248a781469f8f16e43334fc5863652b27dbc1611e5d3eceaf6937327b13ea61f292269f3b1ce499487e69f3712a4ad84f8d85b609aa7c3c731038a0bba7c2c30d02f63e0e354826c9eff18643344f7b8f4e1cea7b8c1bb03d13db697787389ed304cc11e93049ecb13641828f3502753d8e34695509e6b4ca497d41df83be1f463e887a09e571ab4137462d866608ec2db8f350d621b6c79593c10c5e18cc15082a30c5a4fdc012811c9ebf13d49de4f5b8d061c027abc31b1d2622da7a9d2ed02913d462e281e89e9b1484a3b4f4b822204b27a4c09d0fcd3c6617182d505d23c627a3c2e305aa09b27a2c10f19953cfe11f86809e772414484853c955b1e644094aa995522ab429e4f378bba2ce279ac23f0d424e92797c23d004d3cae354871a9e4f0c349829321047e14f2791d3bb064a578a790c795025d3bde3758ef69e3f) (ReplayFast.packedGroup 6 0x3cb63288f2d0b123cf2be1c1a71ea95f062c38646af7f1cc4397815b06aa159c29e57bd83e6191abddcfd1293a3d9a076c1fb01d93dbe2a285431edd4d0e1ee854b268610da97bc57d10024bdc00157b986161d0abdbc1d7279942260eb9088af6b0ae4b28535d8856176c9ae57b38c9a17040ed85e6af630c6c1798237067607fc405554989ee0c9c9dd862b0f5e5522bd7c0f3042a53b2bd6c61f1d815eae301866aa76b0c6c27593b49e47030c79157a9860617749ae4f278e5a3c9aae8c30f09ba5742bd3d34b13fd5e960869571277922ee2a988ba82d700e42a8816aaf47418c946839b254d5e86946926d07264a9a9f1c04527c55e7e02c8084a7fb15f49fe579d86f6344a91ed1b9247a093c88955fba5de3bcaa9cc31d09de57eca9c579b8f3a52aa469c8d32b8d4e86275850727423922bcccb530bca3632bcbc4b30a2122ee45d8366a9b70c24a6d5795816607aa386c70b0e1a4902b11d62302715e4e183974f06955e4626d943f0a215e3e1858740af1b0434190971caf171364280934925f55e26437879d25de1f9c7799667813a599abc3d4ab28ae051abc2ce9528ae22daab9c22d2ae521ce44f8872af070c2c7f05781866a1d62bbfc583070d53f62f994fcaefb0bcc19f48078e4a06f44038ea6aef7139428255cf9d061a54ae7577985fa04eabbbc6c308c55d3619388a88c5b0abc3164e3580c238d2b73c2f72e995ab618896e69ddb07247764fdd864e3f721c5c039071558ee17e963a848b0914b564e8180f23a02bbac2e90002174416b81eca33f00bc8dc418980ce0622456c329115921de8cf8876abcf0c8caf3539b8b524e6a9aec4cb26b95dce1918b8eaecb0bdcbb248258aae2092bb8c6e108f5566627495990a095d662389758aedb5db405b576f863a0c6418b8ba2a07f40fc1cf9060aedb007407e576b860204f2bb4c2d105455d36180974c9edb0be47b65767802a002c05b5765aa0a04f2bb1d1f5204e0e5c90057618f3a38b2bafd3292bb15d7618d88b6a5c738c43f382e325c55d6e2759624915f0c6c457575980f20e329b2d3650a0d5d5e2c8853caeab3f2445c405180a20dc2ba9c30102755d461878746aaf755ec4685599ab3221b2ba7c2db05a209b206fc0df01f95d160ad9744ae9b0c1458f574ba6b206daba4c3a324b5395e1808e56ae8f0bdc09e574582be07a2ba1c4c9098e2f2aa9cc2f92a712196a8583fe8d9f219436757418ba20002b9fc3291e3542b60eb81d521595cf69c0836f0ece158c138573ba5da55ca0f7c32b065a4d62028c05103dd537618694dcae7313242638a2cae6f0c3cb178746915313a4454573589be0feab37c5252cdd5cce2fc85ff06ed5cc6192971cae53056cb94572f89d61df40a24049809202dab96c0b1004d3f062908fc0ac3f13acb0f81449f533ea491c572b9a063a2c58e572982ba06bab93c79d1d155c9693d929d073a4152b91c55f06dd5c8616d82d104e55c7e19986e52d654d969b28146ae3b13acb0f81469ea70c6c7a954c78e5a08eca6341ef861a012c02781eeae370e342968444ae334bac9de4f2fa6423cbc1775717a6020d0ab8ac52d0a421ab2a29c15b02c2514a3e4c2f90f91514e29d852928a55c4e40d82f92631468e97795d8a127424c0ed91a2aabf141c9b281489e5709bc33b955f1e5540a68ac9029024e4422b88c22723d91bde29c852f0ded3ece46392eb03820cc47d9570facc25c36a2b8ede83ff0c940ff570b9d164c5cab957098a72149c359570785a21d6a3e8c0a70bbe1f42b82cedf18d15c0e08783252df95c0619288b6acab08dc17e80f1270e595412856d586520434b6a427f825a1e443c987f50f3a09fc16194ec9c830c143ce92ef0fce390404e96bcadff043cb7ed571116d59263489648a6473a9c9918ed8adf71e6c3f582fd01e23a5412a84c50d061d0ab6ad5c3270d07fe97587f50ffa050c0ff827c8413187c27b823706461c9411495f9037a232c3d482088faf4c8c39c42098fae1d4cb6a8208adf308dcafc4f45821a3d12b64c3212d915bde32093b0adbb159435756bfadba5afc63b56dd8d1e5b72b7ac2b1056e091ab79c2b5031a07c444e56f18aca1ad2b77c56102fd405615d9014addb195c90a56e3852e5b8ab75c4fd0eb919f6988867d09855ba60b080230032047415456e78c0e1a943a056e589fa57f2b71c0e10cfe091ab70c2372b430c84ad0567b821a59eaac2c3232b095b7e341964885930cc416456dd8d1a317aa8cd519028d5b6e1859677865659dab6cc2372c915b5e10391caadab09ec0a356d39d0636bab68c6d30dba5722b67c1f504f94f6e2c693daad9b03d4b0c56cba70e1b14b64c7ab275f1fe49d756c786420ca466d55f9837a0bec3e553af846e4ebaa9fc5210ac2550a236c52d08d93f66194953f2b151f3e198818d065213dc7138fd90541092e63a8e2f183107763e787cb0496077279bd5f90bb63cdaafcd5f916c91f0e18887c2acc70c44b3156c586220bbab61c2b50541512e2d8944aac930bf4b249660ad8302641ea56bf8d223792b5ec5d103d5555618f9554a6774cec74a47a3846e1e8ab5dc2fd01e2595eb2b8e94ad7305c430481eaad6f0cbcb4756b5a64e2032107c32d0612083ab19c3292c655ace12182a0ad63063419893caad5f06341989330ab8b0c74ae256ad8886))))) (q (q (q (ReplayFast.packedGroup 6 0x136479d886f25de3bcc1aa879d0fce02742e883ff14593cee28284e714993cce7258a2c9e633a7c72e8edb060a136429a852f0a4e0d5c29c83551d1a21bc78e8f2d09163ca451a94ed0f4a231477985d107fe537c79d85dd155216dc06983c29e5b3c7426c943d156214142738a5e9e533b242824f1d9db61234725943d14793b9e558943d14ed392e26d8e4a9dc717441ff8e2d14593b6e1ab83551daf02341e04ec989ce139452a4ec3860a3afe3ce92ef1d734e143f34eb589b21412755ceab144e10ac52d4eab883a109451c4e89947a107452f4e5d9d12285472e8e89142a1364755886f140e139c2824eab860a0d543ce92ef0fce3bcc04e93850ba20ffc5004e9f87be0f747ce4e9ba6523bca746c79d25de52ac22492fa9d132834182814d138a0c6ca828e2c9ceb1a0c0738f649ce3143c736c72d09f64c42730c4d906aa392c26d8a152f12141272ec3050a1221bc3ce94ed1419392e1ac83552c6a0ff42e88e43813a3e72477d329295522ae38986ae900311241b3403f807e3c72144c0d3215646e40ea920c850b0a2414245c98b8a172411045e78a4214ac308451b9002146c2f3451d80b600bc28e48878a8e166a421c3030bba132c39c482987be23ba3e2c1d92f9d1e2e21584251a811a1e9a784dd029d176601e83648b871374bdc459f860a4c64779459d8812101c74d448389060d8a2b8c5710cba392a25bc40b1d19120e40c979e879b1cc439586630c190186030840910850bb6397872d0b1e0a4437942659f9a1bfc7f541f583ea18843158d7683eb356430f8d5282ab1cc439783572ead024e049819b1ea9024e0498f24824b1cbc396870f0249024ebe180931c7d04962c6846f0de1024e7aa8e9f2fa2024c97a8887024a0e740aa8f4310521f14a1980590f1615c4398872b1ede166c32481f5086239c41328fd283eb5f4404992f5110e04941ce85710b361924a0f86fd00b23d540aa8f43115620a43e294330f16209c9fe84570e5a07d417686f50b0e0ab4bdd87651cd90bb6398872b25a239d4132c1e32b5507d6398872d0c7a5f2c7ef41559e863d54be880930f8a50cc97a8887024a0e7472e882727fa115c02c878b10525f440aa81f50dfa5f447aa872d055a390c37a85430dfe3aac7d541f583ea3aac2a18e710eca3f4a0facf9f0eca39820aad7d1283e167c2a1865d1f4d049604992f5110e5f442b88f550e5e1cac0aa81f50ace0494bdf856706aa056c17685431f7507d679985710e5a3d841d193ff293a20a43248fb91f0212f47da415581264bd444387c528665f442b88f5502b6055413283550ace5efc17680590a82150c0fa8f8b1fa60e943c583ab104239c2176c2ed074a166c32e8f2c85db1cc425f82ed096e12bc7988f7d1f4e4f6c2c48fab1f461bfc329859884cb3d540aa809325ea221c3e294332fa23dbc13283a507463d72132c5710b365f4c794865d1eb9024e02c97d101260e441d2839d1e6250d42418fa31efa54c474841f58a863e9a0aac72f0e56099438a96dc81273d5474f8f552fa2024c7a18155111a50ccbe980592fa2024c7a1888d2866221c9e88483286a15c4a5382770bb207cc7b58e8903ea50a476b80711e7a3d649fe8457271a02140168eb483eb3dac398872d2f823dca0aacf6f00b2120c2b894a704ee17640f988290b36167432486fd0b8610c43438031069a176411581f500b2120c2b894a702aa5e7c3c09433269a593c1e694608d0f1cbc3968f73264a3daa2e1c72d0c863f6a1e6c72b0e5a1a44346868710c60f342e188cb04b234fc15b8c809d3f1cbc39582652de1024e0498f429cbb159c397872b024b099435a409380b25f442b88f550352120c0928fa30cba024c13282631fb63b0c2a1802d1c97166ca49979e8127016424194351d36159c1aa8571294e09dc39884bf05da12dc257872d02b6392c7ef93db1f1239743c58e6d0eca3f4475f888727a24ff40888ee300e2024a72ec77f28664f4444693fd0b3e115c37e86f49c97016424194351d365efc397872b0d7250a42c98ee300ea024c736878b28662234218859f1fb61bf4b6e409380b21d940498fd127163afc06e888d1d8650cca4b4125afa250d4bdf85d903e615c402c94a71eaa1cbc39585871cba3ae43c58e9f024a20a42188e431d921d947308e4b1ce13b26397872b1f3e3f4c725c65d2a765b72721c5670e621cac132816d1fa639c41fc8614824b5f447aa857100b2529ca1a97bf0b0e39742ec81f31d723a7ca14878b04ee1cb444393d127fa115c36386cd0c86049415d816d056e2dcc1138d3c824b3d540d48e4b024a3b247214e4b9c963b263b2866e9d3f01643c582771d3e3eac73a865d010a00b476482630eca4b4475f888727a24ff422b81112f9a3b9a75cc5710e5e1cac396877f28664f4444693fd0c8619242cf859b0dfa1b1c2a18eb91fcd3976bdf85870b1250d4397872b1d1a3e3c7be94290cba3b6c72e9433111a10c42cf8f8b0dfa3ae613296dc9cbb01c402c878b010a397401680932a823ae2414c6591d7d1e1e41487872f3d5f4e018979eafa33d540d48fccaf9f193c71557cd80e24e32be5c72f0e5a1bc4379845704ee4f5a50ec6c31fdd267650e86c513394f5e9eb93fcad0f1cc439783572d0d5f262c181b6af8f01e423883ab07115f1623890109e7b1cc439685890c8d) (q (ReplayFast.packedGroup 6 0x91c3799317046e0c8c3628ec705de594cb7d54618c0218d298bc025002603ea85ec2b7060e524c012801b00265a2c4d9811b021a03f48774ec5837a08a4762507f856e43627edd3011e9d3b8627a843b1dc25d727c0c2f31ead28b619a9330941b0aaca36497985f23d5a28bc3070a2d23ee353830f04dd1f2634687c8914f08dc36395a091230d641aa860b01664d0240fc8911d1d1dc698b813a8bb3499c1f290b28a2f08ec155826e89c308ec155832b053d05ae7da8a430a6a149c0098355004202dc30a8915014e3a2c85090bd0f3a0f747c0403b8bb2138439984dd09be00ec24b86fd103e23ec0e68fdb089229dc5068a2d01e2109c4bc8517114e1dc40b54fdb86aa5204a4980f3141a109c93348fb89be13740798a77141a28b447d84271d162a9e9a58508903f176426f8025002603f41ab8355004244b4892881f016e41fc5538a159402029c476481f86aa44941ab912d0bb2137c26e83110e82180489c8393142a28042158a188077176427084df09ba009400980fd098a00ec40f83110e82180489c8355224a0d5c89684df09ba51841ef907f019e3f6c860840914b151867558a34903f44e41aa91250026008405b907f07be28d4478830102761e74437850509ce289a01dc5d909ba524c26f948107220d54a30850924ce21bc224803b0f3a207cb1d8e8b0ee225e447d816b82d605b48dc549381e629daa30c41d28c152060798a2ca8c303cc5264fdb8026008405b86011d5644e2270c025002603f42ec835509c244947da80f3150d1386012801301fa13147da8a870892143c2708ab722723f6c9d4cac7084a29927edcfb51fb61e74437850509ce29927e9c3272b312a9e1c991388bb3009400983550bb24c4416b8f750e8603f4765844914e33ed454345d986aa3de401280130bb2112407e8ecc8bb30d547bc854f14e22a9c1aa8f7901263c2c01e85d9103e1dc40b44aa786ae3e541aa8f7907263ec2538c0931e1600940098249049e04047664a1181e6588a4f2c4b913ca3ee472e89f709be272c4ec8fb9138a0d5c1aa83c1299e03cc897911f01a60f7c83e44b99fa612e42dd948092ff4d3c39f830f0d6525a61ac83552c2118f606190e689733ee400d835906aa0d6c31e872b09ba4ea4ae884b91cda130c27184f9029a25a4b13807f01a61fcc4bf8a47154e27f45478995099e0c6cbc2497f865228444bf8a2f14e2277c17e84cf2d4128461948a11145a25e426b97849423043c079951892d3288c506896914220ca4a4944b9897214429d4d4810a5e149c1ab83551dae16fa79ec4dd1db713ec288463d8c7a13ec7dc85111db6518231ed49d292e3ee429a852f0c7a3cf45218a6515aa107c9d4549d9f723cf456354979fa2149c29a860f06aa136c1ac80b307f952061ab8355077e3f4e7dc8357004a006ca4094610a2213e4508811d021e45ec7e99186a927134cbc254819f7213ec288946189ba50d67da8a1ea343468451c85e5121946862ed85dd11e1423e90391a103b6423aa01cfb513ed4f8619693e0a7b73ed455b538d8a9a5eda9abc4dd265313e4288532583ae000a97bc1d725ed4c661ca91f6a613075485b50d9860e543245dc03d1175429629380131f165adc183817e9fcf13ac19093649fb70d641aa8fdb02753f7e079835906aa53b47edc139060202749ab89149fa7288c5038409080e56e27e8c4db2c693ed654e88011f233ed41ab835906b63ee47ac850d0a1e0e4c7c88f9509853ee61ab83552f413ed61ab83552f4225b61aa850d0a1e3de47ba931090032a741ab8fb510020e8474f839320a60e7c1c9835712da06ac949496d87263ee44b6835724153ee61ab91b692db0344069839f07260d5c01e855312da06b486c90a5011e07549e394e692db0d5c91948019f6a200454e896d01a63ee47ddc39720bd3ee61ab92869e5b0e8ca40496d953a009400d801306aa008453b835f14620ffc2e88f3a90032a741ab83550a1221bc3ce92ef1e5a52ac3f392fb1de600cc04e854f0ba20ffc400881f0ee2059c8dc930312da05b447881d924025d8c1ca81ab241d3ed61aa926706ae0d5492c8a9d06aa0e6c1cc904724e6034c0d280d12142474c8ff90d30afa10249844fab8726414a7d3c3a10736496274dce9b29553e7e11d830d2b793e3ebaf8e8a9f170c24b5b4f8190de14227b9c15702b21f2a7b7cee30a113dae18397b49ec31e6c7164f5da5d64eea54ece5d1e7a29dc0798a9d004a004c07e91389e7b2a7479e8f598a1a143c7d68fb126213cf654e92a69e77500c7794f338f523cc61838f2984760aac7184e8d80360d5404696269cbb2a742848e5d1d1a0d54bc44e5d9cba3ca44378f2d8f3a4bbc3f383e51de53ca654e85089d1b2a742848e5d10de3a345164f1d81723a62771d76110dd397654e8e5c9d130d5c1aa94f29cbb0d549334a9d9cba0c1426c8edb1e623a247948ee3153a3c747994a9d89b20c1476d8e891e522a7453b4f29891612345498f2914ed3b8e7618e891db63b8c54e8a7714e23cb40a689d89e5b1ea4bae4a9d9db63a24771830509b250f454e8f29887653b40798ee78f3e21542264ee3890e3b9a744cedb09b23b8c1eb841d1d8621bc794848b1d1250f45264ee39db61364771886f1e763ca42458f2c9dc70d543ce87e7013a4bbc7718ef29e633a7c7988f3314ee) (ReplayFast.packedGroup 6 0x21bc438879d0eea1c044888e8b14792b1e29a8527262e1842201c72d09f6143c29a85270c1e0d641aa931108063f5450fd1a1158e24542ef8a4290e705340b7416b8a6a149c30895f302d502d605a87b32649105ea9d814f1cba0c240e094d5066a54ec0b784170c3214d4293835706aa287c7d683c310e602cc067821b0346067ca36860d0c6921ce2ca830903da174428488730cbd3eb6068830903823eb250fc30903820cd40b789910a5e149c2df8a1f159a03447d6c0d32a82086a50fc72d004a14e450f946d1f5a5bd41774e5d8a6a14bc3204a1f9cba287a9a0c09d268100ee01d92b8931313747364417a9aa54ec0b786190a6a14bc3208a5b09ce070419a84cd1f6a140c563886d10de2244188883b0f3a20c451c83cb082e02e410d9541013a04f474e82f705fa17444f5898926de51b2aa0c0d5033a079aa9dcf591dad539e27d872d00360014a7354f3812607a2a73c50f262152761ab8355292f499c943839525613aa61168ea88fa30c043e8549381e644faa32cfb515a93b5e1ab83551dae5192a36c30b0695519625c816f1f7228645038425254d4f6e2ec92b4a76b177c75e531789be183a951c4b902de3ee45118a1914020ca42158ec0a4fb1094503527985f23b62877cfb5158d436617b937aa17b13344d950a58f3a58ea7c6c2f72f5d3b26265978c932353241978eaf065e0af41a5830b004a006cb09811d156e3ed44c84ec785fa5eba757c30715613aa626682f7276939867da8958959b0d5c1aa8acd20ae0e5472dc39d20792b361ab8355249a3cb493e4abd8672053a554d4ed01e653e253bc10f2e3929960878a548fd30e443f449e5866a3b1a4d2c8151e9d261eb93886e92e710742834289851225a619c94c892873ed45664925a69653b248fcfb514c91df6185968e85130a24197877d2c26009400d811d156e247a3bec28909fe2494a86830b0efa25cc95349258512261c15886f70c6e25cc27584cd0a0621b49758925149a4eec4a1492585125e0c266897309d6140c43692eb12d2533c897835524b611249519709146a24924b4c28909d65e0c266897309fe124428184fd278221b4b0592eb124b25a449293bb13491df624893c10ef9261e14482b10ef9259618382b92a19247e29785b9214a0af433686372a851df627f84cd1f6a261c4dd435bac76247a144d40312ca0d6c4b984ff061e0a243be84a909fa545c248428986ae0d547dc89e5138a4d3c1e083bf0c0206ac14488e692cb132c26489f70fe2272a1adc35b1f723a244e2435b92e60d6c3be84fd1d1251923bec9d109ce25ccb05892b0efa4eea1adc35b13be27644b280250036004c08e810101ea043c87a4a5985aa543237bc32f27621d6427e86f6932329944dd8991150e139c07a97a49367140c9a5963a92e725cc4d980250036296453b93c11d9204745548ab786660acc36d8e5b2ced2aa63f884ff09222aa47dc8e61143d2aa600d83552c7603c43cf87952cea589a53bcaa91365297e192978494b326cc3f88973156e1fc4124852706ae14e41aa8a7714ca2af43578a5914be1a3c94c839324f12af64d2832f2c263b2454ec0f12f4929de2108a598fe22a7452c89ba92e726cc52c87f112e6269453b89ba92e726cc3f88973156f274453b89f692e728d44b94ab185720d2a554c9d108421fc454e89f695270444bd7497392e6264453bc4211539296626684ff130d26ce4d98a2708423a245004a35855643624d9c427083a3a245034987af1a05ba4b4c4cd09d604349de87ab25d61e54436812d0a0603cca40841d149925367c6834a92130c4430087408feb0c44abe47f189be25a23f5d6612b26113a3f4c4971f711cd60988795101e0cfa1f5c08d07850d6e1ab802500360d6c9e084fd0db2046c2424259aeba043cab84247883e0faa0b7c14f048e0af429c85270a5e14d439a8aa9048e05bc4a690bd130e0bf4a498ab10fd20ac44d98237063e09543f588c70fea0964aae8abd152613f4b7b4735848e42f44c382b1136608dc39a47a38c0257ca39ac247217a261c17e94930e6a09543f487a28e6b091c39a87a3857a2ac239ac7ef117e1fc43bc90bd130e524c3f4873529563a5455b84c52be51cd63d190bd130e0bf42e886010e6a2ada3d1c24702de253485e898705fa524c2938025002624240bf81bd057a0ac407d8ab1136608dc18f87a30fd209543f587f10ffa1de424f8eaf03aa04fa3f4c69114ed1e8e75487e904a1091e1238ab7061642f44c382fd29261e8c51a86010e8257cc262813b2e121e6c97590ee946b05bc4a690bd292614d42978527004a004c29c8aa914b2190431080fb222d1e8e0b7894d12121e8c29c85270a5e14d455482291e4629623d1c16f129a06f41238ab7061642f44c382fd2f0654341a58a35157a0c541958e8b0e4a1e8c4d950efaa1a59dc55e93871365091e39993da82df05bc55e8a59065a42f4a4980250036004c27a824706960c2c55b94ab0f364bac07d93bd13664f04549811d021e43ba763c6370441091e1588247156242f44c389b3046e592453b424782de2af452c832d2926584c1598a93136613b4bd2416f865a091c27b8329057a42f44c3949306960b4c1858ab709b25e1cbc28107021a2a4c0b789b2848f4f6c55887490e4a0cb485e898705fa524c29780250a721cac185968b1366))) (q (ReplayFast.packedGroup 6 0x19b247ad57b2ab10a260a6816f11ea0a244a1946509d21334282886d123e05340b781f5118e55647ee8fb513763ecc4ac48f583ea00ec478c6010cd523b60538a10900f0aaca7d4801865222da3f4c2bd2ba51bde2db871e8c1f0c9c403442d80761bda1fdc32f0eb107d60fa842d07f65e0c7da891487f710b41fd814d02de00ec486860f13220cbc3ae84fd09223a32307c42d123223d40a6816f0a731334733442d83ea05340b7835906aa10b41fe83ff0a72131426f85d109d629c4282886f0f3a4bbc7798fde8a5f133478d45018b6e19b2216c14d02de027427584cd0602589409e43fb83ea140429c83fb11da286404e814d02de1334180813d0f3a21bc275927d0a050fee0fa8501029a05bc01d852f0a4e1fa421685bf13220fec26f891f21de4eaca3243fb83ea14043f4842d1f7214d4293835906aa0fec307830b100110b62168acc900314bca3747e983ea1404069853986b20d541fe8ac707fd10b60a6816f084210b452d4501807619ac29c814d02de07d4bc188010ba214e475180d3029a05bc0fa978306b20d541fe84c509d61404437879d25de3bcc48a8a870ccb0c04a76453983ea5e0ca1a41f5829a05bc4788a0706aa07d43f4925f06ae49fc33288f1007614bc29c8933035a0af415890590dee1bcc1cb8a23133a4b42499c1f524721fa60a685350a4e184433285b911e21fa40098021016e285485946658a6a149c332896d0c2119960fa88f100760d5c1aa927f2566497c954839512da24dc90841f583ea26242e8803b0cca1964a06466583ea23c401d85d10cca272c5668989029a05bc19c835706aa28e4553893d23720674a098a7b06be498492691d100ce07eca3a41f58ba200ec33585d111e205340b7852f0a4e287c2df830b13225a44b9c978f0e224a8c7dc81f512652626478896d00764aac1aa925d1312483a4e5c8ed1402177c50c49898c9e28e450c835f14f523c61ab835511e20faa49ec1d70cb22432478c93d1d1226241aa8357078206ac8dc85350a4e184447849c583b6075490848f180260d5401092b5016e176447890b293130ef429a85271d12184449e8989143e4ad24c4c5350a4e184400d802106165e3c4c489c506960cb4065493d829a05bc7558289127a00ec266896d077a271405c866b0ba25cfc5348a471d7a24624e2c013004202dc06a496d807619b249ec14d02de0d5c1aa83bf0b763aaa488c7730e7123c60ed88f090e70baca79459d87320e9481d44b7896e16747d184111d2112de01d83571f1212dc7be409f80760d5c72c8e3b013e3e82201c61f0c3a24f216bc4d1087603d4ae7403b807621cc201816f1fa2180c3f8835506b2136c1fe85d1000239b404e86191c962a1c26982d690e724442018872922324444b684d91e0a290a4b6c4d7122325b4201816f0076271431b892b13a24eec3d4879d1222567c4fb8f491d5127164b689fd080605bc01d89cb144e2714488959f2805271619484f70e4a100c0b784b90c321e6c3d292eb118e051c3a989d108360f2c4e284a7090e11644ef496d880605bc25c896d1eb139c625c850f019e3dd24b6ce7112d93dd600d800526220b64175809303cd3c16201816f09721434287803b0036004c010872b2b3e4c4405b800492db100c0b7803b097218647c8896d1d12288c50083df05ee57b4a88813c9ce33c1401d840302de567c5138fad1eea12e41ee80011ce13eb67da8a429eeb12e41aa8f751ce13c16201816f0026008405b8ea9a9ce12e2513c40302de3d6425c4a079d52289c2138a069d5310742108a0088073aa4201861906525ce4acc4ed79e0a5d72754cea91d1200ea754c03b0512288c2018a47084e3a8c01d8355293a034c33193da9d470d5c1aa8e5da4ce3eec9434ad5a46e489c1ca9230954f0d5c1aa8427152f483c8fa839524012a3e0798a8e941b0c1c5064a5583ae422a51ecaa72c75262615e82b72e111f5e3eb95ec9003108448f4403899a00ec3f882890c32100c56a83292b31100e27f880085af5194af68fb5119624543ce976a80770d641aa803b05ae05bc4c48a3d09be5cd41fe860b013a13ac2014a3d85ae05bc01d8a2f9f6a4ea24c4c2d702de3aac01d4403899a1414437879d027a0c04486842511e90b5ea6a82d709b63f44ba08e6c85af535401d8ed7004a006c16b8403090e533c08e850f029a39b44c4841f290228bc0878ea29313295452689d1082f043c7c644039dae535401d82d70806108c2148a2688073b5ca6a803b05ae280420f8a0685af28e416b8a1906aa29eca6780f306be3acc73842d7804a006c24394cf14f6047454b80f3021e3a8c738416ba84e1d6a01dc16b082e535476b801306b20d54010803b05ae100ca5e80b685af13744c482d7269d00ee0b5803b082e05bc2848879102a28f445788e6947b142443c881510de3ed472e879d06b20d54754973514793aa61ac835512220c04266934102793976a0190ef122a0c6cab94a3d8a1221bc3ce8e8b1d5228e2488c8e71d16272a0b5c4170a6a149c30785d129aa05ac0b78001131105aea64803ba9aa1cb476b814d02de264401d816b0ba2124427e8001262105ae01d814d082e05bcb1a816a807753540a6816f13223b5c293853909522444356803a922353540a6816f1322105c563832f09521d6c35c84cd09be5e3c34184eb0a06) (q (ReplayFast.packedGroup 6 0x175e00986308a7b004c4044535802658c2293c0130bdd147e009962e8863004cadb43cd8026566a1c5c01327350d86009940485db004c9fb42e180261d12082c01302090a36009853c804f004c0134265860e25320c4c4fd0db21d5a0bbc4cb09d224420aac4d12b9d054e0228370824b230c3bc963a816b024c05a8ef11caa076c79c40eda346203206ec2190c8d02d604980dd016a3c0206ec1d703aa39a205ac1d91c9d01ae0928f95016a01ac7e68f55035a38fc1cd8fb0816b01ac7e68f5502a6004c7aa81251f2a01ac7e680dd02ee1cc4397872d01da3f8c2bf8f43016a14f40aa8a2082ef1c5c7df415588ae1cbc39686f1143a286a05ac57f01263c2c39885590aaa16c47bc80b51fad03b60098619030201ac7e681251f2a1cc4175872f05c21cb47a1821d03f603b44978bc70c3a512c5e0415383463c9206ec06b1f9a04947ca8f5501263c2c0d181ad1e4a38fc9fe802f0f0d01ae7df81251f2a05dc7aa806b0e1e0bb479280931e16151c0928f952f96161c7f183611f6101ae0928f9500d638fc1ce80931e1600bc7f7856f0a8e16541a781530e561cb40aa8f2501ba507c37e8265051a09dc0c4945127ae3f5c3e087bf0d861af49be851f1af2175c43a428d824a3e541ce80931e1600bc2b785470e5a0a341e686c7071659349e993cc879b4f5c3618ca0871707342ca82650dfa0e740498f0b005e15bc2a3834f02a61cac36386bf2c9a208c413937d103a22340b485d7110e09247eb864926c50a36395872d1af21b1464f41898e5e1cac2ae86ac82ab04947ca8f4300260e742b780931e16151c2ca872f01ba507c44382650ca619647f182831fad03761ce80931e16016c017949480d73fbc7aa8155034204947ca8f251eaa3d0c1c5806b1ef2149c7d8406b80d6024c78585470b2a50e47f582650862062444480dd26fa0a34766438b824a05dc7ca41559fde04947ca8eeb02aa3c9443f817787323ec20aac1a11ea904967aa8fbf079a04947e6942f289a3bac76681ad024e38fa092c3cd1f7e04947f78f5501263c2c2ca85470ada05540bb8ecd051a4df44448fb1074a38fca1c82650b3219747a1417781263c2c1e68fbf1cfe14842af87671fae0f5c1c58e79006a076c0b382750f6e3a843c68176871705547d883a501a638fa0aac0931e16151c1e68fbf024a3fbc7aa84bf095e14d47758155051a3b3473f855f0ece10040698e3f01fe00bc3e641558f664df497a8889285210c47928feb02ba158c0aa428d81263c2c01c872f0e5605a41c582491fd61c5414645359f7e0f340928fef1eaa024c785975908e21484a548e7f1fd63b34218938307150f363c58e3f0a6a024c7858f790aa600f47df8f430fe23f34a178eeb00ae02149f8878103ae4d347eb836307ae3efc7aa87170b061cc439585550b7e068c1e686150c923c947f181cd1c551fc63c58e3f1f623d0c29a80931e163de42a9803d1f7e04947f7856d0ae219749ff8f25111a22f4a198471010a015c775478b8a6a3de47d88f430a4f024c78588290a4d14d67bc85351f9a0e7c7d845359ef214d471f83a11f6114d60d68f54824b3d540928fbe8a4f034c73c44b981e604e225bc2e305aa09aa216d1ab23710d6600980ad2e590d5e00985612c950d56007942a83eb0f5c213841d0f16354a0b7c16f03ea42ac1ee909c83eb0f841f2925a82df4a7c85b83df24d5027e7ee92e52775018611d8fc880772154419402590163d3a010c411256d004e00981f4803718acacc401382de00ec29a852706b20d5425c850f0a1a004c988872b123e006c067866b1ce20ff430a401b807612da009c025002603f40b7864906ae006c1aa80210f1e027c48f8a4d01e61fc4acf8e7b1d6e3acc75d80b700c239120b7c03b02de07d425c850f0a1a3c3c73641f583ea053a0b7c03b06ae0094009816f0972143c28680fd085a2a3c0798a7b149a18747ac92e908124a5a216cecd1d964c420b7c1f502de10b44ec89fd13d6131c274850510da21bc463879d1d4e24ac40388e7115b03ccba9480789d2141443681f52f1a3ecc4cd442d82de13342168ac914f60bdc403442d82de133445684e9063a1414436886f118e1e74ac7842c915b1334547975b25ad224627d8756900f249450b442da9de2932201c2f72d350fee199875c86b718749624289835207aa0fac89112b205340b7835b09d6141c43688c7051207d41fd94651d4e22b473043fb8e5622444ac814d02de0d6c275850710da231c975828908060fec75393bb14d1100e4488959029a05bc1ad84eb0a0e21bc3ce886d25d607d4184803b065a50240e08915115a02e4b978149277a58ec08382c1137e265409d8807052a049c0688e3287f7231c4ae84032bd90d6e4ac803b06b6138c9d8435b912205340b7850710de1e7443692eb065e26440fa830900764ec41fd842d069613f45068291122a0d6c19293bb14ca051a144c959029a05bc14484eb112207d4184803b0a0e254c4388ac90eea264456190ef276212a43a183fb0d061ae43804959829a13340b7495385120ca40a6816f09d622440fa803b0a0e21b497588c7029202e4a04895912a5224614481f5029a05bc7558891145d25667538fdd14b5250e1958806927b0aac9ca4937864e5eb2499c32f28d9246686796d724412456196933085130a2401d890d8b72) (ReplayFast.packedGroup 6 0x256c17f81bd046e1f2c3d493bc84131dcc104832b065a248c367c0190046046c086834722d108260e784eb0996082437e877306560c540a88019004624143a795ed0ce215cc3128aa70d26046c56088d510c229dc3674ac182ba2b048e5827b22b52b060ae81fb021a454a55cc619123207f40fd90ca954f073c265877306565e344af4905839e1dcc19588d10f5e24149c3895e920b429446548cd837a4f520e7c209071a1dcc196832b065e0c544828ab9135e2524547898282071a0c008801f0ee60b443a184df016e13140118103065a0cac197831514aa073c4c989bd12b6291454582fb046e06f4aa980a701f21e6c72387fc839f008c0088103039e257c4b580a7119a5daa0e7c2fb0e4a073c49f89a7145206f4b4141cf85f61c940ad81cf1246267c0de9553014e03e43cd955720e9073e17d872502b608dc54789352cc203e4053879b20ea073c83b4a8f846e1c94afc87a9270d29563b9832b065e245c46f88e111ee28eeb3088cda8ba1e6a104c6830ee60cac19783151c9e170c104891711be243c47089050d8a55649d788cc8413393c3b9832f06560cb418a8a5513162b3c4da895505f61c9411b81bd0ffa1e6c745820914765e0c5604a558d06170c196832b065e0c541688a8f0e86131455384e914aa257c36288a894ab0bec348893f14aa269a553c9930d222a2a547cab9135e25244c182fb09ee29560de95e68ee71dcc52a8a8f0a5214ec39586af1c9e3faa547c2bd0ee60b641a54a558ee60b64558877305b21cac15b945284db09b473a826a92e314ec35647738022057c00c8161003e1dcc18582ef000200142e893ad016d22ae294853b0d651dce3b988ab02be00640b0834914a91dce4558e330ee62a9c485891309b20c1c46f815b151e243c1c6890512e221bc1a288f2951f0c1c294853b0dfa2a3c357924a954f5a1418385290a7616e43578aa7249538ce0af801902c22956a4782ee8ee722ac3b980d302b638cc52a90951c67056c0ed81d9234922ae71987730a5205740af853b02c2056c177834b057a06cc15b88ab02b63d047848fe903ae2a9a727ce45159626343488a829c8b39144ba868d13151dce00087732641392e8d391ef03aa426a722c68f0d2a29fa3b9ce33060e1dca71fc4d92a7a1cea3b9c07f0ee6053471f8ab3099a03c4a7c8e949c7f1dcc71dc4d92a7a3bca3b9c98d029a13644c184eb0ee63bca719c15d02b60d240d74ac982be058418497452e820bba536c60b06225d12507c019004604724cdce412cbd25c6977879d05fe46a24b3c23726651ad65648e82871b0e34079838d079303c44ba438d829a0f241c6897513aa2a0c18d89ca8793008c00880fb07922584a77879b0f3a4bac40686b512be4ef427a89708d6b247c201899287930e3417e96610f3a20341e486951e9e27ca1e4c5290a760e3435a9148871b38cc244848d1336259c00c8531071a14a40088375004604041e4807f01e629b21e4c967003214c41c6852900220dd429d8023088a040426e872b0a1a053408e80f314da034c00284c30792134c507897b12c210eca7784f1021e1e6c7528804941f0bf4554496792ce283c07a814d04b22702536ca6d1c76449c1d0911a9c770e5c1cd911c94db40148018393200d266e719848914da25d4278810f029a2754078899a9c6738cc008802301f638ec0a689d505fa137428884f91eae29b271dc4dd265203e400c8023023a43dc087810d13560ad488a4e33a6ae25ec0878023003204740088975020203cc87b4e2b821e458a70fc0230032046c0869168993f59844ea4acd85fa5a82564c8c5102a5df2563c011004605840ad80fd04d52b0e298815d0a76058414f82a506661bc2553c90f151f237c3478912950f13ecb054a7b89d613dc27a8dc894e33d4c1a14a6985a20a7a2e7c5ed14d21d7425484b5269e0b542e74a6985a20b749a784ad0b9d29963c3939894b71ba44ec4a4d883e560a523c583293d290e0c6939494730884329821a945f0a34473857f077d289e19683070695288e10a94aa94433a4c0a344a589ae03cc25c835f0f421e7c41a885507d212942264a1f844e5c2a50ec7a90f3a53ba50dcf5d0f3528660e494fc942f18647604a159cca202a508d2ed2775281e30c9424940324943ad49fd8dd21b8c14649f7863a27aeac592d908050cf617c833c92a758644a988b686af07049b0821b263e0d5c0f3477185ee1dc420149df81ce5e6a4ecc4fd0ead274618e89cb85e626fe26c96a093770b2c45b499d8e4a3b824cdc31b132b55c40a34991861e1d0a4c4c4fb09ba1d6c492875c92db0bcc7a7495d85ee5414a7647eb89a603e43f54959821e53fa4a9c8550f550166017805928f2529a4a6c5810cfe0a32497c743095212c43ad93210cf5120e01883a1090524ae18896632d5a4d3c2fa828c924b161c9a785c50209247e36d8e1c922301d41c448e78b8a16241464887891a16dc38c4877898e141243ac43b09ca1172419c4eb26c920a6025817306ee209e2b18746812b171c04a83d48027004c978482380265cda404c0131f6d201e0098f2e8fe3004cb6847cd8026534a3dfc0131df11e360098f268f17004c78c478780263bda3a2c0132b951afe00988768cf7004c33d46bd8026387a289c0130a25194e009964a8507004c1414631802657222f7c0131da1)))) (q (q (ReplayFast.packedGroup 6 0x14ec0b0815b01fa1ab4139963705a24e8c48242098412047449f826112891bce27c80190046046c48b4261871a0bdc008802301fa1bcc341826112d63fb47f7831526411bce1c6816102b609cc16896130de60e324a2c93f06360bdc19f896b101a1a0c3ce94ab01ce26d44d58e2d05ee0cfc406879d1016231c47b89a51492257c27995c6927f0c6c4ae8a82922f57c4288420984120aec1c646f389b213e417b85290022008c6a3837701fa26ac379831d0ee225ac47b844924d923de5148f8f11ed1bce5228f8f122d0826298853b04121bcc15689b507922a0c56884d30ee1082608e83390022008c37682bf041203f44d5868682a30c3414f411d823a269c0a88a8705ee3d5c7a7894510164bac49f415182a2136417b831b1eae5a844bd415182be056c4e087e7013a4c4c0a849c18f4a231477985d102be056c96f8151863605424dbc22d2e2e219a0a8c2f7067e20349778f5702a126d672283c91ec926ae0b0815b2911269e54f88ff85ee3d5a46bc2ad14851b2e341880d13be09c214fc16102b609b20a8c8ff10ce2a5208ec151071a14c40ae8019004614ec0b086cb0df60abc56382d1023a0a7a3a8c31d05ee13643a846cb85ee3d5c0a8838d0d960bdc4d5963315451d464b595810ee11b2e0ae82af1381054617b8151134e26d418e89b711ae2b2c54c84ef12ba2744201859f12d6202c2a488c70ea2571c2e086cb0d923bea4e0ca0f054926de4da831d136e27ac54f49b7936a0c7429d85310de20bdc0ae816102b613644fb896b0ee21a0c34780e712f609cc16896e8936b2b444d7cacf05ee26bc4068f4e935f4bbcab38a8a934f269c55189bd21b2202c9758ede934f0c74201880b118e269cac589ab2ad229424d3ca991c4626d24d2c4fb1a8d264e40592eb118e238a4c5c2f91e9d236635c8958915b0be47ed88169157456c13d92228d6b1ad416393328d9f13ac9de468791b21b3c0818687115a27bc45582ad136a29fc4b8c31712b925aea91833e8d0f236434186cf020614a429d86fd0d0e1abc156896b13e64bec4cb88b925d64ef427a89cc92d70bdc18d833f1016203497592ef0d064bec4db93bd09ea2982380c6c70e0124fe9dd8a5091bf0434a80468791be1cac37e88d90d9e040c45582ad04c21a1c2e880012642008c00c811b0636040c4b5833512ba269c49f88f7021a089c8ad496b8636057419b82f7067e202c40692eb118e1e74471895fa9de2a2a471d3d92bc657b246fc8d90d9e040c47183010dfa14a429d86b3055a237a4aad063231e049c89f491d89be5a62489c6370439243e2758eb491e7131cbc648d991e61b3c46c82ad0022008c0b0815b01fa09cc178890492170434bd749059e9e202c40692eb0f3a53bc4d393bd09ea292246cc3c911e6236418d873500fe3d3c406879d10164bac18d8137013a04ec24c8a25029123ce45686cf0206004401189ef11c653244f0830111e60ab44b080fb01e2275464f964909a62aa4348879f058e44f44a9885513b6547489a848707422702479c30111bf265c08697af13a9081e10381fd239122b636782bb1159236617982f511bd2356b1d896a916704340964773878206b41df43c981e60f22367c6cf2e5201fcb428595020605740af80d11166238c48788d50d720bdc3b983150632086c46c48d586362354097879125d6051c27a88f291ab0574083810d054a2382459c8b311aa0bd408397290032034403f815d02be008c0b0811d0236227448282a108e61bb418d971112152416199831505ea2414113890b92b613dc5104905862a0bd4556833a91ab22cc08397290032034403f815d02be008c0b0811d0236227449388d505420ccc4fc8f212c6d235635c86ed122627e2459d72901a601fcb42815d02b622cc152890502ba0a942ca815b05ea242c46a815b0636043419f8735101e039c3ba87050d0609c4078895e92170574152815b121522ceb9480d101a65a142ca815d02be058435c88b3113a0a7c56186ed062a24744b88acf12aa552452e497185ea1dce3b9833e923b1ae44fc8927122755244e648b38d72056c4598905920a265a459c15b1166242e4da8905821a2352459c2f5116523568aa914b03aa4202459c703134a22ca3b9d5910e051a6634c84028d9f5a142dc9729020605740af815b01a223548f886cf04365d3c3b948d581a2040c0ae815f0e2222b456382d104361b3c8f648ad82061dce1c6814e8e9f08b490f46cf8d9e2364493822d12a11b3e36788e30456242a367c2270452279a081c1030ee60b440b0815b056e09ac17fc011004603f2104c52912e1073e04685be8207040c3b9832f06561b3c4de410382061dcc19681cf11b20cac1968923123a1c9400c80230236043410487a92c6d0826195832d124608dc17d83150fda1f2c758834722a9073e27b87730656073c10482ff12be053472989ae85ff008c1958019023614ec19785310de60c5417f898b0d8a04341a3916685ff1c9411b95f92d96243a104c1cf0f3a1dcc1958209071a1e7417f89832cc229ca17fc79d0e4a1dcc18a8a5505fe5be44ba42ff898e22b2104c95f2cc2269a0e7c15d0ee613dc46583150f52052405c831515721d42081c773065a0cac19783150206073c4898ad1131a26dc5478956839f073c3b9832d06560cbc18a872309d608244c98917137a) (q (ReplayFast.packedGroup 6 0x14d20aec0110a4d056e008851e82a30044218411d80220f32082c0110715040e008888281f70044170407380220412031c0110519009e00880268047018ca2a401f85361d0a00cc5d11efd00460088103003e05740ad8f43128a0d1c0394011829e004447b868702a214c4294815b02ba057c18881e701a606cc2df81cf2e8a137400c8173004614443b9806589f24d7a011c0190d0e00440ad815f0622079c01188f702a2073c00f97450ba200040b08125029a033c298852902ba034c0d985bf01f60ab408d817307220ec4032801f0d0e07340ad902d234a4fc48ff40fb8a6e14c415f86350662191c49d922080230534294853b04c20e34357801f023a27cc4b089db0022008c07d80f1221509860b08687061a056c17f82730d06057c96f8261056e4c5404e85d1023a51644f949df8b7638824edc9ef0d1e25824eac3411c822032081c15f02b651ec08149d194224e4a31ec6210c79077e05381df1d152736047897a938f176c2cf49c589aa0cf24e0c4f90912351a31ac72d06664c820b8c1710c690a6633685c50cdd05e60bc8808808706dc02181b085270a6414982ee801301740478008937f0904afa46118a661842475d38d03ae23aa393c39b0e4d26f626980f9089d26d626a83cb094d26be3418f34934f155c2aa873e8243003c005812082cf0f842a681671e1a5eca4cbc13308625dd24c9d7a72c752636405840286af0cc40e0821b032a1cac1888357086204ccb38435786221cac19881c12eea4e5c1ab4975938a42424afc4ef2eed237e19088de8973134c25c4957873e3cb24a6c2291e4525260b0894c927b0c24b2843f3865624f2175c2dd05d502561f9809490e70b6443941dd85f60772166c2c7059917be19885ee893b13cc24e4051ae46014249fc3212d9524d62aa953e924f0044b2141e181260782412c55510491e2e15992e085d70bac3c5492389fa4e7c50c89fc91ab13f44fe875a8de713f4185832f0d95090e12186808d9728049d843c9865e584a0f2cf5d10d90546188893e822702cc7f2401f8d0e14dc298815d02be05840ad83c9003e0c24ba281e70ba200040f281130c02049431f834706560544067829f9572439c0fc91e882a3387c491411382260c24ba285d102be056c0f3809d1f3a05420f2c15f02c21cb419782ee82a3057c0ad830903ce02740598a3f09ae054409c80e7056e0a7a089c113131a0bf40af815b0612079c04e80b3147e135c09e81518f4220d40af815b0612079c0598a3f013a5d142e88151029a2aca0a8ce9d14c1044e0af815b0612079c04e97450ba23e7200fc68702be056c00f974525be0c440a8815b2e8a0c444f9815f25be1b2cb5189d4803f0f24343815f02b617440f286f305a20c540f3809d003e044c536895f12b624d200fc15f02b6079c04e85d10c02180c4ad801e8de71744000815f02c204943798112824b1cacb62411382260bc418686cb024a0c6411589bf1589049608e89571292049477946f38ba2057c0ad86010c06047400f86f312ae25247ce8ef3013a230c0f38779061a249a379c60102be0bdc18c88d50de6256c19f809d101a4c543ce8927ac761b2a46ac319102717442cf401f82be047400880190046007c51f8a311f3a3bcc04e88c30ef24c5446a41e58ba20f243438813013a07947ce89f283cb07942e880010c02033c0af81610e560bbc18a89270032008c4c989750666265c08d94869327249c06189cc90271744343815f02b6079c188830d13e638ec4b043c990261a1c0ae815f02b60f2418488e3934e4f821e4c15b11c627cc4c983c90f4a271c46280b32d7a3bca471c15f02c21cac18897450ba200041778331066a265c4fc814f1c5e23dc4f743c982ba056c1828e411326232c3d487a511c623144fc8ed90792279a4c9c4d902be056c3f38e95013a4c4c4b048138d0e056c0ae82f70636264c7a7880d1026390441b89af0de613342758504935f057c0b0815b0e560c44536974503ce174404e800112b60bbc19a8a4493570cd417749a7819e079a4cfc31d0b3d264e4c98f4e93074f640fe95ec822714dc294815f02b6079c089974492f700d49e393cc92eb279c4fc84f725ce57ba4afc22b146e256e26b976492a31884910493b82ba2ae44a8893b0c3a256a0e7c5310a525a140e79728928b2b24081464584561914af7493f8c025d121e4c15d02be0f22489c31128c123deae8838c91c30bdc26b813a8ea3187ca1246f3823a2aca365c15112c10f2619a8912853f05840ad830d04d505460a8829f12ea0f2496b879d10de13ac43b429f899a0c6c5664151823a2acc4c196a314e504760088023023a054407e829f0792122472785290a761ab48a4429f927e04740a884890a5214ec3568023002203f44d5848706ea082426c88f70636167cb33976484130c6c4ae4151823a0824379893f02a225140ae816102b61d4414f86cb05a20a8437689ae8d97056c3a886cb11c226f47c789a5133d1b2e17b831726f61b2c4b54945927e1bcc4da4151927e1bcc4da893f04120542482c4f91a8d1bce104838d04c32b1c18686868413098410486b9023a0e3415786f284c309844da893e84c3082435c8261023a13e42948011004614ec0b0815b01fa1ab4b83827284c30bdc18d833f101a1e744af82090d720bdc19f880b25d614a40ae80110046) (ReplayFast.packedGroup 6 0x3ee1d3805113ae03ec4e1834d06a6134c079844d10ae1e9433288e52b3e1f0c4f4842913910e9e02889cf00a213d42ec89d7091227c442689f501f6270c27c87ad12520e9c4f48a872b3e27ec472872506a60d4426994bf0cc90e9e27a834f06a20e9c41592eb10764ef420989990c3218742f589fa8bb301441a78351029a17644fd8777139e13d43d68929278257fc4cc861914911eb61928a0e8eef053402885d913f61ddc4d289c88eef053402880fb1386106c4e745d980a203ec0a689c306a60d4439289051392176421489e909ae13dc402879b11723a2c472959f13ea0c1475c45d9829a014448289c90e4a0d341a9835109ae13dc4258805106a1e6c1f383e91d163a542e8809d11ca453c4b1444babda102c9ec405983b6016220cc69108a1014641e80511422292a028c0511422106417b831b08960cfc408882f13fa0e9e1a6834f0b2e108c1d3441985ee13d418d85d9151a2a1c4a2841927823c1c4d4441989ea0c6c1a78351128e4eec06187ad25d61ddc40584190676186411397ab1201176627a831b0896027c4c692eb118e05240a395ed1c9202e408386190d721b144a096811351014650880511455112e514805108962844515444b89b6248c22543a98d3e073a028c82d13fa0ea427d960b0636176402880fb1e7a1444255885b146e24c44cb8a2903121b64319847f08f601e49bc4931928227cc525485b81f6282c5028931143653ba2ecc05107523cf442d85d893e7106c507497789ae2b3247cc37106de002ca7143a9905a27f45208a1109ee03ec5058725069a0d4c1a7835109ae0bdc40288030f3620ac45c87a92e8e3a2c9ec809d11f202e4acf8a8501aa01fc9c283a892032514480405180a2112a2ecc9451541014641689fd091227cc50884f901f62a3454093c12c1626a44a0831700a22a14acf8a1f11f1014617b84d707ae59942cf896b1f1e5d944bb868311f202741f080510bb1294e27b880494a30dbcb9185630e7d27f65088a7893e713dc392835306a227ca225c945142229ba01dc3e70076112a416c82d107b03ec5088a0a905b10a4508882d09ea292a416c2f709ae0c6c07d834d06a60d3c1a88faf1006212c406882d107a20d41a083e713fa196420983a71409292620992f3277929161168f171d15290e17b94ad1d29283e0618a0e948308245464a3f866a14c251bca11150928c64068402945f1a0c3f54a2994222a0250ec6910fd528461a6835313b7134c0798ee729dd268eaea833a9313107c41f44a7869a0d4cab3868d27bd03ee4c484a7134603ec79e89da9313268c07d8f3d1311283e1a7835109ea10540a449898636129c4ae8a8c894f129c26980fb029a268c26e851109f229bc4a289d6894f03ec0a689a309ba144427c84f706521c941a98351094e1ec44c488b714dd2626392835306a213dc25387b1100a1e6c19484dd0a2213e445b898893fb0d341a8864f0caa0f9a4f9c40309ae58024d1c9f31346216e391835306a2216c53784d11c5a1e6c40284f514a5216e39184d910b527862eb866c934703ec27c851109b6131422b89f313fa13d44f08a4b13462806079810d144527f6391835306a220143cd88b913fa28ac18287e7270a4a9a4fec72306a60d444028f6093f31ec40a349f381f60d4c4f98aa109f2144426d8a85148203cc0a689f511c21e6c3d292eb14c613d444d93bd0e4a26e49e08ad293e705344fa975d143a2a124a2c4f12eba1eac42e894493df202c4c5485b86a60d44278880310b625124d1ca532782268a4f5c6b90d06221a4f3c5d1267d0096402802493c313d427b8a6693b705344fd49c58bb63bca4cbc34d06a61a3426893df103525863638321022a236a426c4d1109903ee1a68353132e214c07d84d312c126ee18a88b692eb217c3d8880081f726ec243899710a625d4278894510be1ec4bae810f13ae03ecb1b8a8c9377121c4cb885312ea26ec26984d9150926ee278894510be1ec44dd87f092eb29bc2698974932f121c42d8997093225142698a6e932f121c246899709ea13c4529499790b60d4c1a8894514de2a6c4268aa112ea214442b88050f4a1c9455280fb131353bc4ee4975869a0d4c4b0c0f3089921361a6835306a21c8c3469563109925161a9834f021e117222ac30727f51146228849b08a924ee18786a7203d24ae13d8058924b379c70996a318f1248e244932891ef4bac463898291cf073c7e348d5838227943c280cf0dae1b4414681ec910705b49f3483786125a3a411ce9528164bf23f8c35106a6200a3e6c2f301e21efea82813682ab3a0c0aa88c3094220dc43b47b989ba1c54387874305a254ca3c3c4dd0e8d1dce85689748e8b5afc63a8de30d2a383a379c603267d19f6197830b09be19f2365c5db1389061607880f31875017e0fc805f03091af612787b902d11abe2ae85c700c50d5e2a38598802300441ab46878022265a33ec0110d9519ee00886f28c6b004446a46318022248a2f7c01114c9175e00888e68a7b00444fe453b802228ba29bc011124914d6008892a8a6300444c4435980220d62009c011002514a600896868a4f0044411451f802219f2218c0110fe10f3600887cc871b00443df438b80221e1a17fc0110e890b86008867a8537004435e428d802218c2130c0110bdd073e00885d682c3004429e415f8022))) (q (ReplayFast.packedGroup 6 0x2a96a8581ea954733acb308c229543156c2df4a9fa5d627ba325d2b10c964ad254dc1332afd0e9e18886a5074d2a661e283c10ab20dda54ac1c503d926ae39681c113552a46275955e951f15ec2a9892a8d7b4abc956913124ba11242a786710d792a362e596c0951752343ae4a858232045c0134a8382da4b7a540c127230929fe53f8c311a761a5468e4a7fa84230cc3468c288c1312aca7245f78c1217dc03147e387fa1f8c2004a79a0ae255c72d924c94eb0c74193977282ab03d40aa4681887e1a02539c01d0882552a538cdd12ab232f2537c6070d65299e2638a6694db09040924a678992364a532c3d52ae9298eb1d8c6c850b0a1444a81cf043929861c587848203005c005810094bb049c88c4a5b9e2e53ba52bc95d169d1c1634887049487134c52148e78c022424b56869f11cd2956b5682e094a70b84bc046d7ad5a14d4b31838d0dae5e02526c6d10719292e30385f500c52926248921a94831884526428d9cc618dc19a85b91dca1d64368828c852b0a5433f95d6804b152401243e986be0fa2229c68308a528de9dd8d0a8e970c643a54025804a51c23b5c76b10c528ce3ce92e2945f12e46ee4a2b8b721c6a451d63316091a6e34d88a310c122563979396909f18642804025912a213a004c02500111dbe012876e8ec300943b0484f804a213a431c02510c52076012881c90c30094430487b804a21ea3b5c0250ed528a627a89fc94231234a934a0f861259da505d3bd1969281607880f318b927f6190810d13f703ccbc349f589b627ce2468eda93e30efc2c68f0293d34a7cb91925a8e970c5c5cc45798c4e1d2c2bc841293c72d7c7c78d9893bb0adc76749d7ac7631aa4e7c23b1c61272674a8c16938713d46dc49b9820e1ae44a18b829363043466749a985560b2443649998d1a5534ab3499790ce4c04ab9498f8dae22424c6c7a90f561f2c3fc96ce930f13d44be4985862214c2441c5b911061c7a4bec62101864eec9798a4c92c75b249de426d861a05b411d826c92970c7411592db1d4d251e0e096af113a186405c8a4c8033132c0bb80192b312516ab5934910ed250621297a89263017405d89078f3a4bbc48349298636089cb9d93ba920f009418284d9295604f476c80d7006653aa480c6a72f2522d611d82ad0f9d216e0e083310f8e4f2c7898873032e0a3242bc6b9128520ae4c38e5e8fe30b447e447778f52232c724963708c31ae4083894286a30cac1558060869f0274bb240518f3621b445c87e7270a141a012c025099a13ac1a783511056141439182cb10da21bcb8e92eb0f3a041c02889f5021e3a549de8aa1131e26e41a9c6ed12850d461a7802509d60d442668ad30e461fc443788b480a30ce4028814e869f0d4c01284eb06a21334028834f105614143bb8fbd058a3e4c43783ab0f3a053c24b83c929da2a321a9c025099a20ac27582cb06a629dc01284cd069e118454d9517112e1ddc7c98fbd07564e221a9c025099a1bf4415805109223ef21a8c02509d213341a983510e4a2112425c5af0cdd20e62fc978e905f1c6c2d6824300c51186537846112f91f4e3959517112e0c3c35384ab095217e42f6892f05c20b6c34087570c66057a230c0252cc203e43cf8855105d0fb636e86d300c50d361558a26804b014453a80f309a60d341a9802510a21132012c051004a212c55d402580a2009455a87d313c60cbc1858461155e2ac40288839136229d41f68a912e1e261241cc05108c22abc0128ab50fa6278c1858a7506a624ec80f8a2f1309118602887d313c629d426983ed15220d341a98839130a03cc226885110b2118450689b090730d4c50e47d380a2284453a44618d8e0d4c1a7811108c11eb621f8f3e87db0fb427e8051004a2ad43ad89d905a20cbc19a89e3129620e43e985c50c5e4eb45558a570f5a28ca41cc051004a2ad43a184df14661d040288025156a17440ef890712122aac52b87ad883e1eb23e9c05114ea0fb427e875b065e278c19a894b278226c44ec8025156a1a0cb6c898502b618cc52b8aab0ef713d4061822b14e10fb602886ed13621b6455786e9004a2ad41a6835114ea134c42d87d30a7a1dec4c2830f2976056c29b89070e82137c18085d11466029c1f694d110711dee26982fd046e1a4407c877b10ad1f4e0288a7509a626c455787d3130a239611b96488fa7014431786391296295c55585cd0b8a1d540128ab50e5a0d341a8830f0a6e1d049d684b114660bbc20f94dd120e0c0405385df07d21f4caed485b80a213f49d889e314ea1bb44b889b08b9f18bc2e743a78c0e1d1a012c05114ae01441d389e3060a1364391835306a213d401243a789b21ccc391805106a60d441d38aaf07922a44278880510061e6c3d48a570fce3b7c9dd809d1362252cab686db05661ac4091893d0f0a12d44838e8b14660ff4a0a8400841b1884192820c90af0d341a980f908a50e9e02883a714e92136ac9951c90970d4c1a8872514a520f60e281c32a9520be1a68353098e1132416c63314b520ae1a9835109d62112408c63303111dde1a6835306a23ddc42245d983aa094220cc7150e8503ee07a841880a305342ec80fb00a227741a6835309a603cc226885110ae4bac3d2813b058222da2ecc14d00a2275a253c7b1116d03ee0a680510bb212244f889d701f627d41d3c4d1094d) (q (ReplayFast.packedGroup 6 0x53240fa825b0616132432192b70e823cbcb3b8d551eb11d062648ec90e8209dc29d4ec989923b2450b4f358a1221bc3ce84c92f1a3a2c584417d82a2292c0f681eb038a0d840be80629bc73a2c5864dcf947a30826e5c427085635da0ccc19908f507d61ad81f4942f142443688c725d6212c51e96371c9211845c3453b8a1221b44638fdd126e32e47a8832b05563cd20fac1f504bd11b61938a171eb50d6e12d835b08da122c29d842b083a373c5ee8db109d221dc436893991ee486a236d4c90992096c1ad841d12722aec23684e90a0a21bc3ce8adf064e3d84acc446d86161e8c4848601096219ac337861908da16942d795990c8e1acc18a94dd1f0d2aee275978d0a0a32fc4378a0d0f3a3a5462d49398856107426494c91b96373c5ee8e2f09d20c9cb8e8cb92e9a141408386b910de250c3ce8e9518ad0d6e12d94c91bc6122c29d8abb2db61324274850710da4bac3a08f2506b624e2792d387172d0d6e321835b1e491d06274850710da231c7ee89370e812aee7ba8f488a7716dc9dc85010bf211b429d85d715760dda7a4cbe309923d747a48dce9eeb0c2cb3b8f750c024ee27bac4c91eaa3a0c7aec64309ce141c43692eb1e5e18849624be397c6301a6f1c25b2992378ca64825b0a1221b44638f5d2bda3d8630c8f5a9ebb142443692eb09923d549dd8f589eb716ec3364f599d06283451e8b8c9eab5e3451e8cbf141a316a6f1c30b1bc53d4651e8c569e5b212c7ee8cb89bc7142443692eb0992378c792832b1e5a0aac90a8f2f11ee28f45c34f2f9e5e301a6f1c643256e1324b458de29e5b142443692eb1e5a3c9256fce8b15bd2f8e5f193b515d53d263e88b4c9e831324275850710da4bac4638f491e823d44af68c0a9ea3132449b89871ba53cd6284886d118e4bac79a4f499b964eec6014f419e823d0e5ef8e6718153d0649b86211ba53ce627389729e5b142443688c725d63cb479acf2f1fba28f47e4823b18ad3cbe9dd8dce9e5b21bc3ce886d180e2fa4b308fc904762e1a764c61d17b224e649c8ec89bc735546f14f27858253b45f74d55926e3552792c7412776212a6f1cde30c3a3a0ebc68ba29aab1884bc68cbe992b484c8ed81f921bd212ebc68b9c84b7096ca6484fd065e1d6c9d8858727820f244258427083a07d46aa8d4d192a056c4728c38909753241e4825b04bf13fc24b92a684b7532427e832f0eb61b8c9d88587109613f4197875b0dc619ec25893b10b0e0f24185872b04b5088e1118e8302da545212dc22328be148c2e6978f0d660bbc12e825f04b60992425ce6302be212a791ca4b1eb65e3a4dec691137926d639189b492e713244b94e7b883a39ea560c2fd1581240615c89009283139c4a04f218a8e05a222ac32b08a9168617a85a09e330c449aa48d78662235a4b5c2f712d514ee2e2853a94430c6c5104571874a15c278bc39b29e13c3e43688771b19299eba1809f14cd056e2e7815a8e835e3465c415b861e3bec0ad84ab0e8217e40af853d1e7d3c3617b95c49e1725746da4201864a4e1c08682370f521eaca1287cb0ff20802784c0f12f0d3c161928f0181863c6a75fc90f060a3afc4374efd8c561334acc4efb861e056c3a14ef981e65e9277bc4eb1066140c086886d1eba32ea77ace8b16413bc697d86711dcf1f9c77980a5014217542f0876a81f70d7c07d4ee59d162c4a771d3c119453b8606b80089da3070c0e283d49d9b05b47204ec989d61324283886f0f3a21b497584b929da02941608a91028e04240044ec1a97614f26d4c2ad02da4e540c98e8296e72dcc7c78da891db13244764dd1861a28ca5a4cb491f1e3742431ce9517011ffe3ff88629d7b344475dcd13287a342275ccd051a063adea1e8cfa9d6b071431a4eb3861e1aac3a04eb181e630a2100c20104f923d627488f49d572dc42ed8b749d53187c6874ea3a90a1aa40314ea1a5024aac1ca9260911f00b44474e9d9c8a19ba519d2ef14653a4e0228376946756245194e91820e0d4a746c61f1fa53a2637396b29d07396c3204e51a70239440f4492b8af624aa731c62f1cc5297632c92b4923329748b4429f853e24622b5d215256e461c85992b123ba46e4a90856b03f63bd273dc4e72b0539e62d880629ce315741394e6da23a049c8b643818afa0e02734c87306123bf41a54e63865e18d2730c589158d396e0e28f508447190ca4682229cb358a43a04e559baa3b2465f4e4f80e24da2723c6ed07e5378e6f18bde9c8b1554b354383870616042404e33895250fa711c2e301ca0d8254ad45f152917ae27e85ea9c435e346584e1f887e0fd26f1cbe32c5a2e526ccd48b036d327e0e1809a952b2a543204243887e090a0ccc19908f92b4e1d883b32e952b461c2807c959f07b4561860c937f045c4df42438dce090a550c1b7154206ba1dfc3bf078a0114a924acd8a42532a2e4c32d03820c2499f8ac30b921832565d54703d52b260b68f4726292b1e33682990c8d0556284886d25d613ac9de8b77172e05545d04ac5a25e4154093917c958707b42b081e68bef22542fb4ac1846e03c412a48838576220a55acee310ed07960f2834491f71a9c55a88fa957701141e24ab989fa582a55ad63f2785276629e89d895670c5c18c8b949563137c2934aaf871a18c2556c4fd2ad92aae4ec930b08f52a9e64096611be5) (ReplayFast.packedGroup 6 0xc9c00d83271b0214ee30f959888c313342758e21141a394c627420380325324101835b17922f54273846117ae13f49d8863302b614ea230c4e70e9216bc5e98a6708c116be7178b93141a14ee7298b7c86b71334a648019040614ec7828d871b0a0d6c262867a8a77080ca6480190d020064a6483271dfa11b62748d831c5e173465142038032532426582031792139c2d784cb08da118629d8279141a1e6c74a8b7c84071184a64801904060c9c265801b04bf097c13c8a0d0f3658ec62246818d025b6c04f87419af623cc6514681813e36122e6ca0d1ca631122d7cbd7278214eebc68b9288db132c5e985052c5a21b44378b9325d6231c97796371c9257dc08386b912862df2230c01909960c94780835b9b0e5e34771425faf1a328a101c3270996027c6c18e2f121e5d34b8e8ca310de1ae408392ef128657dc62241f585661bda00cc203003207d420e8ebf17c1080ea6481f5003210742648ebf040637549e0853a840713a4729853b2e625d342308c5882ab21b441d8e7a80330d6c0aa84c909d6141c43792ef10da4bac00c81f504064ef45ce89c51741080ea6483c925de1e740fa832b056616bc236820309921734733825e8b9b58ec5c345af86560b4c1848fc917c511b611d8fc9181a28cc5f1435b82aa1324275850710de4bbc00c81f506b6132464a89c510950d6ea6481f50032055423684c909d6141c43792ef0b5e1bb42f594c90b9a0d6a2d7c6ed12860d6a236c4eb0ffe283450b420397ba27145f0415582aa53241e4801903ea1d041014155899213ac283886d25d64eec00c81f5299205542d78307099213ac283886f25de14ecaec846d056e28ca2d7d4c903ea00640aa84c90d0114eebc68cbc88db5e345814155a782055427584c90a0e21b497593bb1caa09dc29d415589d61324283886d25d60c940a38107277621bc97788c70e9224dc72486b91e82373471788171e5a250c62b401982aa07d400c94c887cf2aec73140198b5e11b427580190ffe4f041f347ff8992141c43792ef181a302c4358e83102e2bac5c6830905561ffa00cc46d099236a426484eb0a0e21b44638e490d724bacb1b810727b202e4194846d10de250c3ce8831060a1f9c12d8e41003202740d580d488db11b42d7c48b254d11b6264846d09fa4ec473193c10b5e1a0433782b7126911b623684c914e213ac283886d25d64eec4378a0d25de2e42236c4c908d9097e4e28c0c82ab53240fa825f1aaa055250bc4c909d6141c43792ef142e2714418415587921324275850710da21bc97592ef02aa3034aec93bd15d6283c5d14155899213ac283886d04f221bc64a8155060e0ae4548ceaf05b638c213cc32b056659dc1698fc88407080c15c83070a1221bc2648bc3060e132449b850910de1324bc68f351466337a101c4c904065e346e7420389920c94548973100ba142443792ef0f3a24dcba69599040618a40ac827901b23bc466f4d558992142443692eb2776532412f83c91eaa142443688f724291d06a6486e10e81080e284886d0e4a24dcacc82030ffa0c1451e8c7c8e830acc19584c906960b4c15181072e610f9e3a0850910de1e742648c951aaa3d6427e93b11cc60f9c0bd8e408e831d0427e93b11cc62aec12d474189921d047414abb8bfa16c43374a71899229c4284886d25d64eec55d4da9992a3556284886d25d658dc9ec805d09920ca4acc88a90ae621bc977879d2f1a04244908ef0992b5e345d047418a1221b4975963727b2017426483292b3222a42b9886f25de1e743a081091de220c25e1cbc32f1a33925e1c4c90f3a28ccbc68de294e313241928a91017e142443692eb27765cc443792ef0f3a231cba695990ae629c4bc68ef70212268435d8ee69723374c62d95f71ba924e6284886f0f3a21b418294ab2f161ff406b8671049a08e2476d5d9169257dc5794831947a2e2a12dc50910de1e7412d47ffa5de303460595d92bee2bac5198b8c87cf5e341f3453b899214ec7aa451d8a8e0e7428e420780ee046a0fdcc95040e43340fd90c880fb035403e81508d03142443692eb27760c94bc68ef71826599465e45cd856e0c1c1978da90232391c11d81930c821734a638667826a012400243e79d162b621adca3d171627145c3425b947a3a2c56b41f5a9921ffc0fa835b04b613241f38427061659dc333978d1941199e18583291152566435c86190cda19ac2d1815f290a1a7c07f81850d0244fc16d871706950f9e3ff94c903ea0d6c12d850910da4bac26483e70cce4eec7aa4667861659dc284886d118e4bac26483271fba566430c86670b7252d2333c4e9270e32cc4768b0287cf13247ac850907ce180443688c725d657b430c866687cf0c2cb3b850910de20c43ce886d118e4bac2648adf2bda3c941e586190cce17441f3835f270e2e42333c30b2cee225cbc7866701fe24e4388913e927303cc79247ffa9920d6c12d84c90ffe109c5e184c912725e342758ca11ca628346214939899213fc274850510da125c49c4bc3978e2f0c274962d172228347298b7a8fff0d6c12f45798a1221b441d88c709d215e439283292bda392441988450c4619d408487fe8e8328f448d41f5a9920d6c12d84c903ea109c2158dcb1abe2f0427488772e9a0c9c43786b92f1a5c74079879d193a041cbbc8943187d07d6284886d25d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d245804421953a4c9c657425f941a28f49e08c4e8407006400d80490406142c71788f5194613a42668e530a0a26a462242038036012419482030a1221b497588c72c6e3924083825f1c5e1ae44a18cab2b1e328a12fc25f2b7e28f4626425f947a3112101cda50a72360a00dc0191572012412f8461099a3dac6278e950f364bac10184eb277a32c400d8d4b0842361a12fc4610406133402488f504bd1186024846d00322ae4230446d8406012423688f5899a0ca4acc840b1e35080e1018019009213347b58ab911ea313c27589b291eb13a4283886d10de4bac3ce8279277a58ec6084203899a00640248ab908c22c34274850710da21bc975879d040623d49de8b498cca3292101c04900322ae423084e90a0e21bc3ce8b0d141a080c74a8665188d2c3619681c10a122bc6b53886c91eb2cf447a8b0095db177c69b4abb845a5c2a541c9c51865281e17d82372d11249e04680d4922721bc79c48d78ec21dfa43cc0c70192009a425c18d0e53524444e46ef856a0634046967e80930124a6446e389d621b4437887925d620549de88af0382324c64896a705a24c9a340cfb30f35199e3ce8d3f1d2a4c9c1868c3482e30cd427e95fd0c7218d43ad86e30c760c445258170891721b443792eb0f3a4ef474a8e8b15d9045e436886f25d61e749de8e95183d036e74a8e8b15f9012602480db0032212c1e4811709d60cb426486672db63abc24585170642397c67046678992386472f886f1ed61e7474a8c80822f13ac1e4832d0992045cb6d8eaf0cce4bacb5393bd03820f6c72f89731971199e27584c90f3621b474a8e5f10ee318208bc4eb065a199c97596a7277a0b8c0e08673022d199e27584c90f3621b474a8e5f1ed631f21edc86f2e4e0f6a2f5c4eb065a1324b53879b10da3a544b98c588b9b21b443792eb0f3a4ef46f1429389d6132439485cd0a0505561859651122618040d4866e809313ac42580db00321324503815500920a4c729978d0a0a21bc3ce8e8b1bc62bb422ac2b712650a4e27584c92f1a045e585882b19bd012627584c905261cac18593c10a0a21bc3ce85e104760aac08b8455026a012400281192b99045e155823b038e072471388d70232045c3778927004d0a4e27584c9142e1414437879d1d162dd457e872d0bd60d4c723830704760aac03b82130cce0a4a0aac4eb00320cb4264830903820554541872b0d0214144388775153a145c5138f6926de174430380011dfe3c4c0a880c914712a7619684fd27621d6c31d86b90dc63c8a340c4c9153a3a54340810d0a163f9a340cce30d02307254ec4eb0f361e74975886f277a397c66e4a83803205542648a1714ce29c615b8a2694cf5e3460f4a1789d6394a0aac1c106120cb4264834d142e4f0400880b901921a1c0928895046a09040be8151032e079c10e81630c325aec62d8c7f02aa0d1250bc4eb09921414436886f10761e7474a8c59128e31f2503c4eb065a1324435886d10de4bac46396a70f3a4ef4b1b8e4903823a5474581070d72281c4a18b091cce2c0a503c4c915f6399c579486b89d608e2425c0191572036c26484eb109621ac11c886d10de4bac3ce93bd1bc623ce50685e090d7006406d8ab9109613ac19688f325d65a9c43593bd05aa132428284c910de1e7474a8e8b15da24e615b965091e713ac26488dd90da1412435c0191572212c27582c90556132428284c910de1e7474a8e8b15e6107407f8af501e644e2425c4eb065a13240e0823910da5a9c394c86f0f3a3a5443692eb277a07043948ce50a2e180454147298e520d3464047298022033c78c467385663f22028c305099201422f0ce951d162bfa2eac10d06423c2228bc86d10de4bac3ce93bd1d2a308206dc0db0a2e00622bcca070a01145e1e481bf1f1e3dac1e484c909d614141edc86d10de4bac3ce93bd1d2a2bfc13c8aec837f0c2450793270f5221bc0df4239899214120dfc4eb041e4ef44b98cbe81b7006406d81bf047259941828f8f099213ac487978d26ba21bc57d8f31161108e6184884b121d06fe11c84eb037d08e6264830909d6142c4258506837f3e3c182935d16d9036e00c8ab90032115c06d85e103e602867c78305287a59942bc9665287a0c147c78723099213ac487978d10da21bc3ce92ef0fce04ec97d8ef301420f6c07380e90d061a142ea88450e5210f428b81bf04722c3419487fc8bc30c24425867281b71ccc00c832d08ae21ac5b980db169115e62648aff15e623740bb83cb083a17842bc46739d7e142206dc41d1ede13a439183cb083a25cc436886f25d6231c9779639060a52c419496a72c6e392497d867301b610f40dd893890d713ac184884b12e6083c6e9484ba64e21ba40bd54d102d20c62f28e188dd313f4197875b0dd21b8c9d88e6302be20e43ffc5570cdd1b7608689948d0313f4197875b0dd21b8c33d84b11d82292c0e28e68844713f4197875b0dd21b8c9d883c90616292c111978e891713ac245842b18fe2a74670448b89d620cc85e810d1841006e245801a8b9b10746ea43e789fa0f9c9d844e78d4e521444b82b902be16e436e871a86b71804a8442039d2a2bc20fad34b0cc9006e37081f48033080c00c801b06b62f245e88bd709ce1094284886d25d64f049de8b928b5f361c9e087408037080c00c801b179214e45e8401b899a) (ReplayFast.packedGroup 6 0x1412050c4c9047221bc3ce92ef0142036a09ec86d10de4bac3ce8538822f045c09e94c882ab1cb419a8f6903820c344f2959d018e1a1c0a89621100d04f6028830d056e543208bc155003204f4264811709ca1414437879d2f1a58ec607413d82aa06fc14384c909ca141443692eb06120144197801909fe047c09e89330e5a043c74c918f0172570431c84912d5a1c54497413d80a2006413c84c909ca1414437879d10da4bac53b8e99058202e42e4809d02790a1e028801904f213ac264846110da21bc975879d277a272213cc1c106120cbc3968637145a3e943ac88d5052a26aa0dfc155003206fc26484e50a0a21c43ca84212f1a5a5c0788b76837f1324275842b10da21bc975879d0a7206fa0aad4c9141a05540288019050e045c26484e50a0a21bc43692eb1e3a4bbc3ce81c1039a00444f2963b150609e2213c79d1226342a143c15500a2006428b805109ca109c26484e50a0a21b497581c106120a1c1998e990172086c2e4819502a21a1c12089aa8a2f13ac0e08309050e132411c886d10de20ec3ce8517128e275a143c72d0c6e5434bc08fa5050d055600c815487b710eca7684b901e60f6a2e6c8d7010915e634896cc822f30ac08b8a3c82ab055426484e50a0a21c43ca9697084215e4264842109ca141453b82cb10de1e741e588450876218a2bcc0f116fd0556435886d10de4bac3ce84c902aa107428b415589d613240aa8539a776145e74a8c5280a325a402844e185c60b54137446d95c23e3c5fb44619cbe25cc6dd442b92e621dc6d643db889a0b1471243d987b211321a6c19712290a4e7458ae0837f4ef45cc405180a213fc0df8293029d0a8e0798d208527006426484eb0546141443692eb09fe0a4c1a683db0856145c7b58491254d0f6e76f8ce0869b132454e82a28527132427582a30a0a21bc3ce8e951d164bbc1ed81f3069a2714149842714ee0b04a768b58884f1324282886d25d63c74008434d869a31fa1edc4c909d60a8c282886f0f3a0f6c7938a7687b7132421042a389d613247008e5f105621b44378b6325d61e7497793bd1d2a27146698c711c0e0cac1a682ab04765b6c5fc83252e3a041c27082a30b1e1bc43518e8e837f014400c84ff037e053a13ccc2f16360c3400893271a6d06fe26485af09d206fc1ed84e909921414436886f05923ecc3ce827908d90f6e27484c907b610ac72f893710da21bc975879d274258dc74a89b887b713245f984e90a0a5cc4ba6886f020e1ae43ce894313ad0a4e640834d181906fe264850510da231c194978d1e3657b466680b90c3210ac49b882b173250245824155a17a2e0a08bc41d1a150286aec8b5f2bee2bda028c01908c2028408b805102aa27fc436886f25d61e744008ef482ab58ac58b8e8b0f3a21bc2f440518992239c02889ff10da21bc3718fb30ccd0146b158d2b1a5201449758fb3270e322208bcf6b099213ac08b815507b627fa0aac4c902aa14e4b6d867282ab13ac0aa96db0af105562758f6b099205542458507084e26a4531415589d63dac264967711ea0b544b981551f1e2d0a08bc4eb1ed613240e08a0f11ce06fc0aa811713fd05562f58e068143118427f814f09d6132405089ff10de1e743a0829302aa23cc2e6429390de1e7474584c9052617845ba8f310b990a4e184932705251d0626485ae8143006427584c90142394c339834d18e1028600c84eb0992028418581552ca25894236c4c91d2a3a2c5af8af72c5a0aac58240a189d607cc264874108da1414437879d1d1602845b04741865a13ac26481c115e214122d7c32914ed118623080190b5d17a643b8d168b5f132427585af0bd2278cb6d874093c72ed42108d2a8bd3142c4f18579899217a443b85071982109c08685791ab517a6436886f25d61e749c38e951d16305c2f48b0493c713fcb6d814e8b5f13ac26489e3146616bc54ec4211d0516be2758cd30b5e381a519c4c9146627fc437879d1d2a29dc2108315176a3abc5c64a339a56283c29c49e38a16278c5194a6391961ea4af693bd0c32140464c4a338992141443692eb277a2e64264850510da231c7ee8a0ba5d6282a4f1c4c911ea14124d9c5b90e3d26a63ce8ec301b523d6436886f0f3a3a5474582791a522c5c61582af1ba1118600c84c909d626a4230850510da1d04b168fd909fe23d45cc446188c2142cbc68cce935313ac26484ff1ca626a44d989e308422ed24f1c4c9141a10845c649b3936634aa4d4c4eb1352394c7ec84ff029e26ce506849118ba03fca4949a988c2142c27f8bf51a4e2834531879b11eb23dc52447419d061084339d78d19a516be9de92eb00a114e67038f8f16c5142e4ff886d25d62002236c9e31c0511866058e0508430c9453b4203855628ca024c61d2849006e18d8f068033532400d8049040600641e484cd1b4e10841a28d86884313ac436886f25d61e749de963b1962313cb6d82b3060e08ec7188daa8033080c26680190092108473387412db60acc6c282c9041e22e44338b348843080c274801900360124787832d25d65a9c9de82e30ce632aa12fc90f2692210a101c20304be006c02484cd2f1a108465184251955108600d804909d6108421285ae8843394c5068c4c84bf080c024801909d61334283886d10de21c4975879d0eea4ef412f8cb1195a28f460883070842)) (q (ReplayFast.packedGroup 6 0x2af44c4479791be3462330cabd129a343222fc57903a32af40e884df08be2c6457c867d2f72138c3418a33160e208c9de445f83a2137c55e85d908be30b460c867b2f7226a463489e50d060f343d58c750eea1c0222fc14f09be5ee4341867b065e19841e6884b08be335c41189e288bf117c3cb484b9096332c411c7a90fda2b023cbccb7114e36e2330c9d7139e1ea43be87ed13662b0422f8cb68bb328cc0a7445f89ea03c417d810f2dfe085409682c709361e443c9879725d621643ce87ed113e3a6422f845d026e094412a8409082207540ed86ff0cc107460e88b3915f24dd426b8e950f364bac9de8b07278212cc5ad41d1957a28f451c8a2d065e03c418088231afe32a427a8321046e4ef43d4879d0fda07442ec81369047135c12388ed196e13f4190810d2c12208a51ecc4b048e315251ccabd145a28ce185968a945b262467f4a1b862e0bd419d81d110191eb627a801a8e7f1e743328de08d571e74b308b508c63335c63a81d181e208dc0e8449f89ee5a4a229c4df0be64b5439f835d08a507760ee85f30c0a2abc29e86a30f59077626f97511dda2ac4355863b0c6107463f6879d027604dc1288255093e076c0e881dc9433051c975880b2ae5270e27889c2879b0cd4b468a1b079a0b4c515838d1432018a515c69f2749286e295863b14a52796b828c1893c7335c76f8df693af273c76f89b8939f2fc44a68db8939317cc302838a93732e6c4a68cb693672ff44a68dc493532e144a68c548947202c25197189097332c7af8db8905b0cc442546eb943632da171c2db047f0b8c11f8a388bd3237c5a84539813e2d120adc82d02b5048e2e7853902461bac2f4498f89ae214c1ecc3d9100526261238d0c8f1b13dc17b831d0e4a100cae2880d0c3a3dcc27b82f709ae0c74201976514421dc440580a501ae4bac00481488d7f2fec04f8dc28a4f187c115922082f70c440e081e9263e0cd43968f6902f61afc31d86390f1a12c4293497385fa5a224a3c41f2b4524de24086090bae4d3a497c0c314811b5e19a86d7095257f43ad863914a924566e2898717f91e3e0e083350622004406780c90f1e4c7c561889514960e340cb8a2c91db2d146dc88ed196d244e251814691eb14f43d648f3960e1f445cd48edae1a3a2a0acc43b1439055e0ab81590ff9239e30e87d691b70f2c30e898891af13b4b0748d58c3e1f5a1f4c4cf0796106c1f4483f8c3e0f2c20f883e8a630c3c29848b1823e456a41fc0c3107d21ae198818d056a0584b59485bad6a262a11cc2391dbd1b96186885a85ff13ec1998e1d0eba0bfc37286eb0c5e19bc722806290c70ccc70e875d05fe1b94375862f1cf219ba25bc16d262a2b2473a84b690770c743cd879d11ee393241cc38b1c3920be351815e8ce719cc1c3482bae464e7433747ff8c66263a13ccab904f11fa63ce87468eb3286c745424789ae177c0538e8b2a9e091a3a3c4d72e8d1d0618886070aae1d1a339c9110ce51bc632a92488dc707041988a6c8ce716249b6821e8ccf002c065462d87be48522f7cacb05c639c22f5c68f12d5172636c88908967043c10a413daada12cc36d82b3141e1ac4319862f027a2ada10ac2151d29014626685c900a20064bc684cd194e3294bbd80f314ee21bc16096588993132424d978c8a73173c77d85210a7117a6372838b02be3aca2f0c0f101e6311a2e4c4ff091615e6506814e8a7318cc2f7448b899a014400c848b2ef621bc3ce8e9514ee0b04a768c46891713ac2458c48883b18dc20e448b891658ea28bd4570cc9141e274879b0f3a1e94463886f118a57b4b34850689930c8436388da85930b245e6446188c21e6a245c79d10de21dc6c4446d855e273a023c0472ed9118642c930e842b03c410a40738616173cb0586370f0a12a403985a70cd910ae36d862d055e123c4d944278b9e1e8c300890902461ffc1c5441d93ca22c452c43eb82221b3498743db8b720ad4336866f053217e40b0871b0d3e0a0cb3c42958d4e225c15785f90bda0584515429382c21c6a143d6db1ed61a9c15c89012a3e16e4390848f15a60faa11cc7af11a2561208bc2ad28ed01464b48050814315e468d4051822e006402880a109921394282886f0f3a3a2c26484e50a0a21bc429879d10da0f6c58a40a1962e109c745405180a2028400c823909fe043c197825b231e3abc248425b860e5a2c08f42398142045c0288019099228d4275823910de1e74bc68e8b160906fe1c8950e81b75e646f540a189fe053c08b80510032028406d84c909ca141443788530f3a21b474583db1d2a2bd206dc4eb01b625cc437879d13ae4ed47298af681b72d0c4158dba8143132405084e50a0a036c245893309921394282886d25d60a1c20e8e9904b613240df428789921394282886f0f3a21b497584211d322b7c12dc0b90c6e22c206dc4c909ca141424584ff01b655b4159878b0db61ac455b84b30b1618bc09ec355136620bc2479617011a1fa206dc4c909ca141443792ef0f3a21b442c92eb027a18dc3c286b901b6043c74c84630172104410f829d2331036e26488ed01b504f6264813d083a06fe210825a827b1324272850510de4bbc476842117c1028627580a10856132424540a189d6132405085cf047221bc09e879d052618dc53095071071028627584c901421b6c3c2846d027a) (q (ReplayFast.packedGroup 6 0xe3406380c901c216cc021802682970c940a54295856a16e4a84829b0e350a1e31186271039092ea2f85212669088e18d93931016203497581491262051a102c1470292080605e805d120d07feb528718818b0b4c062407180e24e4410241d1a07e41520bec4d5115905c6006866681f71d14925407380e61f0c039814f01f60c440b682b706965e4ca6d82dd0d464c5452580d3293656d20b5c2dd1d69057e2c3806281f7053c07d832d0efa01cc07d815f02d6306463a8e2f18f205c463488df18bd05ae0b5815f029e03ec1968073038207fc0be8237127e367c26b967b2cb905f665484d72d4e59720b5c15f01f601cc0b88f45138603c4bd2884b1951057e0a780fb065a01cc0e0831100221e3c06486870dc622540be819702be4f2c63c415f80e6053c07d878f065a070400880c90d0e049411a83110dc605440f3816302be22540be81972795057e6d184d72d7503ee039814f01f60d6c0e896db02be3e2c143816b14762f9a0b5c2fd0e4a08020afc295173503ee039814f01f6057c0b58223170a306463c8c5f2a2603cc08684f71329088e039816b03fe208ca89807303fe1c943d184c50c020c44111823705f5088e26286eb1d2907fe1858e1082d71e8c25483110c02396448483e712660cbc0b5415f81f6057c0ff8c1918e6092c63c41ff81f607fc41182231b3e24547044223927e335422a8ca883ff03ec0af8c011b46336ca8984d7046e0bf474a810d0f364bac48981fe82bf03ec039814f04463d140e880f11096117a07dc0730622057c07d860112123964a8a864711e103ee0af8427170a31cc63c832501f5115626b969d2bdd109e0af84271b462f3c04f8d7e884f057c26b842702be0a1a213ce950f36231caf684550d7d057e039814f2782109c0af81d198962e140e88c7282bf03c40af845f979e5c0c6ca415f89ae12cc0af42fb81e20bf4b5d813b02c61e6cb2981e8852b33546548987196d0a1e6008e0d1b92261c6d141d1930e31520afcdb913862fc46fa897d1b2903ee625883f18a901ce0e8807301f6048e1878fe080e703ec0e8807302462d445068b0701e6057c1438b6682bf043419088df132a2d6c27b815b16d5048e03980fb03a22c6409186a7112e0a543e985ed0bf22c1c5b58b5129de1e6c42c82fb16b652141f6815f0b460aec38d412380e62d4403981d101f62c640918b6b07d70c744ae412396ce048c0ad8b070bd22d6a039c0fb03a201cc0a7828789ce0a1a17dc4ef07d509fe53d93bc80e701cc330879b25d64e1c07d814f0cc21e6c506830f04fe4bac17d427f92722e6a039c0fb029e0744506807302b6117a039c0fb029e283408f8f45092201cc66d86f50d3a4632039c1d101f6053c5068f4500e61764330827f063e0c043cd97af25d622dc6eb46e986521b0c4ac463191961ea44c145d997fa30045cd815b17e2237c5f344a185a629a2185ccdb11ca379a081d62905a2040a167ca9b06b1040e7cd83ff02061d6a07dc0fb0bb22c1c0868af91d8e2d4207dc1d1029e5e0c07d82cf061612843188c788b9b515cb1b44a183a2053c07d82cf06165e0c3188de7021a3b1a185c30b2d6d0b3e07d81d1029e1764bc182cf0c62173463c42cf81fe5e0c03986e9021a047c18086610f321de411b879701e206f418f8ea5059d03ee0e8814f2f061764654830b01f63a2c3cd969125d62e6c17dd3bb196d03eebc18ca91d161e7c42a87ef0f364bac66b8c1905f626b466197af2c9226f40858109058e128407d8149017a32da3cccc5f152631a23cbcbfd11ca2f9a39fc11f22d117366f38e1119b603d40868a070f3204b207dc0f10d22547407d8257155200f42e6453986524bac46393d92c6e02e4083961b236620b20e8c1d10a7238345b2879719aa4e1c39f87a88f2f2af40e88d2d0a723834b3e86be8d57043cbd7453983a22d941808de12f5e04340878cd5278237d222ac4552832300213fccc303bb0c04bd741d1957a07440ee8b1916d60c2c29c827f05722d44b6d8b07270e1ea43ce84b92ca22af458c96db160e043444b951709be179c59c8b5101e61a9c15c8b6b09ee1c941858ae32836187c3be890105b6547c47d898f22e6111c8cb427f96d62af458c95b12cfa09fa29ccaf916d6561caf686ab119509fe29c8ae283bb053c0ee827f065a3abc0e885d92d8e1e5c3e88cd7270e1ebc468958f1b891f467178cb72b7e232c3ce866519851e5e0e885d908bf336c08683012f5e379a13fc1dd03a2176413f951709be117c3cb8631a70e1ea43ce866088bf30043e88da284ff176413f89b904974e1c3d788d11c5e57bc5fe41dd8bb2053c0e8845f065a1df4453824b2d8e0bec4768cd7270e595407887a90f3a077431848edad8e38bc65b958f11961e74b308cc2914f0c2c66d8c79046e229c26f8de72dbe1d0a453cda318f2336c086884b89ae085222fc5d9029e074413f845f057a208c4a6861f284a043465b482397362e1449f8bfc8f2f23cc65446618cca3a2c6c5427f83a209fa22fc0ff135203c4321911708ab187cb4f427f980225346e441dd83aa04da0e8cabd03a2077458c832f16a203cc22a8b070642043422f8b5b09fa1d6c35c827e88bf043419096fc88ab24ec15593c109222d6c12d8e2a83bb074422a845f03a22af46458661175a208c67f83cd03ba34bc3cb8d229047) (ReplayFast.packedGroup 6 0x1b462ee8daa8d7f0ca41928bb48d770184b308ba888972bec2128af2837b18dc3c286d103790bae3cd879d0896513a110c221032e0baa225d2eb118e112a353c22713a1123e0838a2086a713ac26685051d1a21b4975963710de1e74266830106a65dac05180d725d61c941948157091d1a2e3458c268d3b28dc5d5468b9cce30d2206c40d1511199eb308d088cc341ec12790b08c633b9467c4627a472075c8f544c18bce4efa236c7f108d9072e26081ca822b34a408a8c908c47174400083f48bd33aac59f45e38b663b52206c7251ee505060a0840d08b9123e733963700124f6211fc48f1a35071e39683351ed20c3405981c72eea26aa0e3c30d038202cc0e382cb03da2b0c11f8026864f132c18283268bb313fc0a7824914e200920e3c1c7018e0f44056809a847f032411f45ad8bba3e722d5d65910dd168e1cd92888a5f12acad445038e2209c2273c9192071123e684861d1a410f9e0e4822086a70c04266813a86a316ac2da8062832306442d581b6861719cc93d42cb83820c34b104025804a036403041998e361c742db848e81b31334210402580c2532406c8199064a07d426683070596014401282b91d5e0b6c1858e310f524eec6e0863123e1009632483d700490c2eb8e81071c0e5e34454885719a10b2e2668a35064a13ac2828f1b10da030c505419980c203640cc83e709d60b2c6ff8ab51bb10b2e1f384cd03ca36fc527805c8333018406c8051099a066418584cd064a3c6c16584cd03ca1334275850510de4bbc4218dbe833313340cc830b96ba07945a14199899a0c940cc8f1b0597030c6dd4199861608a427f8a4881b30184a64819920fe0d42012c32509d60b2c2658f1b0a0a5e34061886f25de3cc465d8cbf1342036497d8fd32e9a19c4312862900490b2e266832509d63c6c282978d01860b2c436435180325e0c26683251e36030c275850510de21b4bc6835105963cc4659435189d61414437879d10da5e3471682cb997a0d446ea419980c20d4c1658198864f141c09d42cb89960c942758f1b0a0a030c4378f310a05066616584c9018606643e180188597132406182ca833337340cc8dd4859713ac266850510da21bc463879d099a139caf783270cca0b2a273cdb70cca2d32264c3250a5d0d4e26484e70186132c192971d020e0d4c281d78d1972268402e44e789920c942658f1a8993006427e867d064a133478d80c32e3a5e3408383531979036618180d8837b19ac33685a302b906662668e8c82ef4d640cc40d9837a1c8c19284eb0a0a5c74b1688a92b3205dc43686c10d7618942f187fd10c203643b4448b9b3219b222acdb5013e37ca215c09f1a790626a4286d9102206243178ea300c616b438c42cb9b62027c6f640bb8bba0c0c46a405d899a0c94275971d1e36141402e80bb10de4bbc433890684b702cc8a7420b8876043c26384eb084a140c419886d10de0b2c9758859100617a474c41f5af060142030c06103ea122c1058b872f062e2c27584e6841701841058b8300c2043c2758b81098e21dc21d8a772c3e21b41658859108a21d42068b7e841701840fa825b0792082a12dc061091607d42758b8904b65e0c5c584cb08562e0c53b82c1128a2e02215c061171207d4245825b2f062e2c487886f0f3a21b497584cb2f1a2ddc39184eb1236115c9e08b8d06525664454963727b21aec085810916fe02f42078845156a52ac21e80ef0edd096e0308b8909160f5c48d8b8704b62e0c087842b1716132c487825f2c3e21bc3ce8b7f29561f9c06080bd0c4510ae03084c916ee28cc0fa425b80c213ac2ec8061170e122c0fa84df0cf6082e5c684cd1cce2dfa0fac06112d22de2030c1f52992082c028830b00c2132c27582b9060e1414548886e80c313ac15c8c0d00c221b443b8bec841707d44b294c880c34bac3678ba106560182101d3c1085507d6a6481f500a25e0c1018c0909d61152101c0512f060c1c10184cd09d65e34282886d10de4bac463879d25de082c195823b055638c47e48c0c84172e8c5d0892127b258dcaf68e490fce52ac97d8ef3011e042c08485c10d761b04019868b0ed5080e0289783146a082a0fad4c903ea300c2668f4300a21334275830709fe5e34282825b173e21bc7948c0883eb080c0fa8a0d04171334bc68667174107d602887c309d607d4195823b05561334282886d10de3f243ce8aeb0cca2fba0fac4eb099a5e34282820b03ea2e5a101c05109fe096c101462381d203bc3b094e8840713ac18386272f1a141443786230cc2080c333d43d172d198627586270a0a21bc3ce978d17da2e84a7682c114ee5c747488bf68c4713ac313850510de1e74bc683070c4608ec1558e3117da1994574425b860e137c33d93ad04b612448c7810f021a2e644e489428993043c26446278996131c5f6462397422b6412f8b9c84172bac573962d15b1060e0c1820a8c0306c402196ee88c31184a7645e9881a21d229dc62b1d51072e25f81ca864f0c9c29d8b46804b13a4266850510de4bbcacc8725060a05dc39b8f73004917665c584e7956a2e02259cab518cd117e059860310ca044a22acab517d5109e2fd866e87cf1f0c028438d81e636c21adc6470afe19ba185c4df2a2d07de086898d028607e40fb87f685f70c6c76b429b831a0cc415a86db2e3e5bccb0696072d86)))) (q (q (ReplayFast.packedGroup 6 0xca43928d1309ea103c69884d301e610f469484f9090e248c69d844b132a559408386b908fe10e4227825f10a1116645a8c32889734ec7178c91013e2ecc45a8a7e84bf4bac463880504be4f6221ec01901e6134c1948d31021e1ba4a7f895313d634ea212c019081e34c427d8a870a222ecc2438d1f064a34a407996fe881f00646898d3109b6341468f84251a52103c69f8a87176603ccb8144258032344c27a8d311a3e03cc2128d3f150e4f045d98c91064a1b72212c0191a62121c68f84b1095e12a42558d13013e39945d9879b2cc253b461996e70f8e32440868e2f284a213c69d441d821e257a1e6c0191a62136ca8f835d1a0a0e441b89529273a5c8c02281eb163e029c85a8ff7074a0f3220ac555260d103e21d84ef0e4a0ca4253889a879b496ca9490aa86a71374288434d8e5e1cc4031434585ee52b4a7740f781ee060a126c4dd0a69060e19a953281ef2934aff40eb89da10ec1bd845c817f392c0eb81d9210902a601885450ae1024626c82f90e4622bcbb2896b0b3e202c40686890d26174c2ed87d502ae1e74a5580eb01ee09343fe809101521e243b0876310f602fc115861b030508061008146864f0064a9a8b6a85d715fc3d14279a86258da12fc40f2bd9088e27893bb07960dec20d80c30829082e00c8dc72da631520e8c1d104164a741d0926884170e94ba440fb8032185c07d41f59a6e2c7c2ef8d0480c317742ed8b1080a300646e440258a76018200cc5d9004a00642748051156a0c142668a1703e63144175813b0fce03bc074800911b900660288a17003213ac2594051804a014410594c903ea5e0c50b82788417088c274820b142e009412f8ab5041e31842748ab5060a133450b802503e60c9c28380ef01d21f9c00488b90849097e11184e9099a014450b802504be31f42108afb0602315c17594ed18c1097e11184cd142e399c62c805109be082c111825f099a16bc50b83530cf5097e2668e6700a2285c012842118b1088e10584cd142e006463f822304be21bc1a28c5a84bf285c01280190f3a4bbc3f388431de602744f38afe8447006450b802500a232042108aff060213342d580f318cd082e2668a17003225a411141f581661bca004c8c725d61c9419493d92c6e57b47248157001106f611f942480c32ebc30e8ba6804b009450b8060804b13ac0fa81bd156a027c01280ff18a258ec078879b11ee44320fac1bd0416027c012801904be07d422a84c718b1097e4b484eb1a12141443b420b804a027c2668a171d1a315a0dec025037a030c26441bd803236dc2638c5a81b32a1423f40c18456274202ec9b701810066a64801900ba01440de83090166071c3e180d9142e13341058a67264e1ea443783450d9e304a105d78d1835036619780d90c760d320dec051041619f427e81bd0bb2133412f8af7060228142d5425f80ba014410583cd037a137cbdc8683126617644ff886f10e2214c3ba879918c61a0c38082b1182906f60de820b8bb2097c1e48a170416107421e85d915ee2504629443d89d6285c2ec820b156a133420e977b10de4bbc212c84315e910762758019156a3182105c019142e176412f83c918fa3164637820b18c9097e2ec8a170032107422584250606097c2758c7b128a3182212cc7d084a316220eca17083a10f47b785d90a1221bc977886715e910f62ec80191ede318220eca170bb209e62668afd060216ac0f2c0f318c903660e08309267e5dd42fb405d803201740f2806100a2009433e87c309fa0364635866715ed079602e81bd80a21a2c33e405d804a285c03084cd003206f400c827903ca25bc02e4279864a10f478d41bd899a31f40f28c58803300641e485d909fe014409e81bd08b2182a00cc5d903ea006455c82790d76107457b83010dd51aeeb05868b89c6394a00cca17099a10740308019064a3c046294293856a0a4a33ac5850549109e39287231c350066af580191cc616c42134667929a314a0a0c3050e46043c21d80f329da5e1c3cd92eb10b2235c0a08e988a0b21bc282879d0cce309a31bc2d32ed118d649792f30295182e15e85b92a1219b4300858b2a86180449a817f00164daa285c0f11d61040e081891c8a0b21b443792eb0f3a4eec35d44e58c6619b2265c60b29bd1086059860b06224c7a20ec99309ca1074265850510de4bbc2858a7708420b0403087390c6e1744335441d8a1618d44c9810f0bb213344b4978d0842587c6198c1f00c202e420e450b9326139428585d90966132c2d7450b9326176433a81f50a16320233ac9930bb225a42858c348c6b0144bc194c888b3180ca84443d8186315a18fca75176a0c7c649442badca18e431a42e388563442111c68b185d030611582228013002405ec40f018202f4402876f08b219d421e417b8e5a0cd41658f6902f621e42e8860705c6000498247a386625812129c2f304a5080e48f82028f33134ca6c45258a4a23d23cbc52510d51afe18d86be859702bc165449f89d6127a3c7c4eb13851b8e09986e28f0b01845c2402584920092142c33105091df618f898c8ed313443e44737826629ca00fc72f003d19ee57d8afd15e62bdc733867b15fd1c763b991b8898f0bf426380f90b551bd637a909303b2422237ad1bd261248622d5c4eb0b561412375c4eb0dd517962f28aec8dd731bc62e894518d9) (q (ReplayFast.packedGroup 6 0x203202ec8fd09ee017445a8ae090f70be4451887b112b043cbae94250f52193cafd487b85f254e496e86cd16051aae5ae86ab16365d743d4879d29de2d4a355c5d30d5607d418382b910f60c541a5487b8ba61aac0fa95d116de2d743338b528d570bf443d848916ba1aac5a9487b96a659843cd92eb10f62d74b8788011612247c5b8487ba6ae5a8c5b744a3821a0d0c25197b090635444adf40a389b213dc4338f9d1d3622e405180e901e60022368c07f1f4e39722f4c5e91062177c36848319062369a049c2e7012609aa43bc4992b19094611b80f104a121d626480c30f0921c606187e090df16ec0db486d824e451a430c5590abe19ba0bcc30d05de201c0bc80af10c121ae2ed8e9a90cb0c144e28e9b1f3a22e401992eb02ae051c77081488a0b14142ed850690c30b4ca24485f81660ffca85979490b30e1c45e97c890af14149dd854490a301449dd844e909713cc9dd85088f8f1c0476f87c6899f0e84425403b8796133c1af841b0075199e278810f13f507d63338c2f18c253bc3ce880d10a2199c6178c6129de1e6c975975d18d64f0460d81f5277921462018c7e8ccf0534333401980325072039c01900e51d1600c8744909f0064492484b80324d0a422c0191e89210e00c96c6907f006479b4833803238d2411c0191205207600c8ae2902300645ff442f803210ba402c0191c15200e00c8e0e8fef00646d047f18032367a21bc019086d10d600c84348fc700646eb47e180322e6a3e9c01918311f4600c8ca88f93006464d47c78032322a3dbc01919ad1ec600c8cd88f47006466d4789803235723b7c0191b151d8e00c8cc28ec3006468c473180322f9a397c0191bc91c1600c8d668e03006469146f5803237d2379c0191bf11bb600c8dfa8dd7006469846dd803233ba367c0191a591aee00c89808d27006457c468b8032312a344c01918bd19f600c8c688cf700646164667803231ca31dc01918e918d600c8c768c37006463c461380322c1a305c01916d117de00c8b448bb3006458c45d380322d922d7c01916a116ae00c8b668867006421945718032371a2a2c0191b8514ee00c8dae8a6b006465b450980323432283c019179d141600c8bfa89ff00645ed44f380322eb2276c01917f913ae00c8d9c89d300646f044df80323352266c0191c11132600c8c54898f00646e244b3803235c2258c0191a65129e00c8e0c894b00646d1447d8032384a22cc0191c21113e00c8c00889700645b5443d803235ca20ec0191aa1103e00c8a1287d300646a243cd803235ba185c0191879097e00c8bbe8447006459541f589ea315a0b2c4f706360434b1993bd0586570a08ac50d098503ae88e9131072a449a06cc0ff137e124a045c0191a6203640758d291a3e07d426980f3011633d42448d3b02ca34dc2cb81151a7e38bc64882230f363a5409c8c33013a453c15696b104763a3c5d997151cee187ca0d92ca8447006408a8d3f1a6203640758d29091234ec0b28d371c5e324427b81f5118e3ecc7538bb283eb00640458cf51a6203640758d29091234ec0b28d370b2e045469f8d1f163e13dc717866519221e6c3cf88c70eea3a9c3828459176505966898d1f0116134c1118e950cca30cc58f845f02ca07d4119c00d00160b2c06542239a3e03cc08a8d3f09e60ca436e8c910f364bac9dd8539176507d66898d1f011633d4682841b094a02740b2808901a904560758d291a3e4f046898c9109ea3be2075c0eb19220c8422b811509e2022c67a88b70f562174bce81f481d7022c67a979d003234c427880eb123e34fc087897503e903ae6898019021e03ac69b84f11a62088c69f8a8703ea2ecc42f87b10295088e69d8975083903ae0758d1283eb117421d8d1e81d7043c22b808b19ea0dec21180eb20220e1c2c481f5230503ae0458cf508464a1a06cc0191a62088c68289a51a7e0ca406c8d291a26022c67a88b7021e1eac42e80eb1a3d088e06c8d29011633d4689837b0836088c1858bb283eb18840fa8bb282cb022c67a8d1f1a0a0d7c1b88d130836499a06cc0191a6213e40458cf504be347c07980d9079a34141af909d223e029c05280ff288605949e180df08fa52bc23f416584922c7c0458cf51a3e34141af804d235a05943db914f0fc247dc2e88233085227a21e6c019120a34c206ccd1f01e6022c67a84d3013a034c25c879b0f3e1e5442a83cd016202b406c843901be113489783a12011036600c8d3109f2399469f80d91166324206cc6ed01b10f3668f809d09721e8441a8d0507d2344a12fcd1f0032022c67a8d3109f203cc1e6806b081e097c689440f81a654a402583f106ea2a6c2ac93f9227644bc1d2900884bf022c67a83cd2a16097cb9183ef0fc644bc83e90fd2212108c0ea8d3702262c7a12fc6f503d62c7a0fac0191a62186430e95ff1a7d05be27a86348117022c00c8d31087a121c482408b8032347c0798d31087a121c12f8d371a0a022c689841f225d022e07f808b003234c421e848704be04346488d131a0a34dc20f898703ea3e647cb87c71765022e00c8d051a6210f4243825f1a6e103c00c80ff1a0a34c421e848704be51149e19499011601341e3816f0c2615541868aca887b347c6948425821e03ccb7f82c12f5d103e8be841f1a2507d66828d37083e07d4309929e84bf347c00c84251a7e) (ReplayFast.packedGroup 6 0xbbc18981eb07ea157c30694070b8e2a6a0f7c65d259103b618e80ec807f0a3c0d181a102ca0f1414094cd08ea11dc1e382b9007e519c147828100ee4dac9b481ef124d0a06a168e7c84270f542e583e6807f068c0d08165078a0ae4147807726d600fc06a8e4f03df08440f7403f834606840b283c505720a3c03b936b007e0a3c03b93690236007405b81c103df053c1a481ef05dd05960d081a304264db40b24279830a52ac6204165851e01dc00394cd0302041c0b286b9050209e4650428185021fec3d783212c6e051c27a8d588573068400394cd03460a3c03b81812bd216442c785a302c909f64ae878882cb041c08d80e308f6138c27c843d0f92210c9de87ab0ff20a0413e8933046e0c2c15c81650db9001ea66828f0c720684003463989fa01dc0bb80e30235084e9b685a2800f001c1478077299a13f419a82b7285a046c109948b0eb9084e39683351ed200740a784fd01aa351c05b4007a99a1b3c27e828f065e22843968077069257f43ad82130c725b8c29e82ef285a001a367d4cd051e0afc27e80770236038cb0a81768d2b0de4489845b23120e648be4505a3e248fc32e924287b325ac34942c5a77614d20e3c5051021063e26c80bb11cd05ee26b88530f3a53b4079843b058a0f620bcc075298105560fa889d1c2a1a546f4409b85961cb419a8f6910f2070410d817b038e0c340aa809b031e05e2362c30d10b505e634381788c7713dc51045d3860a27522a2c2f906061762274d33b1581129e097814f00e61ec4253807309bf18d42b880f109ea5e92266c90b0e5d129e18380730f620adc538907f0696204423e82dd270e1ea43ce84a710061b14aa48570894f01cc2dc84a70c163b3c0699314894f01cc4b4449b8c3638bc31d446388fa1ec4717880285870c843fe81bb2cf504be40284df021a0c840978545115a13d4784412f83ea1b3c2318307115a201426f812f05720c8418282c30f524e1c45b84a707921bd2231c805021a137a097c12f0dea133440284df1c5e129c27e832f09365824231449b860a22b2231c8ad1ec613a2161c8ad09b24bbc39c879d0fce201426f83210e4638c411a87cb03a637442e9412f899a22b440284df08ae1b1c08f8321116e13c4ad096ff12c2456c3d487ab0586126c977879510ba1dd439c812f08c6223c38146cf900a137c36783171319201642b814f00e6201242bc8ad03ea263c1c793030f364bac42b498f915a07d436786b509d126364ae84e8900b0e3c155823b060e201471887a910ad25f61d9897c92274a9495f83992515168eb9285a31226412a4c4c1b92b7606ba4bed37726f123f647e839f073245aa49ec10d021e329a44ec68f0d2237aa1c7c2b1031a25f4506832d069624f416982d51c4e2274aee838f01a2161c0db81af1cd6156c0bf83551d1211cc37081cf07822a82471c1c111c525f6158897c93071374039498188fa599422c497d86620d2c169818d054125d6305869308964dd41948f08817f02fc846496f8662565a4b5d6650b5525a6332872e8e530cc439443df87be4edca5b843692cb339c4ae8d4292bf154c0b4495781e207d24a0d129128244ea413c36f2e46209a368c2b704d5192e3688e5d1f56411a1e9c3d30c96193432892c8928b32746788d5f062e0d124a1d2172632480a4a0c395223d24fe2d38e78927724ec49f92af072649c249fc399072a499249dd28524ae0e7c9484939a44e48c41cb9032803f1d0c9a7801f14dd24ce1e6843d0d8a1f22498c745258d249621e822306462492497c0f30d1124963fe83091ee103b617a80ed067d24863ce8e2d0b5d149e32480190c86149a2f7c30d03d617bc0f3491b855a3e7a3b0c0f30ec1240671687a5118a0c14a1e8ed91a052196182890110c91e3627c848906a51916322878c91cf187caf794252b7224c4465400989ee0022432c4f70e4a135c2ed830511ce2192171c2e3176124568c99067024e4512489c39920c1168e1d285a287170e2c150490f8bb63cea484c31b05ee0cec405880d25d61e74a778be9120f4eec6d846218c4213aa060c0c109d524161d994a0907b475c8f0845b22a1167641e8a7912ae1672481cd030412363a480c4f726451466a8f82730abe146247ed17f22f20e4c8b748fba87a022a47bc4f113f923d65c78c87064a199c64448f3a45648e41ef909a91e311acb8d48ed9b1232943668d9291bb23846c848d78cce349a46ac8ff1bb1234e2b187868c43234c5eb86211b0d234e30f861d179122d64c38ce881832edc6a080c11a9120f653c883d07420e4c826483da0820e6c92843d3a59e4b2c32b92b682df33c46738ba502de33a2174c2e91079026e0e180ab01360f4c56744eb89d622d40a68d00916b363445a83eb1b4d22d66c688b5278225c465548b591fe365a459c4fb05ba07040e28a8b2a651e66ab5868d117e21543cc48ad80e62012361c6c31151098615a826091530c7446948a783ee128a43bc2f91316288443b880c914713744c8489b857656f244bc8970bb208ac40e42d78e0219ec16b87608a4f488444b881d0896149c2ec4897845208b42794895a43e5bb490e487bae462a92432c5db10c90176355805d08da57445b082f708da5744277894b15d2508c45a8b0a88db01cc305405d8d5621ec02e82f9063a11b444a834088db0abc11d880b08da))) (q (ReplayFast.packedGroup 6 0x5b44cd80b68037024418b822d07b60cd413e8a870636024417a81cd12ba3d5c1f380b71436006c27a82810a6230e21f3d3c11ab50c5e13e83db150e0c6c18b43af8f3a0eba1edc2d5063625746b2416582ca2cb21e6cd750bd630fa048c2d501222ccc0e0831b079a35e42108d4b07b6310c4ad809d26290f6e18d82d5079a35e421089771a950f3618d82d50d8a272c6214091866a09f404889850a622bbc4b6880d0f3a5984593409181220ebe40688ae81231e740488b3101363104b308d6281231e7413e8a8701222cb404d9303187d02461d7831b01210ebe9778ef30ba2059404d927910be30da100c4f50636080477742798f3a09e21d3c4d109aa350a1abc6030cdd09b6156826c85ab0b541ab83a7075e191459143af85ee0ebcb1980b6875f0ebc17b831d1f66511a1d7c2d505ee13dc4a583a70c8a2eda1d3c2f705aa4c741ab82f705aa2c9427b9633129602dc5dc84211f6627bc6ab435785aa0c742d0895d1a990b5627b835705aa09f4acf831d06720bdc1f58b270806395cae2880b12ca4bac0918eef01fe06146a6840b22710b561d382f909ee09f416a84f92c6602dc1d7821309121b840e7848f08fd0ebe18e895d1412042a1d3c31d12ba358a1abc31d062f25746af427d80e612cc17c83a70f1209f41ab843d00e612cc556831b2e26084a13ec0b7062e09f21d4c4f508390e9e7ab870486af0c7413e42ef9156472a112c0730965084e1e68213029a33ca109c2091ac1065e0cb814d19d5065e0908197029a33c467388b51749065eae88197029a308a0cbc4d309ba59843cd879f25d6215410995a7074e0c441269663029a1b5c3418cf709d25b349ec9637016e33b405c81070dbe065c24489370449084e0a6812104250bb661b96611a850b5619482f712ba3d5c6ad42b9965a2cbc0908b30852735b414988ff19ed0a4e0a6843c82170be418e833f1016231caf684f725d63bbc510880d25de1e74a558ef325f61f9c2a4868500661a640858109011e1b042e0876a839f12acbcb417f89f2245a090c121121903ae17780ea82430484039413181e224ba090c1210b7254242fc85ff02fe1a7c09885d7077d04c609085b909ba54240bf873d0a6e1c7c2fc869f0ca604c406885ff0f1a5744a59836f01fe0a4c0e78185140a250c34a883d251249ec86b8405249d073e4a081cf06850a4e15a811e839f0ad4a5c417f824204c406885b91e7a13743a187190e420b4416a85870342086c5634131aa1204842f685f90b721e34ae88131296603fc2d1818502fe1c640b0811f297243da0bfd5d1024204c42dc878d2966168c0c280ff2a1217e4acf869f0572194c1ed81b3023e52e4b778171068504c62dc81210f1a567cae883c5078e4d6c73583ae8243048433187112989048626e82ed0e860b5417882d1091a2474a6297230bda17e4ae885c30f1a567c149817f039e048408f813085df0bbc8958393224104c6246867306ae167403f893d07ce2b5420d83a91a1632d40988c5285df0e6417743e781121c3c0d0824510f2086a1abc8fd07cd048624682ed298a1e340bf86730bf217b414984dd0e860b54168891d2e46574407f959f030a52e41ab821b01a204821abd48b023e0d0e87690f521f243cc41990be82ff0bb4a6285f90bda0a4c26e874305a20b4c246891d2e46574407f878d2b3e05fc1a1859d030a52e4090858b0ca628ac32341218b3a06cc30096ef0e1e04841ab90ed21ea43c487c80a921d50d5e8028fff200221fc8064343917a4fb40d9800b2ddd04c655480f102621e4c3ca879d0fda203c09b88e104a20d0c0ea8b3682ff567c17694c52ba217e42f6829327ca18043dc81a701fe12343c6864901a605fc0c28ac70ad2047ca5c90ed21f241cc59d90e882ff034c3c6848d296601fc26e82ed0e860bc448e94c52e4617e4ae880ff0b86567c37e864907b6022408f93e502fe1804216870f0f7241e449d8ac70ad211d41d48a970d7a0d5c2a3888926fa05a4a90866088eb2814098879125d61a7409887930f3a2aa447088ec87cf45fc8b6839522ed0ea608788fc85df0e7c88d42ed8d3e1a9438a959f2ba20a6433782ed0c010b9ea62807285731a941d44177a186457c8b2883322c104a648f80b7063207cc27d8f3d05ee269415c8227045635d45968723021a07dc11a823703ea0aec0b6830d1f0a09ac56580e71abe02bc094866701be01fc6b481772b690ae679e89a5123e0c641a28339128a358c3658d428503355c6a989b7164909ce34184e92db2135c6a1421399e22c3c674824719cd084661c894d15dd081627786c283370c3444d4165931626dc474831b101620349758b2509ea081205bc0b719060c6c4ae8c96816f05343e440b5990638bc679403f99e633aca1e8cf4800f06840d18165078e0ae401f834d06d2158c1b6855f05b20b9ca66828f00ee066c003810726ce046c139801d042221cc39580b7016a25d2108c4af029a248c15f403f851e068c0d08165078a0a04a66847508ee0f1c03b82b903364dac0038107007e50b49b4811b003a053410982bf05de0354a4582170422201c17883e707ea530a1f3c66907a65ebc6628db11bda346caad8de885df519c05b81731da5084e0a6801d03360aec17780d528ce02dc0b988c92a12084c9b08a9b2656501a177c78d2916085c0678211121a) (q (ReplayFast.packedGroup 6 0x42048c35f002100fe11b831b05e6229a00dc4f70c3e57bc3078229119e1f6416640118036024436e801119ee00fc48f80b719d6030c67a89fd09ea33a201fc01b012200fc061c0c30036024436e8ceb023a308c07c81970425047600d809101861b740088cf70a62574419a8333042602dc46f8ced02b604340b740f9803602440088cf711ca056405b93c119d9030e00d80910dba004467b8f3d0122006c67586dd002233dc08e8c2315461e7c42a80f9087633b424493c10186084a07cc01b0122047461180f909a61b740088cf70fd6287434182132b4a5a3422982d105c254ca08ec01b012233a436e801119ee1f0c58781230a6233c419a894d1749030e47280b6816b4d4407f40118036024400880b7064602d467686cd12b233aa05ac0c3016a084a061c091003633ac27b8011016e030c4fe8cf48187024400d878d0db902d600d809100221bf405a40118036024408e803f0036024467580110f86030a008c09100361b7467584dd00221fd4061cb0f0cca1e6c97593d902522e940618ce8825313dc29c4011803602446738cf119d2024400d8329130e236c1238ba501720044587411d8122006c36e811d19ea5744551879b25d658dc083880119da1b84244817e823b024400d832909ee1b7408e8ced0dc212240bf810713f633aa08ec01b0122199c67540c181e25bfa048c14d01221ea40608a0d023a02da060c0c1061603c41128723260659947b28e9b0f361e7c10985d10fde04a47c783e9026e02dc3418294826f030418582250e464c0c3cd9665042603c474d85d10f3e1fbc09482fd04a2075c15e91f082530bf41118a0f061202dc11b825102c624940f4828d0376555412f409181821e74094830b01e24c0cbbc84b309ae0242094c79d0182192450684a71c5a1e2208ec3a92779030606080b70642043403984b3025e103c08e843d031e38bc27b825f04263c241968128823b030405b832100e612cc26c832f023a584c382978502533abc185411d865e01cc25982132cca0c2c183834b00e612cc1099665056e0c2a060c07309661364097840f071e097c192818f087a4f043829785116e3ccc1854091af060fa200dc11d0122006c09b80c1176e1dec6a040c181820f6c13e81650a6204a418a895c82cb03043e1809100360c6c0b28adb16f62eec1168a4282cb03043e1809104220244115831b07b6128c1a2825907ce02da09bc11d01e6350c094c0c10f86006c5938bbb1252353208ec2f70122006c08e8a4515b60c6c1158341101a1e7447080f3164d0476060831107ae09f41ed898505ba3944ad28683023a02dc26b8091025220343ce87ed2e8e02740f3816304a604dc115862d23fd04de00d816d16f504a606083db04fa047486c80b68183024409b80c124f2231440a898a818304a404886490036030209bc091003604dc5e2412985ee02443248129063208ac1a0880d25de06144cb8ef302ca174442f4185812204de3bd8d568253024400d8bc5125a2ee44c581038636265c405880d25d60802048c091020604a400d827d123e4bfc17b8137068a0bec6ad413789f612240e782808253024400d82d50251040e048801b05aa040c094cbc71aca0c641a241038252024413e831b1e7a124c9e082f7016e0cec406879d0312173c0ad8317030a3a2c09b82ed013a3f842ff810283130ce44a241298252084c048831b03120d146b141898122006c3b48b2717761a9c6a641298426024400d82d5025206245e38d791aca0c643b441898426062452d8d628253084c048801b178235d418c87691abd024600d82730252084c0488bc11aea0c6411382f904da2cb2048c09100362f14109831b2e262eea0c4c01b04fa06240ff92fe812309f404882130632089c0cd8b3103fe02dc149827906ae19bc6a485fd1aae0ae429e8d6b11be358a15cc27d09f61d6c16e93bb0f521e744708747013a4c540788c4084f309f414981ff016e13ec13c875b0eae355c16882dd0cc64eecabc81ed0f52352404e87e8852717c4317866a84f31ae42d885a700c614f44a486771ad63b7cb7087ab18821e54186816d279e3d2a0ffc4fb10c5066e109819b2e262c9a0cdc213031309f426c8189016e0d3c17f41898bd6136417b937b0b3e5d9440685d1013a453c13c40918426006c16a8bc71af20c6411382f9166617ac0488c42825309cc00d82d504fa04a40c48293178e35e427c8489044e0be46a38d6516660e9ca7795090b721e942e88431118a07fa0c4c27d025209cc00d891f05ee02dc0cd8bc51776259c5498b7b03122ef20cdc27d123e02dc139812905ee1bf4113819b05722c9c4b38a9315de2ca40c4c4890311066e13e801b123e4bfc05b82f7079a1224a5c82f51ac6356c2788edd0e463c24511877d1876039c11a819a879b09f448f80b709f6006c76d81cf098a0a0417a8d5b14be220c61d42f5952653bc3cd92eb2776353a140c6d9155611fa094c2731aea0be46af827d05aa35dc48f80b700362f045498d69091204a2139c01b05aa09f414081212ba22f046bb81f5044e247c59687c3016e09ccad3428180360b5413e82812b3e0bd405b83cd1666089c5e343cd9e7a4f0424942f580360c5c17a822712162eea18bc27d2b3e0bdc4858b268503006c16a827d178235dc1138b2d023a02dc0868f8d1abd09b61e6809184da) (ReplayFast.packedGroup 6 0x7de4c18efa81270b6404941e38ab24f8a0bbc8a300e505be29880728297260cba84135aba201ca092c34d0a3d0456009831b12ba2d3c18d895d045a04545f289291b59045608a830f147d045650280ff221903e65a78ddf1bb2345c2d08dac81ef20c4981407986aa504201fc069199a00fc692406980d2122427e851100d2172424484fd0db212ac26d860908f601e49c780690db212242de8719123e05fca169525011a4cf2075d2eb109503263ed814a815f0c1439188cd10cd02869b681b080d30f240a7403f807e04bc08682772c2a57fc19a818301ee047c35c870d014201a40fa82150932258a034c2bb02ea1aa42f181b11e8e1c84034897d043205da050d61505ee0c84057403f92120bdc086832112e22fa405080131bd61c8c01f81f703ea08d415d830d02da09ac073978709ea36c2057c2fb068a3762050c10d0142089c7c68b5281430bdc1909673068a202c975890680f703c4086821509325e92036c06d08b2599430d406d89ee01b43db96650fa501b62ea849a80cb075c2a681f9045e1f7c3ee889325ea146a021cf15057d00ee2c8807b00c9009e0448087004d004e03980c90f86567c39583111306010c00980d30a1a1d0c9a785f501f250e401d81e7011a004424987370f7a021c0b68279008358a49bc403b8e560c444c180732b3e010c00980d3019214343e18743269e17d407c80a128721a0c2e89775029a01fc76888b3278a292c01d8487015d00ee17484390382190c76884eb0022124c39b846b08ce164c0368361008203ac1c6803b08362fa46f6862b1d4103e61de81ab0112021c0f383610e6e124a050c0a100260c444c180730e864d3c30380d30086567c07c8a3f116651fc0f3816d0d6503e60508311130601cc3a1934f0026034c021959f26e2190cb1481c126290286009808d00860c444c1807301921d0c9a7850d0026034cbba872b0f8602840f38ed1278a292c17480d1092611ac233859300da022411540a18026069c05040c980e6004c4c183110f86144427c8089011a0044a5082512f41031e68595bf1a5502be08a94f904b1028691f86f123e102665bc8c27130e309200fc65b0caa4912009c983051a004c0e88741008601ccacf801f0b0616fc04c962726b601e4a2180af01422b12057c31102da56d412686a31e21028604c8013003e260c14681d10e8201ccacf80430b0616fcb1380790996291ca21902901aa02749ad82931e7a0c440e6934f0e8612f40f1870701421954836927725a6471c8cc8a8f23d10266009807d93064ca4039401f851a004c00ec3c101f1004e039801313060c449a780d50e861744000850d0e56025426180430c0e4f1435985f500c64fcc146801d0b22161405b401d9e2a04d42c18493153601f2009c013013200740648687018e070414684cb0086260c18880af05962b0c98f85f514ca1d0a009c013003a032434380c700e605340e0828d0086009c3718125057e007c08f848708e205bc008401f93060c440678ac30e86007cb5586b2824b007406480c7004e0264343831103820a34265804313061cac4038217024a1cdc1ea84930986110c09ac3511e29049600e81c1062217d44424013813200740648687018e070414684cb008601cc4c183110e5603fc1198809004e004c06f84c307aa171c3c3826903d102662868072803f0c4416d823d003d00764c183110e86007404c80cb00ea005c4c1828d013201cc26583110e56033c2869775269e17d41ea84c3278a111424380fd8c96004204cc04313060c4409a80ab0386079c092874304ba007a00ec04300e6260c18882dd05be00740558099158614343a193c5262a1aca00ec01702e201cc0658075029a0a3426582df016e03f400e833681fb260c3a0807306221cac27d934f0bea280c1ea8757098614f4af2401d85720b7c00e80fd123504560798272803b01cc4c1828d016e1d0426580430e561acca8a867907aa045200bc01d002e032a134c4bb07aa03941349514851b0c443e182b90ac6535c14a828d06ed0a564c1831105290ae64c183110e850a56059882885270534039424d862206a41a885f526e5010e4c1807306225ab4ad387c3269e0a4c03983111306010c20c81cf2b4e1c4cae880ff0f1a074406981a703ce0ad40448087023e388a0e8c1d1078e0042021c0730f860c44ad396ad049a567c0214293aa4a05cc74994d7051b003400595af01a9010e03995d1130616a4146871f0b1e163407f8043077e0ddc13c8010851b1e34ae8848d01fe0044413827929422162140d15922fa19548c5427d8852004213cc0eb0bc2255c214949684e7346c6ec8ded13ee37a2136c10f1a49097e46a8d1a84b313ac26b88e10276094e69282c12dfd04fe1f08fa8814313ac0fa895709ae0bf409f879f0fde215405087cd0ee20b1c70b89731bd9028669a80a11a4909469d988d306e508ae25d8441193e009a109c21308d908961bd801084470c9478442138ae2253440842118c3603c4190810d14f65e1a100d665102107fe07880f315e906ee18d8734832302340c8419ba11e066c84381d7214d066e0ea81d92369065e70f815c831359942644185892e24c20b7c939206240bc1cd922482cb184c7c787d0826f0b5c0454129878a168c008411d90c20dd207cd7a30021030e479909707ba426205bc3c30b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x17e2da977f0b66096415f817d07ca177c13b85b5034606b40f4855b2372000c3d992f5071a033c02f82cb28a2408202fd0d52402017c8ea438d9fea0b2c851425983d216d42d982b1023e053424a884522f905f62d882590b6204bc2da80910aaa155c2d98595071a0ab40fa94c507be37a40be8dea87bf34d469b84d50d1e205a1c6c5b1025e16d404885550aae346c66294c51bd60be423a43618b3e0f944ad41839122060c7a64259829a04ba0f4c5590aaa16c42da81e904b213ac1b083dd071a06b423f438d87ba11fc06980c286c316d42ac8361071a06b4216438d8b6a15641b0838d034a10b21c6c1e90b620964275855b0ab215541c681ae86c307a42d8825909d615642aa8361071b034c1ef43618b6a14842d881e904b213ac170812f04ea053406a8d0f071a027418d836084b315640f485550ab616d429084b307fe0f5c06780d3097a0964816842d203a3ff49b68065204912f61ff80d3208e0ffc069842d26f2540ca219125024e45d2259c5550ab20ffc2da852101a612ac9bc9503288611fc8b89123024e410a23fc2df20d507a62aa81e90ab20ffc25e85b508fe196c06984ca88ff390c1ff44778cb6193425941e9897a16d413e85b303d211dc2ee865b167a391404e84d9060a11fc6818fc52e8d11fe2d981e90b6a09f40a687f088ef16cc2da827d03d212f42aa8477099e2cf223bc27d0fe2053413e874f1a0507a60f484bd0b6a11fc174827d08ed11fe23f84bd099f390c722447f83d212f439985b504fa156c2ee865b06e611fc18d85d286e70dcc58841e9897a16d413e855b0aaa155c2d8814d099e20fc18481e92cca1a2c15b8f46899f3a6c07380f10d160adc13844bd897a16d4174814d099d12f62da82e9097a133e0398570897b16d4174827d0ab615642aa8557097a53146c283ff2f2a2d2c069822d099747fc16f902c899312ac32d864d23fa0b7c81544bd8aaa155ca62808a896747f415c9208895712ac15c82d5208512ae92982df209d12a60868c88894719b40bc80b689370234b224497918e031a247c4f51de61e9c9de447f9d6e022a23dcd8508ef2cd44db8cf888eb1eb46d84461a4ce417c17692b088a7402c166900480b3401c88080592265110e893824f25051106221844105be0b6481a4443a44e40cc1769236888340bc14a9228887b40e491782df247d10de16582df250110d608784f10602118433286b90f3654cc97589ba885f1c5c281442d885a0ae416a9046885b414c16f9258873b0e74941905d0596498a211c423247110a616f926a884740dc16f922a884314b429085e712fd00f68dc919f007a40f21cec39d24aa0b54822439d85be0e7220ecd37027f34d468d87991a49030e479813f0185106e58a8b170f322c7220cc2e904fa33e2030c08b00c22c6c2ee85e509d510561d5837083cb03c40f244058bc2054c1b78521080a10544158956882b09f482f812705ae461c9539759250d103e94f927f2eb24602202d39d0bc220ac4ab827d2561100e93692a705be418a1f4c4a909561224ad943e7a54e49b416f82d90572418c96083b525190f7e93a83e121410f6e2b8809f08f90f362d88ed487933d4c45743c7a87a1cc21e2c10d078a03cc3b143c5821a01cc1e18845078a1f4cb3285350f6e03dc03487a2878b3a6c2ee86130ba2176c3e880b329561e6c97594e1058b0b143f043c3821a1ec21cfce43096d09e67678825144e05b432481cd049201cc3d88811021a09e47c5875108f909e62df914b202600bc7148084840f1d7c103420b80e604c4105874501fe185c8a4420b80e604c413c820b0c6a1f4c716879b25d60e7c9c3867d00d2213a105c13100e609e409796a30f620bf454994ed0de61e6c3d28069118e231423e965b041509e6097872f0ec61a2426c8e9b046e09e42e885db0bba058c3b797950b5d062626381890ae10f0630b813101fe44f21dfd1ff24160b2c81643a9a0be0b2c94341ef8cb607ba1d3c08d03a10e9616894728747196c12c430b8aea101c32a830a874313e42449770873f3b7c3e9439da0a20ae482e439b905e05da1ccc8390c5e0fea1cbc3971a11080627682010f090e5e0488cf8872b160ca514393839e13e41fa97228723004c566430b8616020a1c5c52128d10c2e9f4830a86ff008c13d887c86234fa4188437d80160dd21bdc1031af50dce457880d0f3a53bc59b40c981920832060c32501810d9682d92ab05ae4a021b1c10d19190d8617b87be86bf21c429a4337908a52ac3cd92eb2c6e0cda1a8c4d90d060c1439d88b911864bac3bc8e2d04fe1d8a1a7c501091a28449dc85c502be1bda1a0c48726ad0cee762882311ce112a19bc6ed2e02113a191d4071db5057e33b815e864334d40fa8f811bf90c7e6ea8a8717c102161c88084862f0e442cd4311872210ba187c391086d0c2e1c8843485ff0e441b242fb87220d8a17ac39106fd020e1c8837c8023020c00842ed87460042174c42300210b8620d801085bf0e8400842d9873e0042040c08100210b5e1ce801085ab0e6c00842cd87320042165c39700210b061ca801085730e4c0084295874a0042146c597002109e617e965684e70ccc1c5426b873e0f7a134c3070da10976a94887a84b300c42674251811a21ba106c229041909363318414847b5dbc18f42338a66149210bc5330f2d) (q (ReplayFast.packedGroup 6 0xadc26f87b0833301cc30582b707b1061603982bd056e08020bac033025e01cc2368229102104f619a842a81d700cc03981c681af0a1c423843281830be431d4033957a053c01980eb0576192406084a701ae17442dc907f060e3dac757893505320b6c09e871b04de0fb40738336827b19241a884a681d7192406084a701ae174401985b9029e0af418284d9027a03ac38d86830e7622e446192eb0ef24c0c0ba40eb806616e414c866d057a192425380d70b0e03ac0318561037201fc09894f9295505d630d93870fa503ae01985b90cda0af406b86d3108a047c075860129164d6c09880ff068503ae01988450d7204f432484a70b7219b430c8837062a127c78483110fa608e433e40c181ae174403980eb0182061401982b501ae16e41c78a0f0c0219b414c819305061c6c36d8646818303ac01985b90a5a085c0608ac682cb01cc0c240eb8066066411d8033056a05940ba8f8301d505d6183814e82cb08ec0198203056a035c2e8807302ea03ac16882f1060e022c25884d92eaa1ce2075c23b0066035c2e8800100e659dc04581650ec252ac075879a82cb0cc49f78260826f01cc09b40d7aa1200ce09e82ab00661e8c22c80d70f5209fa06bc843029e1924253879d25de1f9c98d8ef3013a186c2e8830701ae07b4a7081c481af074c225403385561924253806d06520aac0a78649094e0c1426c816506be074c46587a906b657b4b1b81f30c3219ac2e88e9b1f3a3bcc06b80331172230ca00800883a70c1418387230f3a4bbc3f38ef303a61f2c11a82b71c610d7e2d58e2f0c250d6e3d493d9270e0d7a0b2c2ab0c92129c0b2814f060e083cabc8603038b0714179c35b0cd505960a78165041e0bec179809f1c5e131a0b2c1651c5e1fc47c785aa873f0adc40f85d1073d117631486250d350aae039813d029e0e3c24c814f08ba0aac183823b1c621ddc0a7845d04760c1c155813d1c621ea41c7885088bb1174039813d130201cc23a814e88bb01cc0a7838f040204f422e861a893311f4408809f0ae112469dd805088eb0e3c100845d813e0622226c5a709c9112617c831d067e571440684991ed90a5eb79956f052e1f3a221c845116110ee83592b505aa4a520ccc2af0daa1a84a428198886f0704372896f0d0d103e3fb96650fe10c4630d89630f4501360d781b7009a580a041c3110105100e2af8e9287ef10ec4ed43e587c619d42df43e380064cba1e0c32910c90ea618d8a18874b136c1dd83bd0a22034c25a87f2873f0adc1cf42c385861e6a0ecc1d91fe10bee3f084ed1c5e113a179c535013e1e8a0c2c67b1c761baa0bdc2f30f261e543f6880f134500de26980f3087613bc087832910025e144ac89530f521eac364879d10a61e5442e84b9089a04ac22e817b0a9e00dc16582fb0eda1a5a09ec0c1074a28d40a740c1829e06140608733078204f41d443c18e8a12441e043a9830a03fc0988845023e43ea1d2c185108a03040a78a2320fe04c2060c185157a01cc3798649094e1bac51a838f0c6a04f40608200830b19240c293c1094d0e760b981d0830b053c83f8733029e13f4197875b2762398c03481850b76023443080b708de07421c0c2bf01f509662558258859f0fdc167437f805e02120f4c1e906fe4a3c15c92a886ff0b64160927e83d349bc92982cd24bd0466327811880cf076c1b9403d87ca416a001c55b03d246e401e85590aaa16c42da852106fe06bca3492b524ce477490a92870006075c03387b32f9e4bd41f192b686ff07a42ac85b5034a4db41bf4119823247d21bfc3a924cd000e313800286cf2dbc3468b6c849f0e94b28417d849204020a5c57b06fd017e0338380807b05f40d181ad03d2156c2ac85550b6216d48dc803d00be09649c687b325ea052a02fc403073a07a40d68559285e017c736903c80bf0de41ce81e90aaa16d4290824f00be103c093913280bf07a40d18403285e093c1ce855b035a156401e91b902fa155c2da85b30a7e4e340eb87bb26fe017c1b3849308de10dc2248a80886f440487a892b226d093e1ce855b03d206b48dc817d0aaa155c82c905d200e075c127844900be22ea201c1ad0ab216d4201439d873a156c0f491b902fa06b42ac803d0b6a155412c938d0f664bd421b425984b2497a21bc17d034606b40f485590b6216d40a5c14b0b6a16c40f4855902fa068c21b91d10596475221bce3707ca3d340f98e85250d0f9621b9260829740f4824902102960f8e74281f31e990e762da94a482fb15640d685b503d248348fa9027023250bc8ab8127294a441a0a8c1db1fe5052e0a59049204246bc82d414b859610dc71b91d48233409c165920080bf017c15b85570aaa052c0be81e9256a0f942ed808b0636155c2aa814b12b6022a02fc1e90aae16cc02f80730e8a4ae202fc55b03d246e40be85b5012206b42ac85550aae017c12c839d0bb6177c0a880ff02310546632801315e90466221824f0596401a02fc55700be07a40be85b50122068c0d685550b6216cc290847507c60f942ed85df023254c406790ae823303540a680ff057e26fc08c84b3043e07eca628bec8233041c08c8151042a2bd2259c5230a422b1423787291c3a18fa23ac379035a4164207812701fe44ca1efd06b10da46521c6c5550aae0b9a02fc1e90aaa16d402f81ad2efe096693f82cb20b1) (ReplayFast.packedGroup 6 0xf6a026c017003600640e68033025e013400b8033025e4c0c3cd92eb118e0632026c6bb11ce186a00bc051002e01a400c804d141e006c039808b0c6a3e04379405180a2005c034806d1f021ad43f1406d8032013400b8a0f00d2006c09b4051802e01a400c804d141e006c33d89790cf9005e00d8017006604bc03980ff0c2e1d1409891432216197489a404d803601cc02683810036013403980fb009a014400c8309006604bc0e2806d0ba2176c03880b32d7205ac0f64071803601cc0e3406d803601cc0e28ef31d3622e407892eb0fa64ef427a818880a3047c422803300a204ba026c017006604bc0348845023e02ac036401b829e2834038801b02920134051801b006604bc3d487af25de23444e285072bde1292026c01b00e20524019812f078a0134051801900e602bc0008f9d1d36027407380790bde0d1c0f0919480f301c403c40af8146006c0c280ea809b013400c830d002e05b44ee82b70ebe009a038c071141a047c27e832f00360064186801700665bac3ad858708e611e409480d3152902ae8c9865d230d028e00c830d01664c5416e814f056e0d2a03cc01b003205246e887a904fe0b12038ca0d006604bc1e2805180a2461c029c65d22b5014600b9192809b00640e180ab2629006e538814e803300640a7838f00e6006c23687b10602133200dc01b287a14ec0a7801b00320e3c01980511de622e497588c1113e3a6c0738f9d013a599409783c5002e01cc27a93bd028a1f4c05c82b7124e0a34174865f0c321044ab0821f039213849b695df251d006e00c814f071e006c02880731006131c24787b6803700640f98abd00e6006c04585d900e2014c02684b08037014400c8a7100350136034804c80db01a422140538a8a2af42848051003200cc097829b056a1bbc25882e90652127405c829680a301cc00c8abd00a2022c2368571071e0c0427a87b1277a1ea43ce94ed0e5d0146019812f0bba4dd400c8abd0bb20e3c30989fd0b5d006e00c8abd006605941c7820a8033006c00c84ed00e60f1c408401980a6014400d8203006604bc2ee8e9b01ce219c45c87d5041a01cc00c818880a3014c55e8033025e01cc045889709e6177490f824b12a2142200dc053157a00cc097801b09e601b40348701021e0324284401b80a600cc0978073003620442ee8051089e01c61818033025e1774051405180e620441978eaf1c761e1200dc053006604bc114801b065e01a47578443156e01c403c90cf221a03c443a401b80a60c04019812f129a006c26c80bb00a1006e019812f00e6052423e813d06560acc087801b0dc21bca029c81d0bee01cc30593bb12421ea200cc033025e0c940578ec5046a058c13440178066005c00c820a802f053c00c8017033e06940d18585006604bc183820702ea289c9b5805304f212dc1cf809d135d05d600b819f03465e4c0e980e7006604bc00c83c5002e067c0d18307040e1a0c7b28a7102ea456a0e9c017033e068c13240198af2053c00c8073002e068c07d41998f0a03dc27f418dabde124200cc017034647c41008107141e005c0c6819f02ea0064ab6819909c6074c40e82230d25074e019812f0bba074c8e2401982ea005c0cf803300e6190c00c897503a6471a100d677002e068c3868636822f000c2df4017822e005c04681ad000600cc03985bf0afe084412082130af20804068829e8423000c0198017011a16fc2bf852b035a276424a824f04760844139424f806604bc422811f050109060a780d1049e0a7c17d423b8066000c0d6808d07c9084e00b8033000606b404685bf07c60baa08bc117029e5a2c19582d30e1a5b0a08bc14f002e06b4068824f022e01a4422873e8423090499c41d3806604bc2ee81d51f39066650186b080db00cc293812e802f005c0a7404d806604bc43388b925d61f1c01989b7025d005e019812f00e601b400b8199071e0f140e98211009a11f2108c06d002e06641c78033025e0f140e9821304221e8a10bc3050e4608dc161930284233abc1084213871e01320e9c749006604bc0398329279658dc02487a90f5e4bbc468857110ce0c9a0ccc06d03a6066209ec033025e01cc09e41d38f160acc01980192cd90666036801703320136034811f1d5e0af47c5804d09cd066608b806c830b4eecb1b8050822f00cc3218019057a492200bc033025e0d1c196832f0656052400b8117089e1f8440e93870f4e219a08bc033025e045c19d4149806604bc03983c3027b11f43a88810802f005c08bc163035d005e00b844f0fc256d4b2a8784802f00cc09780190c860a7c00b9537078a4662036c13d022e0cb4197832b030a06bc0b181492b6a01b20c2c07308c50526019812f06760bea08bc149027a066408b8107035e00cc0b681851c8e0e3c097878f03a6039c10197871d360c942ee881c840700cc09780730425074e0a4813d03320fcc039823b060e3caa0ccc13d03320c241a541c7881e1a2a0ccc149027a06bc0c29603069612849e08354830b0e3c019812f00e60d2c50683090402580c0c4864302e218f20a4c13d035e0d2c18483072c060134a1684e6827b0adc0e28349006604bc039818909ea071c0c2838f000606a447181990bba219c7ce88b9013a4bac5128149028a210c09e8844838f00cc0e2812f129a4eec0cc87a9035239020e2c0730562))) (q (ReplayFast.packedGroup 6 0x144064849308de00f4a6f92d501624db4b0181af057e20b49e082f2807b01542c181170cd654c4249846f01aa03fc0648051285e139c2c181170cd60afc0d481a3018a4d3c30b8243127e396cbb39378803f0154324801f002a00f432d864d00e609f4910403d80e6015400f80150c9209f408b80030ad2160c2c2803d2a164e741ba944d131246e4bca804b00a20afc2a6871d215e07fc13b8058803f01540f781f9003e095c0d69238803f07e40f78055003e095e0f4945b07a5007e0fc81ef0c9201540d6827d022e160c00f9207057247ea0f7c1ef03f3078c03941ef80aa01cc32481ad04fa045c2c184772476193c8f54057892601560468055026204bcb4a805103de07d44ab825f09a60bf410a8e951552015c136879f0f3a1fbc40683212ce61a44017825683df07bc816865b20bd07be0f786590cb64ac41d89287247e016c0d4802f237107be90a8657243a0edc8f891ff0346152c1ee8483239500be017938d0f6a0dfa02ad21f01fe5a5402a8051228e4ad49238957051a0a240f74055811a0f7c9238131023e09dc067808d051e41ac8a390e523ce00b402a81bf03f24fd2146c50b12ae08b40ff417d8cba09aa00ac015087500d600a8035209e41641669064806b00d414a82d5251d00d695482d724fd005600a847f2569005600a803505620a3414b82ab26da478c7ea80812f8a1adc8c892d100461f049be8287027a119409394672a16450485c91c11cfe00ac29f852102d205f49bc42ab80820a5e01a828d24de540c8b88297024e448a14bc035072a49ba00ac03505620a3447c926f0b065dfc9a3801524be10a414b83d50b960aaa158cfc31ece156429442aba4be10a42118717053719ac08b42979faa0324235428d806a410c83280418ab20df49a34035851a410c04088f9050e542c80d854708e2405c23792d108ca04dc09e84571c723f54a338ffb26da00d481180230f824df40b48249029641a497c804082971bfc0a5428d852a4ad2143c389070e14841be4283808a105213cc279059a0b6488d4279a2560ae4890426188a6401a11dc3b9008a078c9ee95ad0a4251a40c1c66f030600420fec261241d059e16b82cd200d00460b380d303fa02dc2b3801083fb156407e401182ce033c069932b0476004416a82cd20cd00461e991b906ca417c00882d721ba483c0fe92a884770f4c0ce904923720d94900927f21aa00440fec1fd11d50676949829520a5059e995819d07fe0d742ac85630ace217c1e9827904fe08ec94a9297236e059c854423b87a60b3411d92c9243a470c0eb8b4684ff0b9c8dc877325720d9c5a9423b859a08ea13cc3d300a2020409b811903361c7416682251b7608ee20392ca844b08946d883f71a1d0676040932b047604dc0ce8003042f07ac04083d309d6085c08c419d80a24cac9c0855b016e0f4c068819d09d6087c14f8278847701449958521022e0f4c11d93810aca02dc17380d1033a087c14f894f175e300c603810b180908ee9958521022e0f4c0f584eb00a2135c10b8b5316362dc40798770842f066c38e80a705720b3416a8ff902a6427a040c3e7047602041f3804501a60594ad68f9a83ab200469e41b387ce078c040c3e701020354025950b06ea53d429081b3025102068318081052a033c14180752a620f9ca85936d268e485c95e90b523be46ec0ea827e8103020406782832a62483485592a126da47643e2929f1f32033c03a800507ce085c4884283a51a0b5495342818afe171499b806301f605d40b2954484ff19542bb414b8ce2052a122c3dd00c9046e1228243023508ce2dc813d046624fc31781c30eba0b6c168972103523caa0d9d36d28d206ca13ec57f022d02fe0f580bf15c909e65d78c0717ba2fcc4ce8be884e71c4430b426fa2ea0ae48c3426980fe5aa414a891484b3260c05a4119826e1aaa01ec4c9007a0964264811884cb47d48fc82cd23e5092e125913084c3480416091f4849f255c13e85e08497449c160911c8483022c58e8f8f1a05028e051946884774e741b7815306e214841728128846f04f425680ea846b0e0caf44017874a005a114c435002d060e0c1801684474d4c00b421d87d2005a10bc393002d084e1cc801684230d0400b420f869e005a106c323002d082e1d08016840f0c7c00b403b8076005a101c9c1002d045608a80168403569400b41ed9072005a0e7c1cf002d05fe0bf801683c30d4c00b41d38ffe005a0e4ca11002d071e4f98016838b27d400b41c39122005a0cccedb002d063654380168313269400b4185910e005a0c0c91f002d05d679e801682d75e4400b41659a8e005a0b1ce1d002d053e7398016829b567c00b4149a80e005a0a2c7f3002d04f627c8016826f122400b4131890e005a097c48d002d03ee27d801681d7144400b40c98a1e005a05dc4db002d02be20c84eb05c2343a055c4f709ea3702051c3910bcd020e00b83fb0b8a20e203cd5e10ead01ce44a81ef14ba4ac2038c50d002d01b6743881906fd01460a68016809b101c2ba80828067005c26d857f14064b54320401b8186178200cc21d02f2086a00bc14f00660e3c196801700360064039804d0c6a11f43d893cb046e0604b6a404d829e00cc1c7832d002e006c00c820f0c36085c3d14033802e006c019812f00e601342278199102101360268073002e) (q (ReplayFast.packedGroup 6 0x1a0c2ae87090076080c105826102fe503c25784c5026e041c145828f03820a1410d82f1017203c40a381e502761e6c3cf92eb0fde058412a82c702850586b1b8c80828f267c71f873b18b622e427a831b287503c6045850b11de1cea01dc1450d0601d415793b90ba2041409080f10076022c61a83051c7d00ee07881450e124ee43418075055e174417b803b18e20584bae84d91ef500ee17b93b90ba204840a384f1063600ea0a3ce3f1c0d03c69dc81450d0601d415785010c3217440828121028e13dc786403b81e2140403a85b70022043cbc29519098a01fc0758129007604dc0bc8e810e51058609086fd052e31ba0a3c08b09b20c1439d88b911864bac3bc9303100230aa0a2c0750b6e0a6400881850dc2058443089f0820b0acc055d3b903921574107407580ea16dc00893b90156157c1d340ab8a024ee410181210326503a03ac07502421bf40a386b9277214042e886190156138c082831b028a059c18d87e70f364bac45b93bd19a5059e70389591be5051622487531196079c11c879d145d041600885010c324ee42e880510242022c0b381450209059e6498d2111ee34aa055d3b90b6e00440b281670156034c1ce4147830a1a0c03a8147036a048437e93b90a02174430c844905ee06c40f3ccd1006e331a0a3c1850d0601d40a381b5824201449dc808b0ba251620a3c1850d0601d409093b90ba2051c3d494592eba381a0a3c79d28b212e46f94075813a01d4055c12100a2090c2808619028e064c055808b036a381c17b8a931be506d617b81b1a70e08e43d4879d29da3772055c2430326051c2808619277217440288121015611240a2c4f704720512055c2430326014426c80ab1a56043c18297af1a4102ae18d8243032602ac0a34193802216dc1ab93b9086205fca168377074d02ae0c980ab13fa377a0c9c5b706ae043410a82f92772174400885012eba199c3d492ef0e761a0c0c2930d18ce19fc186851913e1051e00885010c324ee42e880510242064c0828c930636051c66986671991051e9dc8011086233240bf8cbf01e6041c27a9786820b112419484f703624bac4638801028e1d340828c8883631e6c7168c86832700440458ce506360bdc0c9879b29da331a0c9c4f725d6231c40081470e9a0414668416782424ee42808fc12cde503c37d855d030901d60468074828b022c68b89fd191101d604e85b7002204a406a8501028a01d410194c0828b00442db812903a204849dc850110c259bc2eb41378b6e39842804133a5364aec16a9070825f0e6c1114105820e1ae40bf40e18022078206dd28725260b6492c403f8ada16649f580228023004438b812f026e00fc06d80e12562417c176828724cd0386062828700c1031616f82d920cd0186823829524e500fe008812f0e2e0674387823b04c9004603080c5026e04bcbbf801101fa00fc0308011026e4ce406980e301c205141e78104823301c426140c5825e018409b977f0e161c4401f8011023205141ff84bb079e15540628f3f0b52018a062c0ff018a01740878a048233034c09b812f00c25dfc00880fc80c304bc0088441026e2414030403f807e04bc0088119088104ae087810d199900fe09781372efe00fa08cc03f01b704dc4824099a30e0b648c9403f802204bc01f809904dd03168b0915f0572457204cc0610e1600fc008812f026e026406d80c501fa01fc08c82a505ee48b48e68aa904f6330208cc12f0022069407e40c58e16004406240db826e043c04c80610e161c4401f812f01b6060431b820105ee04640488d9b29de1e6c41d82c8823336246ee8e9f247d036e49e8091021a3302062d22d08b6489204cc10f00c21c2c388803f00a204dc2548cfd030218dc6958201065234a443285b904d90186097801104c90176889910f0572444201fc011025e03f409b811f0302032403881070022014409780d12672505c069813301c6038401f81350126405448d84c3013206ac12581f903de07a4a8485e900c203cc02e822d01b5026604984c3202a04bc217827103621a840c980630d5e0a64b1e8216807f0044097803f04ae01fc0c0812f0e221c2c0d285b90542093c168812b04021e443c992eb0f3a58dca558aa6807f034c0648071002204bc06281ab00a21c4438581a50b72041491e96f3054207c4b1e81f505a2079c0fd809904022b5c4db8b8a802304bc14e801102a64e74b9e8767080a059a008c011036a0a74097811d008a0672008c1b5053a04bca85835d00a20aac9ee855f00225e540698073030204bc08c803f044a066a155c1b5053a04bc0ce41b5a89a078c0da84e6853b04dc097828684df09bc8bd41b5826e0d5409794f503690a5e632803719010a2688e90070596449a130c13d026203aa0dad50b036a0d5408f829d286e1c6a0b3c26102ce44ac16a913082cf09840b38295224d09e61f7972283072084239818284cb031412bc25705720b6494940c5a4ce0314958424b84f2092a0cec289033a099416a906685134ac494382d720bd0996166819c84af499c0fed259059a49ca0c5d21505de062c90541f983f207f2061c0c306e5062e15c90d323fe42848e98409011e062a121c5fd1d3907e613282b905b24812033c3e100cd07be2e38614818b0b0494340b18026022a02cc055085a00f602a8583285e045c335953101aa) (ReplayFast.packedGroup 6 0x37546e0879f00fe053409185ff123a04c43f78015169a316c341961c80eb015c03d812300ce000405a86fd09264f0422f818d2dce01d455980ad0122242c5a08db5021a089c26c8a2310ee0cf407386830ba208cc337409199665c4c65e407b80ce000405a86fd09264f0402b845f031a03fc15f807b190a32cc5818b9501e6024203dc07b184e25c46284091844e441202bc0b500ae50f40488f8f1af50246053809100ae000405a943d2cca0bdc03386fd1682124c62893c11d9a597c65940a7816a015ca1e80471b6d015e048804700ae361c6ea814d02422d3202bc091008e015c10383191e1502460238d150122015c6894091808e345400080b50e6603ac6844075a78234244858c8480af0634000814d130602d437e807519f22e9c318879b064a4bac45b8d0b2782056c5288d0901fe0afc02b40758002019c05a86fd0926053417b80b5031a00044c186fd2782056c5288ab301fe0afc03a8d7b1216328a03ac0571682287c5ec4057812203cc887404780ea011c05d874900ce02d437e813d0262014405381231fc217fc48e95150cd619bc1798619134e24fcaca815f00ae590424281072849029e3928ebb063a0bdc19f880b12ba055c0858db4808f029c02380511a11011e0538047016a50f40288d1281d703cc37e868d2ace266445f885508a20b6491f92b92aee44e2053c31d12ba0c7405a804700ce36d46bd89f70b3e0d84076895b1b5a2d041f0813104ba499a023c983029a01d413082931056011c18e80a71af6395c5a040a7829a260c03a8261052620ac1f58047872e34245898cf901e6029c8928047214101d605a805100ea0bdc10282091b5901d668486e91a15019e05a8081000203ac1ae80f100ce01f403a81051b6a35ec02892a71d763b0c5184105816a020400080eb06ba019c03e807500a20fac75d40759b6e3754346884d1c59019e0408001016a046403381051b81019e03a805100ce05340788d0b1afa2d0c090c31b1cad0466078806701d602041118177025e157c20186a30b4a278409440678102000405a805100cd03c602880f0820b36dc0ac8c5a81e3020405d826101d60dac00080b500ce5cccb4a40eb8102000405a805101d602ec0b582610bfe019a075c051010200040e780b501d604f403e8ebb06360bdc4ae833f142a36da075c0eb00a2020400080b51a1635f418d80671cae05345a140eb80a2020400080751a2a105c6db4075816a27dc0288081000201d405ac0b501c7004401d8080816b02d40288d10816b02d46e9818d17be0c646d980e312e232ea071d3c102c623646de40b5867236cc1f58d10815b2f84b898bd880cf019c5278dc11a16042c6df406780ce01d67ec8d1480cf3f644bc8dd480bb0c6cb898db680b338141f58d2680af004421f84928097124c040403d80ce428415c90a880374ad494a82b924e9000e00d80132906000c2bf812f0096015c2dd81b28037016400994831306000c2bf812f0096098403e8259273a006ca2d803c80374e7407e80d30036017202cc0132906260c001934f05a20b4c2bf812f071a053c02582bf0b7606b40d481a3002a02049ce897f016a124c02c86e723720aa4a1783bf0512075c0ff40038026520c025857f022e01d40ba804b0026520c9968003130625fa055cd15164234e41238d06812b4bac46388b72bda34aa049cded12ba34e203bc3cb09ea104c4fc8840809700442de81b2805f00bc8df4043809604c4a7b8042809705cc008804b076e124a021c1310085012e021813100aa02540258377029202b41f893c3023e0ab40db81b9012601dc9c5851301c6046204aced5055a047a021c011092611c405b804b03060dd2000c5bb0086014401d80950002058c15f8144800319b431982992d2a174400080fb008601440c68755015602ec2fd86030bfe057409283130cfe072a055c0eb012a5a540c680ab0772157c0b9810506ed03ae02180512d2a03ec01d82bf0522084c2b089de8157025409880432d2a023424d876501e1025607d9695031a06240758121074d010e05580512d2a063401d85bb011a19b409b8145012a010c9ac948b0285025604681370129051604685bb2d2a0634569848b028702dc0b98926826f03ec10982ad07990256055813100a2063401d8095026e050c0a28b1d045234720a2c2f72f5e2d545f589291b65050e6938f8d1bb50256b4a844d073602ac09880510ba2063404a8143011632245008d1682871d2c2cf8b611b7e24a45fb409581565a54226839b11fe04c408f85bb05321134b4a85d10002023407d8051031a022c08788f50d8e02540b884a30abe22941bb83ef024a467204ad6950ba2000407d872d124e025406484c30872258209dd767298103c625180d4815703ecb4a80ab0bfa17c40758189031a0484078853d0b7627c209bc10f136103c607d80eb031a5a540c481210386198c1d340ab831205d402896950ba2063407880ab031a03ecb4a818901d604840ba80512dce2aa403f9344815702ac74d8b5681e3062407980f08243100c4528173020b05c406a40f18ba206340558b1516ae0c6c2cf40ab815633ec5d487591a1102ae0558bcb1f1e2fb2055c1df125235ea03ac22300a900ee01d81c703a601a42db801127723c7c4528f02807702ac9dc85d10002140403a81050022073c09082af028a)))) (q (q (ReplayFast.packedGroup 6 0x3c037800501920414235945b00a201fc01081a10ad600cc15680d9004e0f4412780af05ee06ea019c00f00360204a2d81a1053e087c0088057029201440118017047a00cc1ff81eb00e613ac1b18e5715c900ce028801b01020324007806f000a0524035945b0342087c11e8011057e0a7c044810508ca11ac2e8838b01460f44a348027101214b4072888101ce05dc74d808b12ba2fb2010c01b0102004402b80a080370414011800f0036036c0d692328037008c007826501a6034402880330042198c0d2801a8043011c071802121c1006e0d5801b07fe07ac01a90e123ba46e490a92f724cd00d615c803d236100ce028800f01a2034c011808104ca032409e8011035a06ac1f1827d0112021c0d28485043e0a7c25d822b07fa48fc26080af018602fc116818a8047003c0228081002250e401a803302a64f740f1950b030e047442f83d70a7e01cc06880d304fe0b34011403581020a9c11d4033810250e4905929903c64a4c2a181532a16061c1eb91b70286034406981d721b627348544023a1764b2487191c3011e076c4bd400f8102005c0078595033a008c019905f05b2411c2ca819d0022124c22b846f20e24db49bc902525f2052c8374033802e0bb414a92670d6e4aec0198231257100ce14a80110926115c9b6814b23b9008e0078595033a020400b852100460bb414a92671cfe09a2011c595033a16342c8858900d6417c71e906d204a41c416c8651208e008c83785430dfe00fa011c5210a5a0044b1486ad09260dbc4c1822307de11aa007c017001e419c011800f20ce417c019803920a65dfc00790670066417c01c905304ea003c83380810022045c020866320da417c01a8ffc8083003c833803320be020401c90531c7a01ac020804b01924e9a025c081001e419c008829a8083417c00881170072414c7e7866a80730de49ce842c8067003c83380810022045c3248e3d20be01ac05d8041085a51342ac80330096139c80781a908ce04f40cb901d098610ec816866b00720f3c475853d2f7901060408011001e419c08b864920be0104823936d268e011c13a90251ffa102c836866308fe40b4a21824509ce06a480e4023a0be16142bf85830b0240948369053026609ec203845b00bd003e040800f2562008ca2696a8806701040088869009604f40cb81210909008e04080fd0d6e4aec9b691dd268e499c01880172d52008c21e81010f8206a4124937d12be46e2007c0170066003c07e82df268e049ca219124801f0b5400740358816011a007c017010251349ce83d7002201ac48c81271d9644b402b81a300e219240d4910328d6003c87f95310cc64304032801480670b7c03080330ece09a2019c2df00c20204008801709263f2c0ce806b027a11bc23294672a164b341fa90bb23864db401a91e50a9a076c4954017a30e005c8ba8033009a005c8ba804f23260a54166901922f60a0c8c7404f809a005c8ba8e6f11f2406416a917a809b005c8ba804d009e014c8bd82d503c64062029c04f009a005c0209174801f02ec33595ad07de188c007800b11e1013e02683d7002e45d48c98295059a40648bd918f28720a9c008945b0292466c8ce91990a861bfc2b986710ca21664336888911162afc06b8e16809b005c8ba8033809e463a00bc35d00a603341eb8099002e406401885bb029e0ec48bd805b009a01b40429199229a1dfc0cf92f522a63a140f980328133014c1ae82df04de0ed480c404d80b6013406640538152014c04c40a9a326420c0be915a80a7014c8c9409981a602648c99019015200c41eb93c9296e0c3a066c0a9019a05360468080819b02a41ae80cd01320ed413740cda2b60ecc1de917b232620cc32e90c504d6033484140a9a0320b7c018915b074646540a7813102a240641ae9193016e02a40a64151876245ec78b9199000609320a7d15b203200c416f835d03a2255492081a9229a2b742a99083019e4314a3e81be809f0edc8c983ab22f6053c1eb91870772406402d804f21f600b40428783108e014c187414f8772406402790fb005a01c406483ab22f6016c1db91930ade461c0988ee91dd6547c8a685470e4e3ab48629199151a130c0a7951b0a3a003c1b686490cae073422286112329013e8c383ab22f60edc8c9804f029e0f5c1d5917b076e464c2b7918702a246542a08657061e2124446831682a3013c0388ee91dd6037c1fa414faa3e0ddc8a6855f2a36195c8ca414da6b6454a0a4c0fb054e516c3ab4125821e049206ec5bb04a2126cb4a866d0b160a64000951f07f2037449341478a2e58da0a2cc8f1a3a28a40454143a56a4a5416692c880bf5144a20805e826f005438e82d5026e075c0a8413783b24692097c219218d038e15c840708124342025c0e300950496b9585cd1a790486a7b852e8233097c7c697af01e6094a026c3d70099016608c820911f6016208ccd171bba377c535810b1bb504160408011092503c610f8331044103b669282091bb103ae4ab8155221502d608784a8814f022c0538d171a3a02b67ec8d20814f12e4a1e879b1a4e4bac0ea4091860a0bdc045407b9f36059203ac0bb04c1019e7a7880b118e13ac27b96332b8a591c310847b1f66328a02ed5bf19f1015e2c18116808f014402380751a2a015c17b80b50636019c6db805d082e53bc0798aa9068a) (q (ReplayFast.packedGroup 6 0xa400a80510022022c013943d1a2d009e00a80510022022c00785d1000a3bcc7ce88b9013a4bac74c80b9124d0076014801500a20014000801d003f34ac2128d20803b001401d8029002a0144008808b0652007446b8d1c803b00a400a80510022022ca1e8fd91a2d00460028075001e17fc009801500a200440ba801d1a4a2c5c68b86650f36231c00a8051018d00760088175002a014400e8425015900760088175001e17fc009801500a2001400e8d1b1a3a348458a8d09047e253411c8ba90dde321a00ec10f02ea004c399801500a200dc0ee8b2080231ccc00a80510022007400f8d1d1a4e00dc69e401f803a007c013801500a202b400785f3002a014400280f302b21ba446f96ff186a324c35f81f7055a0642013c013002a014458b8d17028e34aa00fc01d001e17fc009801500a209b40878b171a2e199424b879a803b003c2f98605002a01440f68017823e02d400b4015803a007c00a800f0bfe1814002802f026204f417b8051063622bc4ae8093101613dcb198f0d1cca36c41e48cc50c3210fc74b80b901e22fa200ac00f0bfe1814028800501f605d409880830029007e00e800f0ba2001400f80010636167c0114025863623fc4ae8ddc803f00a400e802f00520bdc02880050076007a011c95d1bd5007610488ff003a001432480bb00a209840118013022a03e2011c0bb000a09846ee401d8636204c007c005004e008c008813100aa088c00e80250056003c6ee80311315003e0028023004e0044098805504460074012975d001e2a7c015800500460154111825b16ad00ae104801c804b0bdc028825f29da1e6c3d292eb118a5d746ff881b1bf90076011800500aa088c0988011004e01440458305027e008c002801d0046001402a82230262004401394df07fe0274016402380f6008c013816b005600d4079803309a6027409c879b118e4bac06780d3000a0da40288d3910024e1cb1b8d25191a041c11a834d2bda00e4012402382d6034c0028023075a01ca019c033000900d6002816b0066014401589d3004e346c6908035162a004c059808b1a1203dc0c78c2929c22ea201ac02b02d6014469080271a3602ec01a8d17047e3424a1295b92bda027c083810d0172232c5d48c8725de219c045872b007208dc2004039827a001406983f1059e0654568403580560144690810f004e06f2019c36b06d20832018ca6b1bba040c6d6402b831200ac00288ff00ea0bdc01380510412377c27b894b2c6603e45f296b1198100ae47f8027017601440cc80ed027a0bdc002816b06d6009c028831b1e9e024c4ae880b09ee58cc4548e651442331435c852f01be041c0158480805f0144104825e805b0144048808b083616b420e402b800a0e144df8358804f00140138e330056048c02a81e0805700a40138051012200141ff809d0076000400f80a6805301d400240278cde00141db83ad0776008a010c2a31d35007e7ab8058803b0edc039401582560462007c4f1021e0ea2005c31b1eae295a003c0070036417a003c015001601fc943801d003e09dc8be8007005e467c00791d8803f01fc00e800b22fa001408f942d00ea2a6200ec01d002a002c00f9286801f016c0078004803f00141db813100b6005c93381a3023e00c48ee8277001d00760028131002a002c943805b00fe02dc00b811f008609dc14790b323ba00ac0074015801601fc943801f016e007400b800502620d5408f93c304ee016c0029113244e00b404287810efe4d3497a9451239e067c8dc80150aa603d417f401f80160144002801f246a0edc28280dd0231007e00281312469002e005923e802b00c400291b906fe154ca95400faa5a5142005c00b233e00b4a97913880170014943805b010a1dfc03f800f001604a40d191d8801f4f4497a857d0041002e09392872272001402d80850f024df407f80050492099c13191b91e4205a42a98551255a0edc93140058036003c002977f001500160028461018a0182007c081001611c4007400d80360352005c01b01fa0016005800500360672005c0812f8e003a002c01f0ab2020400884932a1653dc0f1939d29ea044c06a805101920f5c006800b000a00a43358401002a15fca98812f012e12fc1e780cb00c606bc013800f03e6002c324810708e650b408d82ad050a1a0c13982f10e6614540ff88992f5e04b43f28b1515ea08bc0bd4029a9ee53d4005800501020324008849304f201ac234800e803f1564040944d0022518c08b852d0926542ca7b81e3273a53d409e8051019201ac00f862327e6003a00fc00d01aa0204008800b019607cc0148989092604f408b852d07c625fc0f580150a5e5c54242942d055a007c075828d11d643fa013c1370335006e00d814c80430084a53401b811a003cbe2802700660ae41ae80db06ba006a019c027001e5f1401a803303f900d60f1800f2f8a009c00dc1ad0035009e013803524cd009e00797c5004d00d60078033820a11cc11d4027a50e0b0495881ad247d008e094801d0ab2020483192a7251a486c02d830b258a008c9618027248200be0d48128804f486c831802f0101008e33182808043044417a401ba4660ae4917400f801e034400780d3001e006ca2d8021076a19b2010c00f0036020400880570042069c9218023247e0b64917402180360204008805700d6) (ReplayFast.packedGroup 5 0x1f404580071a7a090468e804705c638b43408144800f01440018005026201f40458001287a3484007805100060014098807d01165994a1e8e2f1d7633ec6148c87013e3e3c5d484371629000e0078051001a0044001800709d634e419488010f521e747458b1b0026022c3338d1a800f000c0078011021e00340288015000e01246834007801a00440018015001e043c22b8051130e0f2c20f800706f24d6c37c80b9002e02ac5da81c1043e006430c831500ed005e20f800706f20ca430e8076802b003c0288cf91a2a135c19483c11fb25e140458d11026a309a001c01108ae00340078051002e000c045801519f2243c6844015801a01440088457002e000c04584d909e20054123801b02822c5200ac0510116003c67d80151201005e00680511a361094008c00d00a20014008801d002e3494098806902ea34d4045943d1a350076008800d001e01440028cfd026201a40ba8eb8802f00440068051000a005c123801b162e04c40348175163a022ca1e8b148037261c02880130116003c00a890110d62ea404d850a802f00440068051000a342c098806902ea3af2008c00d00a200140088d0f1a4a34e427a82610652260c68d808b01e650f44fe97871a6a3234083821c8023003c0288005002e0984262898301160c1400894ed0f36231c00d805d1a0d006e18294ed0f4a23143d0883500a20f042ed95511a2a251c27a84471369005e007805119fa342c6958247078202c458b401580a201a40c080168023003c0288d21078233ea006c01106360bdc007800d0e46271c4c5895d1016055c1bd400d800a0034098801502ea0c6c007895d1b220bdc7a7880d0f3a0c6c4ae800d002a004455d895b12ee238404e80e7000a04c40ba800f16ae31940b685ee802b004418d82f712ba007400a801a803b0bdc7a7880b118e0c6c007895d0022007401096471af500860078d92803b004c18d895d0c8a2aec5ac401b801e01440338daa802b19146f9400d801a004418d82f71eae257400d8013003a191400a401d801e362200dc2f71e9e202c463800f1eae006cb2386451af9006e18d800f1b36271c703401595762d8a006c0110006009418d82f7001e3d5c4ae89c71b11000e07d800f1306004c07084210006047c006822303ee171403c400d8036014407f82bf09cd000e00d800502ea004c07d800f07f60ccc001816f00aa020c2af80b702f204ec0064011801e0c6c275897703ea0ebca778e8b115e20345a980131d9a008a007c01500a20044045830509b2003c2e8801d00421d2474d87d701e608fa010c027002a0144008808b001e17440028e9b004203cc0e28d1c804f))) (q (ReplayFast.packedGroup 3 0x3bc26b895b08aa0022008c007001e22bc40682f71eae0c6c4ae8005000600046ef8d93026201f472b89771be62d647668c66801b001c00280030076003ca778b551d16363a003c005000600040288007003e0034003800500060004007805106523f6467e80110116004c58b8e8b0f363d8404a4011800e0144007800d1fb233f47178c8900063e3cb328b171856004421b8baa8023000c04f8046801b001c00280030076000400780511a0627b469e8d2709ae0ca4087978510020494a128c310f521ebc009830d0f3a4bbc468808b264e38b497d8ef31c922ec42a4867108b9001e00280030076000400780510262) (q (ReplayFast.packedGroup 2 0x144004800b084e240c4ae88af09ae256c6f78df114fa202c3b880a509ee3c3434c80c101d20f2405e8046801700240038013075e0032004c00705ee0c6c007800512ba3d5c00480130422002c72b8d888013003c00388af10164bac008963702120c6c4ae82f7000a000c000880d081a042c3ce88dd1b22) (ReplayFast.packedGroup 0 0x3831b000a000c01d8001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38643 : (runProg 6 (evenMask 217) (s38643,get4 s38643 0) p38643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h79 h80 h84 h88 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,Z6751,(R u1 Z3 1)⟩,⟨Z1161,Z4556,(R (R Z7652 u88 88) u104 104),Z1161⟩,⟨(R Z1974 u104 104),Z5580,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2775,Z5859,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z150 12),Z3771,(R Z6921 u28 28),(R u12 Z150 12)⟩,⟨(R Z1384 u28 28),(R Z4663 u106 106),(R Z7772 u104 104),(R Z1384 u28 28)⟩,⟨Z2239,Z5652,Z2239,Z2239⟩,⟨Z2942,Z6118,Z2942,Z2942⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4347,(R Z7219 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5445,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5721,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z6384,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z936,Z4449,(R Z7372 u104 104),Z936⟩,⟨Z1791,(R Z5514 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2603 113),(R Z5792 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3352,(R Z6576 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z6810 u104 104),(R u65 Z30 65)⟩,⟨(R Z1198 u88 88),Z4586,(R (R (R Z7684 u64 64) u88 88) u128 128),(R Z1198 u88 88)⟩,⟨Z2035,Z5597,Z2035,Z2035⟩,⟨Z2797,Z5935,Z2797,Z2797⟩⟩,⟨⟨(R u14 Z256 14),Z3830,(R (R Z7000 u64 64) u128 128),(R u14 Z256 14)⟩,⟨Z1408,Z4687,(R (R Z7799 u44 44) u104 104),Z1408⟩,⟨(R u45 Z2302 45),Z5671,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2976,(R (R Z6168 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z562 u76 76),Z4373,Z7251,(R Z562 u76 76)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5463,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2506 113),(R Z5737 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3104 u128 128),Z6442,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4481 u103 103),(R Z7503 u88 88),(R u84 Z1023 84)⟩,⟨Z1831,Z5530,Z1831,Z1831⟩,⟨(R Z2654 u20 20),Z5809,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3455,(R Z6614 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,Z6842,(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),Z4615,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z5615,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),Z6030,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u15 Z318 15),Z3877,(R (R Z7052 u64 64) u128 128),(R u15 Z318 15)⟩,⟨(R u29 Z1468 29),Z4710,(R (R (R Z7822 u44 44) u64 64) u128 128),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),(R Z5687 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3004,Z6218,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z741 15),(R Z4395 u106 106),Z7278,(R u15 Z741 15)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5481 u103 103) u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z5753 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3206 u128 128),(R (R (R Z6490 u64 64) u88 88) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u93 Z1070 93),Z4514,Z7552,(R u93 Z1070 93)⟩,⟨(R Z1866 u104 104),Z5547,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2682 49),(R Z5827 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3500,Z6654,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R Z6863 u44 44),(R u1 Z101 1)⟩,⟨Z1346,(R Z4642 u103 103),(R Z7744 u104 104),Z1346⟩,⟨(R Z2213 u44 44),(R Z5634 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2863,(R Z6072 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R (R (R Z7151 u64 64) u104 104) u128 128),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),Z5425,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5704,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3035,Z6278,Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4426,(R (R Z7345 u28 28) u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z5497,Z1734,Z1734⟩,⟨(R u113 Z2555 113),(R Z5771 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3317,(R Z6544 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z1128,Z4534,(R Z7616 u44 44),Z1128⟩,⟨Z1940,(R Z5564 u103 103),Z1940,Z1940⟩,⟨Z2751,(R Z5843 u106 106),Z2751,Z2751⟩,⟨Z3547,(R (R Z6698 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z6757 u44 44),(R u1 Z18 1)⟩,⟨Z1170,(R Z4561 u106 106),(R Z7656 u88 88),Z1170⟩,⟨Z1984,Z5584,Z1984,Z1984⟩,⟨Z2779,Z5863,Z2779,Z2779⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3794,(R Z6952 u44 44),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1391,(R Z4669 u106 106),(R Z7776 u44 44),Z1391⟩,⟨Z2274,Z5657,Z2274,Z2274⟩,⟨Z2953,Z6132,Z2953,Z2953⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4352,(R (R Z7231 u44 44) u88 88),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1528 93),Z5450,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5725 u103 103) u106 106),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3082,(R (R Z6398 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R Z960 u20 20),Z4456,(R Z7377 u44 44),(R Z960 u20 20)⟩,⟨(R Z1813 u103 103),Z5518,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),(R Z5796 u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3372,Z6588,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R (R Z6822 u44 44) u88 88),Z35⟩,⟨Z1205,(R Z4594 u106 106),(R Z7691 u28 28),Z1205⟩,⟨Z2042,(R Z5601 u106 106),Z2042,Z2042⟩,⟨Z2805,Z5974,Z2805,Z2805⟩⟩,⟨⟨(R Z270 u8 8),Z3854,(R (R Z7008 u64 64) u128 128),(R Z270 u8 8)⟩,⟨Z1412,Z4694,(R Z7803 u104 104),Z1412⟩,⟨(R u109 Z2313 109),Z5675,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2987,Z6179,Z2987,Z2987⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4379,(R Z7258 u44 44),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5467,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2510 113),Z5741,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6456 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4487 u106 106),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u84 Z1030 84)⟩,⟨(R Z1840 u44 44),(R Z5535 u106 106),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u84 Z2663 84),Z5815,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3462,(R Z6622 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R Z6848 u104 104),(R u65 Z67 65)⟩,⟨Z1307,(R (R Z4622 u103 103) u106 106),(R (R (R Z7729 u28 28) u64 64) u128 128),Z1307⟩,⟨Z2156,Z5619,Z2156,Z2156⟩,⟨Z2840,Z6038,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z332 72),Z3881,(R Z7099 u104 104),(R u72 Z332 72)⟩,⟨(R u29 Z1474 29),Z4720,(R (R Z7836 u64 64) u128 128),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R Z5692 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3011,Z6228,Z3011,Z3011⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4402,(R (R Z7291 u64 64) u128 128),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u80 Z1644 80),(R Z5485 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2527 49),Z5759,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3211,(R (R Z6502 u28 28) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u93 Z1083 93),Z4519,(R (R Z7570 u88 88) u104 104),(R u93 Z1083 93)⟩,⟨Z1871,(R Z5551 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z5831 u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3517,Z6666,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,Z6875,(R u65 Z115 65)⟩,⟨Z1353,(R Z4648 u103 103),(R Z7748 u44 44),Z1353⟩,⟨Z2219,Z5638,Z2219,Z2219⟩,⟨(R (R Z2889 u88 88) u104 104),Z6084,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4329,Z7174,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1496 93),Z5429,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),(R Z5709 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3042,(R (R Z6290 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R Z907 u20 20),Z4432,(R (R (R Z7352 u28 28) u64 64) u128 128),(R Z907 u20 20)⟩,⟨Z1750,Z5501,Z1750,Z1750⟩,⟨Z2575,Z5775,Z2575,Z2575⟩,⟨Z3321,Z6554,Z3321,Z3321⟩⟩,⟨⟨(R Z1143 u88 88),Z4539,(R (R Z7629 u64 64) u128 128),(R Z1143 u88 88)⟩,⟨Z1946,(R Z5568 u106 106),Z1946,Z1946⟩,⟨Z2758,(R Z5847 u106 106),Z2758,Z2758⟩,⟨Z3561,(R (R Z6706 u64 64) u128 128),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z6766,(R u65 Z22 65)⟩,⟨Z1186,Z4568,(R (R Z7662 u88 88) u104 104),Z1186⟩,⟨Z1996,Z5589,Z1996,Z1996⟩,⟨Z2783,Z5867,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z200 1),Z3803,(R (R Z6974 u88 88) u104 104),(R u1 Z200 1)⟩,⟨Z1395,Z4675,Z7785,Z1395⟩,⟨(R (R Z2291 u76 76) u106 106),Z5661,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2962,(R Z6140 u104 104),Z2962,Z2962⟩⟩,⟨⟨(R u12 Z522 12),Z4360,(R Z7239 u28 28),(R u12 Z522 12)⟩,⟨(R u93 Z1535 93),Z5455,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5729 u103 103),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3092,Z6410,Z3092,Z3092⟩⟩,⟨⟨(R u84 Z969 84),Z4464,Z7383,(R u84 Z969 84)⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R Z5800 u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3432,(R (R Z6598 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R Z6830 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4602,(R (R Z7697 u28 28) u104 104),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2053 u8 8),Z5605,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2817,Z5994,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z286 72),Z3861,(R Z7013 u104 104),(R u72 Z286 72)⟩,⟨(R u84 Z1444 84),Z4700,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u84 Z1444 84)⟩,⟨(R u109 Z2317 109),Z5679,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2995 u106 106),(R Z6190 u28 28),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4383,(R Z7266 u104 104),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1590 93),Z5471,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z5745,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6464 u88 88) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4495,(R (R Z7530 u64 64) u128 128),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1852,Z5539,Z1852,Z1852⟩,⟨(R u84 Z2667 84),(R (R Z5819 u103 103) u106 106),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3467,(R (R (R Z6628 u64 64) u104 104) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z6853,(R u65 Z71 65)⟩,⟨(R Z1328 u28 28),(R Z4626 u103 103),Z7735,(R Z1328 u28 28)⟩,⟨(R Z2160 u44 44),(R (R Z5625 u103 103) u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2846,Z6050,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3885,Z7133,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1484 93),Z4730,(R (R Z7848 u64 64) u128 128),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z5696,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3026,Z6242,Z3026,Z3026⟩⟩,⟨⟨Z830,Z4406,(R Z7325 u44 44),Z830⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5489 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z5763 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3235 u64 64),(R Z6518 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1101,(R Z4524 u103 103),(R Z7589 u104 104),Z1101⟩,⟨(R u109 Z1906 109),Z5555,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z5835 u103 103),Z2734,Z2734⟩,⟨Z3531,Z6676,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R (R Z6883 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1357,(R Z4652 u106 106),Z7757,Z1357⟩,⟨Z2224,Z5642,Z2224,Z2224⟩,⟨(R u49 Z2895 49),Z6092,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4336,Z7178,(R u14 (R u12 Z471 12) 14)⟩,⟨Z1500,Z5434,Z1500,Z1500⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5713,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3046,(R Z6356 u88 88),Z3046,Z3046⟩⟩,⟨⟨(R u84 Z922 84),(R Z4438 u103 103),Z7357,(R u84 Z922 84)⟩,⟨(R Z1760 u106 106),Z5505,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2579 49),Z5781,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3328,Z6562,Z3328,Z3328⟩⟩,⟨⟨(R Z1147 u88 88),Z4543,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R Z1147 u88 88)⟩,⟨Z1957,Z5572,Z1957,Z1957⟩,⟨Z2764,(R Z5851 u106 106),Z2764,Z2764⟩,⟨Z3569,Z6717,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R (R Z6778 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1193,Z4576,(R (R Z7668 u44 44) u88 88),Z1193⟩,⟨Z2003,Z5593,Z2003,Z2003⟩,⟨Z2787,Z5871,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R (R Z6984 u28 28) u104 104),(R u65 Z233 65)⟩,⟨Z1403,Z4682,(R (R Z7795 u64 64) u128 128),Z1403⟩,⟨(R u45 Z2297 45),Z5666,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2969,Z6154,Z2969,Z2969⟩⟩,⟨⟨Z558,Z4368,(R (R (R Z7247 u28 28) u64 64) u128 128),Z558⟩,⟨(R u29 Z1555 29),Z5459,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),(R Z5733 u106 106),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3099 u128 128),Z6426,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z988,Z4471,(R (R Z7394 u64 64) u128 128),Z988⟩,⟨Z1824,Z5526,Z1824,Z1824⟩,⟨(R Z2650 u20 20),Z5804,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3437,(R (R Z6604 u44 44) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,(R (R (R Z6838 u28 28) u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1278,Z4608,(R (R Z7707 u28 28) u104 104),Z1278⟩,⟨Z2083,(R Z5609 u103 103),Z2083,Z2083⟩,⟨Z2828,Z6012,Z2828,Z2828⟩⟩,⟨⟨Z300,Z3873,Z7022,Z300⟩,⟨Z1452,Z4706,(R (R (R Z7816 u64 64) u104 104) u128 128),Z1452⟩,⟨(R u109 Z2321 109),(R Z5683 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,Z6200,Z2999,Z2999⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4389 u103 103),(R (R (R Z7271 u64 64) u104 104) u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1606,Z5476,Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z5749,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3182 u64 64),(R Z6476 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z4507,(R (R (R Z7545 u64 64) u104 104) u128 128),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1859,(R Z5543 u103 103),Z1859,Z1859⟩,⟨(R u84 Z2672 84),(R Z5823 u103 103),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3493,(R Z6640 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R Z6858 u104 104),(R u1 Z91 1)⟩,⟨Z1335,(R Z4632 u103 103),(R (R Z7740 u64 64) u128 128),Z1335⟩,⟨Z2205,(R Z5630 u103 103),Z2205,Z2205⟩,⟨Z2853,Z6062,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z420 1),Z4314,Z7139,(R u1 Z420 1)⟩,⟨(R u93 Z1488 93),Z5419,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5700,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3031,Z6258,Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4416,(R (R Z7336 u44 44) u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5493 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R Z5767 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3259 u128 128),Z6536,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1111,(R Z4528 u106 106),(R (R Z7605 u44 44) u104 104),Z1111⟩,⟨Z1931,(R (R Z5559 u103 103) u106 106),Z1931,Z1931⟩,⟨Z2746,(R Z5839 u106 106),Z2746,Z2746⟩,⟨Z3540,Z6690,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,Z6907,(R u65 Z129 65)⟩,⟨Z1376,(R Z4659 u106 106),(R (R Z7767 u64 64) u128 128),Z1376⟩,⟨Z2235,Z5646,Z2235,Z2235⟩,⟨(R u113 Z2927 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4343 u106 106),Z7182,(R u14 Z478 14)⟩,⟨(R u29 Z1504 29),Z5438,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),(R Z5717 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3050,Z6368,Z3050,Z3050⟩⟩,⟨⟨Z926,(R Z4444 u106 106),Z7364,Z926⟩,⟨Z1765,Z5510,Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z5788,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3337,(R (R Z6568 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z1154,Z4550,(R Z7646 u88 88),Z1154⟩,⟨Z1969,Z5576,Z1969,Z1969⟩,⟨Z2771,Z5855,Z2771,Z2771⟩,⟨Z3575,Z6725,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,Z6754,(R u1 Z4 1)⟩,⟨Z1164,(R Z4558 u103 103),(R (R Z7653 u44 44) u88 88),Z1164⟩,⟨Z1975,Z5581,Z1975,Z1975⟩,⟨Z2776,Z5860,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z156 12),Z3773,(R (R Z6931 u64 64) u128 128),(R u12 Z156 12)⟩,⟨(R Z1385 u28 28),(R Z4666 u106 106),(R Z7773 u104 104),(R Z1385 u28 28)⟩,⟨Z2240,Z5653,Z2240,Z2240⟩,⟨Z2946,(R Z6122 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4349,(R (R Z7226 u64 64) u128 128),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1509 29),(R Z5446 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5722,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6386,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z955,Z4450,(R Z7373 u104 104),Z955⟩,⟨Z1799,Z5515,Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R Z5793 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3353,Z6578,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z6813,(R u65 Z31 65)⟩,⟨(R Z1199 u88 88),Z4588,(R (R (R Z7687 u64 64) u88 88) u128 128),(R Z1199 u88 88)⟩,⟨Z2036,Z5598,Z2036,Z2036⟩,⟨Z2801,Z5939,Z2801,Z2801⟩⟩,⟨⟨(R u14 Z264 14),Z3847,(R Z7001 u104 104),(R u14 Z264 14)⟩,⟨Z1409,Z4690,(R (R Z7800 u44 44) u104 104),Z1409⟩,⟨(R u45 Z2304 45),(R Z5672 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2979,Z6170,Z2979,Z2979⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4374,Z7252,(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),Z5464,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z5738,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6446 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4483 u103 103),(R (R Z7505 u44 44) u88 88),(R u84 Z1024 84)⟩,⟨Z1834,Z5531,Z1834,Z1834⟩,⟨Z2659,Z5810,Z2659,Z2659⟩,⟨Z3456,(R Z6616 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,Z6843,(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),Z4616,(R (R (R Z7722 u28 28) u64 64) u128 128),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z5616,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2837 u103 103),Z6032,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R Z7057 u28 28),(R u15 Z320 15)⟩,⟨(R u29 Z1469 29),Z4712,(R (R (R Z7826 u44 44) u64 64) u128 128),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),(R Z5688 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3005,Z6220,Z3005,Z3005⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4396 u106 106),Z7280,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5482 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2524 49),(R Z5754 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3207 u128 128),(R (R (R Z6492 u64 64) u88 88) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u93 Z1076 93),Z4515,(R (R Z7556 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨(R Z1867 u104 104),Z5548,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2705,(R Z5828 u103 103),Z2705,Z2705⟩,⟨Z3501,Z6656,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R (R (R Z6868 u44 44) u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1347,(R Z4643 u103 103),(R Z7745 u104 104),Z1347⟩,⟨(R Z2214 u44 44),(R Z5635 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2867,(R Z6074 u44 44),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R (R Z7162 u64 64) u128 128),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),Z5426,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z5706,Z2382,Z2382⟩,⟨Z3037,Z6280,Z3037,Z3037⟩⟩,⟨⟨Z883,Z4427,(R (R Z7346 u28 28) u44 44),Z883⟩,⟨Z1735,Z5498,Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R Z5772 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3318,Z6546,Z3318,Z3318⟩⟩,⟨⟨Z1140,Z4535,Z7618,Z1140⟩,⟨Z1941,(R Z5565 u103 103),Z1941,Z1941⟩,⟨Z2752,(R Z5844 u106 106),Z2752,Z2752⟩,⟨Z3550,(R (R Z6700 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z6758,(R u65 Z19 65)⟩,⟨Z1171,(R Z4563 u106 106),(R (R (R Z7659 u64 64) u88 88) u128 128),Z1171⟩,⟨Z1987,Z5585,Z1987,Z1987⟩,⟨Z2780,Z5864,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z180 72),Z3795,(R (R Z6958 u64 64) u128 128),(R u72 Z180 72)⟩,⟨Z1392,(R Z4670 u106 106),(R Z7780 u44 44),Z1392⟩,⟨Z2276,Z5658,Z2276,Z2276⟩,⟨Z2957,Z6134,Z2957,Z2957⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4354,(R Z7235 u88 88),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1530 93),Z5452,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5726 u103 103),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3086,(R (R Z6400 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z962,Z4458,(R Z7379 u44 44),Z962⟩,⟨(R Z1814 u103 103),Z5519,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),(R Z5797 u106 106),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,(R Z6825 u88 88),(R u1 Z36 1)⟩,⟨Z1210,(R Z4595 u106 106),(R Z7692 u28 28),Z1210⟩,⟨Z2044,Z5602,Z2044,Z2044⟩,⟨Z2807,Z5978,Z2807,Z2807⟩⟩,⟨⟨(R u72 Z276 72),Z3855,(R (R Z7009 u44 44) u104 104),(R u72 Z276 72)⟩,⟨Z1440,Z4695,(R Z7804 u104 104),Z1440⟩,⟨(R u109 Z2314 109),Z5676,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,Z6182,Z2990,Z2990⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4380,Z7259,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1580 93),Z5468,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z5742,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6458 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1031 84),Z4490,Z7522,(R u84 Z1031 84)⟩,⟨Z1846,Z5536,Z1846,Z1846⟩,⟨(R u84 Z2664 84),Z5816,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3463,(R Z6624 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,(R Z6849 u44 44),(R u65 Z68 65)⟩,⟨Z1316,(R (R Z4623 u103 103) u106 106),(R (R (R Z7731 u28 28) u64 64) u128 128),Z1316⟩,⟨(R Z2157 u44 44),Z5620,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2841,Z6040,Z2841,Z2841⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3882,(R (R Z7106 u64 64) u128 128),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1476 29),Z4722,(R (R Z7839 u64 64) u128 128),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),Z5693,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3016,(R (R Z6230 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4403,(R Z7309 u28 28),(R u15 (R Z750 u13 13) 15)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5486 u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2528 49),Z5760,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3232 u64 64),(R (R Z6506 u28 28) u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1091,Z4520,(R (R (R Z7577 u64 64) u88 88) u128 128),Z1091⟩,⟨(R u45 Z1873 45),(R Z5552 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),(R Z5832 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3521,(R (R Z6670 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R (R Z6877 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1354,(R Z4649 u106 106),(R Z7749 u44 44),Z1354⟩,⟨Z2220,Z5639,Z2220,Z2220⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6086,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u14 Z465 14),Z4330,Z7175,(R u14 Z465 14)⟩,⟨(R u93 Z1497 93),Z5430,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z5710 u106 106),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3043,(R (R Z6292 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z908,Z4434,Z7353,Z908⟩,⟨Z1751,Z5502,Z1751,Z1751⟩,⟨(R u49 Z2576 49),Z5777,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3325,Z6556,Z3325,Z3325⟩⟩,⟨⟨(R Z1144 u88 88),Z4540,(R (R (R Z7635 u28 28) u88 88) u104 104),(R Z1144 u88 88)⟩,⟨Z1948,(R Z5569 u106 106),Z1948,Z1948⟩,⟨Z2760,(R Z5848 u106 106),Z2760,Z2760⟩,⟨Z3563,(R (R Z6708 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z6768 u28 28),(R u65 Z23 65)⟩,⟨Z1187,Z4569,(R (R Z7663 u88 88) u104 104),Z1187⟩,⟨Z1998,(R Z5590 u103 103),Z1998,Z1998⟩,⟨Z2784,Z5868,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z221 65),Z3811,(R (R Z6975 u44 44) u88 88),(R u65 Z221 65)⟩,⟨Z1400,Z4676,(R (R Z7786 u64 64) u128 128),Z1400⟩,⟨(R (R Z2292 u76 76) u106 106),Z5662,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2964,(R Z6142 u44 44),Z2964,Z2964⟩⟩,⟨⟨(R u15 Z524 15),Z4362,(R (R Z7240 u28 28) u104 104),(R u15 Z524 15)⟩,⟨(R Z1552 u78 78),(R Z5456 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2490 49),(R Z5730 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3093,Z6414,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z971 84),Z4466,(R (R Z7387 u64 64) u128 128),(R u84 Z971 84)⟩,⟨Z1819,Z5523,Z1819,Z1819⟩,⟨Z2626,(R Z5801 u106 106),Z2626,Z2626⟩,⟨Z3433,(R (R Z6599 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,(R (R Z6831 u28 28) u104 104),(R u1 Z40 1)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4603,(R (R (R Z7704 u28 28) u64 64) u128 128),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2054 u8 8),Z5606,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2818,(R Z5998 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z289 72),Z3864,(R (R (R Z7015 u64 64) u104 104) u128 128),(R u72 Z289 72)⟩,⟨Z1446,Z4702,(R Z7808 u104 104),Z1446⟩,⟨(R u109 Z2318 109),(R (R Z5680 u103 103) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2996 u106 106),Z6194,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4384,(R Z7267 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),Z5472,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),Z5746,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3158,(R (R Z6468 u44 44) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4496,Z7533,(R (R u84 Z1038 84) u88 88)⟩,⟨Z1853,Z5540,Z1853,Z1853⟩,⟨(R u84 Z2669 84),(R (R Z5820 u103 103) u106 106),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3488,(R Z6630 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R (R Z6855 u64 64) u128 128),Z88⟩,⟨(R Z1329 u28 28),(R Z4627 u103 103),Z7736,(R Z1329 u28 28)⟩,⟨Z2161,(R Z5626 u103 103),Z2161,Z2161⟩,⟨Z2847,(R Z6054 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3886,(R (R Z7136 u64 64) u128 128),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1485 93),Z4731,(R (R Z7851 u64 64) u128 128),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5697,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3028,(R Z6246 u88 88),Z3028,Z3028⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4408,(R (R Z7331 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5490 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z5764 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3237,(R Z6526 u28 28),Z3237,Z3237⟩⟩,⟨⟨Z1105,(R Z4525 u106 106),(R (R Z7596 u64 64) u128 128),Z1105⟩,⟨(R u109 Z1917 109),Z5556,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2736,(R Z5836 u103 103),Z2736,Z2736⟩,⟨Z3533,Z6680,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,Z6901,(R u65 Z126 65)⟩,⟨Z1358,(R Z4654 u106 106),(R (R Z7758 u64 64) u128 128),Z1358⟩,⟨Z2225,Z5643,Z2225,Z2225⟩,⟨(R u49 Z2901 49),Z6094,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4338 u103 103),Z7179,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 Z1501 29),(R Z5435 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2396 45),Z5714,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3047,(R Z6358 u28 28),Z3047,Z3047⟩⟩,⟨⟨(R u84 Z923 84),(R Z4440 u103 103),Z7358,(R u84 Z923 84)⟩,⟨Z1761,Z5507,Z1761,Z1761⟩,⟨(R u49 Z2586 49),Z5782,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3331,Z6564,Z3331,Z3331⟩⟩,⟨⟨Z1148,Z4546,(R Z7643 u88 88),Z1148⟩,⟨Z1960,Z5573,Z1960,Z1960⟩,⟨Z2768,(R Z5852 u106 106),Z2768,Z2768⟩,⟨Z3570,(R Z6719 u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,Z6801,(R u65 Z27 65)⟩,⟨(R Z1195 u88 88),Z4578,(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),(R Z1195 u88 88)⟩,⟨Z2031,Z5594,Z2031,Z2031⟩,⟨Z2794,Z5872,Z2794,Z2794⟩⟩,⟨⟨Z244,Z3821,(R Z6987 u28 28),Z244⟩,⟨Z1404,Z4683,(R (R Z7796 u64 64) u128 128),Z1404⟩,⟨(R u45 Z2298 45),Z5667,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2970,Z6156,Z2970,Z2970⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4369,Z7248,(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5460,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2495 49),(R Z5734 u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3100 u128 128),Z6430,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z1017 84),Z4472,(R (R Z7396 u64 64) u128 128),(R u84 Z1017 84)⟩,⟨Z1825,Z5527,Z1825,Z1825⟩,⟨(R Z2651 u20 20),Z5806,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3451,(R Z6606 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z6839,(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),Z4610,(R (R Z7708 u28 28) u104 104),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R Z5610 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,Z6014,Z2831,Z2831⟩⟩,⟨⟨(R u15 Z314 15),Z3874,(R (R Z7026 u64 64) u128 128),(R u15 Z314 15)⟩,⟨(R u84 Z1454 84),Z4707,(R (R (R Z7817 u64 64) u104 104) u128 128),(R u84 Z1454 84)⟩,⟨(R u109 Z2322 109),(R Z5684 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3000,(R Z6202 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4390 u103 103),(R Z7272 u44 44),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5477,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2519 113),Z5750,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3183,(R Z6478 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z1042,Z4508,(R Z7546 u44 44),Z1042⟩,⟨Z1860,(R Z5544 u106 106),Z1860,Z1860⟩,⟨(R u84 Z2673 84),(R Z5824 u103 103),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3495,(R Z6644 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R Z6859 u104 104),(R u1 Z92 1)⟩,⟨Z1337,(R Z4636 u103 103),(R (R Z7741 u44 44) u104 104),Z1337⟩,⟨Z2209,(R Z5631 u103 103),Z2209,Z2209⟩,⟨Z2856,Z6066,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z421 1),Z4316,(R (R Z7144 u64 64) u128 128),(R u1 Z421 1)⟩,⟨(R u93 Z1489 93),Z5421,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z5701,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3032,Z6260,Z3032,Z3032⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4418,(R (R (R Z7342 u64 64) u88 88) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5494,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z5768 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3260 u128 128),(R Z6538 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1114,Z4530,(R Z7608 u104 104),Z1114⟩,⟨Z1934,(R Z5561 u103 103),Z1934,Z1934⟩,⟨Z2748,(R Z5840 u106 106),Z2748,Z2748⟩,⟨Z3542,Z6692,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R Z6909 u104 104),(R u65 Z130 65)⟩,⟨Z1380,(R Z4660 u106 106),(R (R Z7769 u44 44) u104 104),Z1380⟩,⟨Z2236,Z5647,Z2236,Z2236⟩,⟨(R u113 Z2928 113),Z6102,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4344 u106 106),(R (R Z7187 u64 64) u128 128),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1505 29),Z5439,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R Z5718 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3051,(R Z6374 u44 44),Z3051,Z3051⟩⟩,⟨⟨Z927,Z4446,(R (R Z7369 u64 64) u128 128),Z927⟩,⟨Z1770,Z5511,Z1770,Z1770⟩,⟨(R u49 Z2590 49),(R (R Z5789 u103 103) u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3339,(R Z6570 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z1155,Z4551,(R Z7647 u88 88),Z1155⟩,⟨(R Z1971 u104 104),Z5577,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2772,Z5856,Z2772,Z2772⟩,⟨Z3578,Z6726,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,Z6755,(R u1 Z8 1)⟩,⟨Z1165,(R Z4559 u103 103),(R Z7654 u88 88),Z1165⟩,⟨(R Z1976 u104 104),Z5582,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2777,Z5861,Z2777,Z2777⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3774,(R Z6948 u28 28),(R (R Z164 u8 8) u20 20)⟩,⟨Z1388,(R Z4667 u106 106),(R Z7774 u104 104),Z1388⟩,⟨Z2241,(R Z5655 u103 103),Z2241,Z2241⟩,⟨Z2947,(R Z6126 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4350,(R (R Z7227 u28 28) u88 88),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5448,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5723,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6390,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z957 u20 20),Z4451,(R Z7374 u104 104),(R Z957 u20 20)⟩,⟨Z1800,Z5516,Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R Z5794 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3357,Z6582,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R (R Z6817 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1200,(R Z4590 u103 103),(R Z7688 u28 28),Z1200⟩,⟨Z2038,Z5599,Z2038,Z2038⟩,⟨Z2802,Z5954,Z2802,Z2802⟩⟩,⟨⟨(R u14 Z265 14),Z3848,Z7003,(R u14 Z265 14)⟩,⟨Z1410,Z4691,(R (R Z7801 u44 44) u104 104),Z1410⟩,⟨(R u45 Z2306 45),(R Z5673 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2983,Z6171,Z2983,Z2983⟩⟩,⟨⟨(R Z564 u79 79),Z4376,(R (R Z7256 u64 64) u128 128),(R Z564 u79 79)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5465 u103 103),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2508 113),Z5739,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6448 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4484 u103 103),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u84 Z1025 84)⟩,⟨Z1837,Z5532,Z1837,Z1837⟩,⟨Z2660,Z5811,Z2660,Z2660⟩,⟨Z3458,(R Z6618 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,Z6845,(R u65 Z65 65)⟩,⟨(R u93 Z1299 93),Z4618,(R Z7723 u28 28),(R u93 Z1299 93)⟩,⟨(R Z2133 u106 106),(R Z5617 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2838 u103 103),Z6034,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z323 u8 8),Z3879,(R (R Z7067 u64 64) u128 128),(R Z323 u8 8)⟩,⟨(R u29 Z1472 29),Z4714,(R (R (R Z7829 u44 44) u64 64) u128 128),(R u29 Z1472 29)⟩,⟨Z2329,(R Z5689 u106 106),Z2329,Z2329⟩,⟨Z3006,Z6222,Z3006,Z3006⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4398,(R (R Z7282 u64 64) u128 128),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5483 u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z5756,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3208 u128 128),(R Z6494 u28 28),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),Z4516,(R (R Z7560 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨(R Z1869 u104 104),Z5549,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2708 113),(R Z5829 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3505,Z6658,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,Z6869,(R u1 Z103 1)⟩,⟨Z1348,(R Z4644 u103 103),(R Z7746 u104 104),Z1348⟩,⟨Z2217,(R Z5636 u106 106),Z2217,Z2217⟩,⟨(R (R Z2887 u104 104) u128 128),Z6078,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z455,Z4327,(R (R Z7166 u64 64) u128 128),Z455⟩,⟨(R u93 Z1494 93),Z5427,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z5707,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3038,Z6286,Z3038,Z3038⟩⟩,⟨⟨(R Z904 u20 20),Z4428,(R Z7347 u28 28),(R Z904 u20 20)⟩,⟨Z1736,Z5499,Z1736,Z1736⟩,⟨(R u113 Z2557 113),(R Z5773 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3319,Z6550,Z3319,Z3319⟩⟩,⟨⟨Z1141,Z4536,(R (R Z7622 u64 64) u128 128),Z1141⟩,⟨Z1943,(R Z5566 u106 106),Z1943,Z1943⟩,⟨Z2754,(R Z5845 u106 106),Z2754,Z2754⟩,⟨Z3551,Z6702,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z6762,(R u65 Z20 65)⟩,⟨Z1172,(R Z4564 u106 106),(R (R (R Z7660 u44 44) u88 88) u104 104),Z1172⟩,⟨Z1990,Z5586,Z1990,Z1990⟩,⟨Z2781,Z5865,Z2781,Z2781⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3799,(R (R Z6971 u28 28) u88 88),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1393,(R Z4671 u106 106),(R (R (R Z7781 u44 44) u64 64) u128 128),Z1393⟩,⟨Z2285,Z5659,Z2285,Z2285⟩,⟨Z2958,Z6136,Z2958,Z2958⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4356,(R (R (R Z7237 u64 64) u88 88) u128 128),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1531 93),Z5453,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2468 80),(R Z5727 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3087,(R Z6402 u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u84 Z967 84),Z4462,(R Z7381 u44 44),(R u84 Z967 84)⟩,⟨Z1815,Z5520,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R Z5798 u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3375,Z6594,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,(R (R (R Z6828 u64 64) u88 88) u128 128),(R u1 Z37 1)⟩,⟨Z1216,(R Z4596 u106 106),(R Z7695 u28 28),Z1216⟩,⟨Z2047,Z5603,Z2047,Z2047⟩,⟨Z2810,(R Z5982 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u72 Z277 72),Z3857,(R Z7011 u104 104),(R u72 Z277 72)⟩,⟨(R u84 Z1441 84),Z4696,(R Z7805 u104 104),(R u84 Z1441 84)⟩,⟨(R u109 Z2315 109),Z5677,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2993 u106 106),(R Z6186 u88 88),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4381,(R (R Z7264 u64 64) u128 128),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1581 93),Z5469,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z5743,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6460 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z1035 84),Z4493,(R Z7524 u44 44),(R u84 Z1035 84)⟩,⟨Z1847,Z5537,Z1847,Z1847⟩,⟨Z2665,(R (R Z5817 u103 103) u106 106),Z2665,Z2665⟩,⟨Z3464,(R (R (R Z6626 u64 64) u104 104) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3704,Z6850,(R u65 Z69 65)⟩,⟨Z1317,(R (R Z4624 u103 103) u106 106),(R Z7733 u104 104),Z1317⟩,⟨(R Z2158 u44 44),Z5621,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2843,Z6046,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z380 72),Z3883,(R (R Z7110 u88 88) u104 104),(R u72 Z380 72)⟩,⟨(R u29 Z1477 29),Z4724,(R (R Z7842 u64 64) u128 128),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5694,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3018,(R (R Z6232 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4404,(R (R Z7319 u64 64) u128 128),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5487 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z5761 u103 103) u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3233 u64 64),(R Z6510 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1095,(R Z4522 u103 103),(R Z7578 u28 28),Z1095⟩,⟨(R u45 Z1879 45),Z5553,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2720 113),(R Z5833 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3527,(R (R Z6672 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R (R Z6880 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1355,(R Z4650 u106 106),(R (R (R Z7753 u44 44) u64 64) u128 128),Z1355⟩,⟨Z2222,Z5640,Z2222,Z2222⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6088,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u14 Z466 14),Z4332,(R Z7176 u88 88),(R u14 Z466 14)⟩,⟨(R u93 Z1498 93),Z5431,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2393 45),Z5711,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3044,Z6350,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z920 84),Z4436,(R Z7354 u104 104),(R u84 Z920 84)⟩,⟨Z1754,Z5503,Z1754,Z1754⟩,⟨(R u49 Z2577 49),Z5778,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3326,Z6558,Z3326,Z3326⟩⟩,⟨⟨(R Z1145 u88 88),Z4541,(R (R (R Z7636 u28 28) u44 44) u88 88),(R Z1145 u88 88)⟩,⟨Z1949,(R Z5570 u106 106),Z1949,Z1949⟩,⟨Z2762,(R Z5849 u106 106),Z2762,Z2762⟩,⟨Z3564,(R (R Z6710 u64 64) u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z6770,(R u65 Z24 65)⟩,⟨Z1190,Z4572,(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),Z1190⟩,⟨Z1999,(R Z5591 u106 106),Z1999,Z1999⟩,⟨Z2785,Z5869,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R (R (R Z6981 u64 64) u88 88) u128 128),(R u65 Z227 65)⟩,⟨Z1401,Z4678,(R (R Z7790 u64 64) u128 128),Z1401⟩,⟨(R Z2293 u76 76),(R Z5664 u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2965,Z6146,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4364,(R (R Z7241 u28 28) u44 44),(R u15 Z531 15)⟩,⟨Z1553,(R Z5457 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2491 49),(R Z5731 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3094,(R Z6418 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z979,Z4468,(R (R Z7391 u64 64) u128 128),Z979⟩,⟨Z1821,(R Z5524 u103 103),Z1821,Z1821⟩,⟨Z2628,Z5802,Z2628,Z2628⟩,⟨Z3434,(R (R Z6600 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R Z6833 u28 28),(R u1 Z41 1)⟩,⟨Z1254,Z4604,(R (R (R Z7705 u28 28) u44 44) u104 104),Z1254⟩,⟨(R Z2055 u8 8),Z5607,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2820,Z6006,Z2820,Z2820⟩⟩,⟨⟨Z292,Z3866,(R Z7016 u44 44),Z292⟩,⟨(R u84 Z1448 84),Z4703,(R (R (R Z7811 u64 64) u104 104) u128 128),(R u84 Z1448 84)⟩,⟨(R u109 Z2319 109),(R Z5681 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2997 u106 106),Z6196,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4386,(R Z7269 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),(R Z5473 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),Z5747,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3180 u64 64),(R Z6470 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z1039 84),Z4502,Z7534,(R u84 Z1039 84)⟩,⟨Z1854,Z5541,Z1854,Z1854⟩,⟨(R u84 Z2670 84),(R (R Z5821 u103 103) u106 106),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3489,(R Z6636 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R (R Z6856 u44 44) u104 104),(R u1 Z89 1)⟩,⟨(R Z1330 u28 28),(R Z4628 u103 103),Z7738,(R Z1330 u28 28)⟩,⟨(R Z2162 u44 44),(R Z5627 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2850,(R Z6056 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3927,(R Z7137 u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1486 93),Z4732,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z5698,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3029,Z6254,Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4410,(R (R Z7332 u28 28) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5491 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z5765 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3255,(R (R (R Z6532 u28 28) u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z1107,(R Z4526 u106 106),(R Z7597 u104 104),Z1107⟩,⟨(R Z1920 u103 103),Z5557,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2742,(R Z5837 u103 103),Z2742,Z2742⟩,⟨Z3536,(R (R Z6686 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,Z6903,(R u65 Z127 65)⟩,⟨Z1359,(R Z4655 u106 106),(R (R Z7762 u64 64) u128 128),Z1359⟩,⟨Z2230,Z5644,Z2230,Z2230⟩,⟨(R u49 Z2907 49),Z6096,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4340 u103 103),(R Z7180 u104 104),(R u12 Z475 12)⟩,⟨(R u29 Z1502 29),(R Z5436 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z5715,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3048,Z6362,Z3048,Z3048⟩⟩,⟨⟨(R u84 Z924 84),(R Z4442 u106 106),(R (R Z7361 u64 64) u128 128),(R u84 Z924 84)⟩,⟨(R Z1762 u106 106),Z5508,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2587 49),Z5784,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3333,(R (R Z6566 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z1149,Z4547,(R (R Z7644 u88 88) u104 104),Z1149⟩,⟨Z1967,Z5574,Z1967,Z1967⟩,⟨Z2769,Z5853,Z2769,Z2769⟩,⟨Z3572,(R Z6723 u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R (R Z6805 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1196 u88 88),Z4580,(R (R (R Z7677 u64 64) u88 88) u128 128),(R Z1196 u88 88)⟩,⟨Z2032,Z5595,Z2032,Z2032⟩,⟨Z2795,Z5899,Z2795,Z2795⟩⟩,⟨⟨Z247,Z3823,(R Z6994 u44 44),Z247⟩,⟨Z1406,Z4684,(R (R Z7797 u44 44) u104 104),Z1406⟩,⟨(R u45 Z2299 45),Z5668,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2972,Z6162,Z2972,Z2972⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4370,(R Z7249 u104 104),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1557 29),Z5461,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),(R Z5735 u106 106),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3101 u128 128),Z6434,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u84 Z1018 84),Z4476,(R (R Z7397 u64 64) u128 128),(R u84 Z1018 84)⟩,⟨Z1828,Z5528,Z1828,Z1828⟩,⟨(R Z2652 u20 20),Z5807,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3452,(R Z6610 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R Z6840 u104 104),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),Z4612,(R (R Z7709 u28 28) u104 104),(R u93 Z1286 93)⟩,⟨Z2107,Z5612,Z2107,Z2107⟩,⟨(R Z2834 u103 103),(R (R Z6026 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u15 Z315 15),Z3875,(R (R Z7030 u64 64) u128 128),(R u15 Z315 15)⟩,⟨(R u84 Z1457 84),Z4708,(R Z7819 u44 44),(R u84 Z1457 84)⟩,⟨(R u109 Z2324 109),(R Z5685 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3002,(R Z6206 u44 44),Z3002,Z3002⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4392 u103 103),(R Z7275 u44 44),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5478,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2521 113),Z5751,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3202,(R Z6480 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u29 Z1044 29),Z4510,(R Z7547 u44 44),(R u29 Z1044 29)⟩,⟨Z1864,Z5545,Z1864,Z1864⟩,⟨(R u84 Z2674 84),(R Z5825 u103 103),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3496,(R (R (R Z6651 u44 44) u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R Z6860 u104 104),(R u1 Z99 1)⟩,⟨Z1342,(R Z4638 u103 103),(R Z7742 u104 104),Z1342⟩,⟨(R Z2211 u44 44),(R Z5632 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2859,Z6068,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z4317,(R Z7146 u104 104),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z5422,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z5702,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3033,(R Z6262 u104 104),Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4420,(R Z7343 u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z5495,Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R Z5769 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3261 u128 128),(R Z6540 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1117,Z4531,(R (R (R Z7611 u64 64) u104 104) u128 128),Z1117⟩,⟨Z1936,(R Z5562 u103 103),Z1936,Z1936⟩,⟨Z2749,(R Z5841 u106 106),Z2749,Z2749⟩,⟨Z3545,Z6694,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z139,Z3767,(R Z6910 u44 44),Z139⟩,⟨(R Z1381 u28 28),(R Z4661 u106 106),(R Z7770 u104 104),(R Z1381 u28 28)⟩,⟨Z2237,Z5648,Z2237,Z2237⟩,⟨(R u113 Z2933 113),Z6106,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4345,(R Z7208 u44 44),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5441,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2420 109),Z5719,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3052,Z6378,Z3052,Z3052⟩⟩,⟨⟨Z928,Z4447,(R (R Z7370 u44 44) u104 104),Z928⟩,⟨Z1788,Z5512,Z1788,Z1788⟩,⟨(R u49 Z2591 49),(R Z5790 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3341,(R Z6572 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z1158,Z4552,(R Z7648 u88 88),Z1158⟩,⟨(R Z1972 u104 104),Z5578,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2773,Z5857,Z2773,Z2773⟩,⟨Z3589,(R (R Z6747 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R Z6756 u104 104),(R u1 Z11 1)⟩,⟨Z1167,(R Z4560 u103 103),(R Z7655 u88 88),Z1167⟩,⟨Z1983,Z5583,Z1983,Z1983⟩,⟨Z2778,Z5862,Z2778,Z2778⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3793,Z6950,(R u84 (R u72 Z173 72) 84)⟩,⟨Z1390,(R Z4668 u106 106),(R (R (R Z7775 u64 64) u104 104) u128 128),Z1390⟩,⟨Z2273,(R Z5656 u106 106),Z2273,Z2273⟩,⟨Z2949,Z6130,Z2949,Z2949⟩⟩,⟨⟨Z512,Z4351,(R (R Z7230 u88 88) u104 104),Z512⟩,⟨(R u93 Z1527 93),Z5449,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5724,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3080,Z6394,Z3080,Z3080⟩⟩,⟨⟨(R Z959 u20 20),Z4452,(R (R (R Z7376 u64 64) u104 104) u128 128),(R Z959 u20 20)⟩,⟨(R Z1812 u103 103),Z5517,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),(R Z5795 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3359,Z6586,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R (R Z6821 u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z1203,(R Z4592 u103 103),(R (R Z7689 u28 28) u104 104),Z1203⟩,⟨Z2041,(R Z5600 u103 103),Z2041,Z2041⟩,⟨Z2804,Z5962,Z2804,Z2804⟩⟩,⟨⟨(R u14 Z267 14),Z3849,Z7004,(R u14 Z267 14)⟩,⟨Z1411,Z4692,(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),Z1411⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5674,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2985,Z6178,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z567 12),Z4378,(R Z7257 u104 104),(R u12 Z567 12)⟩,⟨(R u29 Z1568 29),(R Z5466 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),Z5740,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6454 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4486 u106 106),(R Z7517 u28 28),(R u84 Z1029 84)⟩,⟨(R Z1839 u44 44),(R Z5534 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u84 Z2661 84),Z5813,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3460,(R Z6620 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R (R Z6847 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1304,Z4620,(R (R (R Z7726 u28 28) u64 64) u128 128),Z1304⟩,⟨Z2144,(R Z5618 u106 106),Z2144,Z2144⟩,⟨(R Z2839 u103 103),Z6035,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z329 72),Z3880,Z7082,(R u72 Z329 72)⟩,⟨(R u29 Z1473 29),Z4716,(R (R (R Z7831 u44 44) u64 64) u128 128),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R Z5691 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3009,Z6226,Z3009,Z3009⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4399,(R (R Z7286 u64 64) u128 128),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u80 Z1638 80),(R Z5484 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2526 49),Z5757,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3209,(R Z6498 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R u93 Z1082 93),Z4518,(R (R Z7563 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨(R Z1870 u104 104),Z5550,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2713 113),(R Z5830 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3506,Z6662,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,(R (R Z6873 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1349,(R Z4647 u103 103),(R (R (R Z7747 u64 64) u104 104) u128 128),Z1349⟩,⟨Z2218,(R Z5637 u106 106),Z2218,Z2218⟩,⟨(R (R Z2888 u88 88) u128 128),Z6082,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z459,Z4328,(R (R Z7169 u64 64) u128 128),Z459⟩,⟨(R u93 Z1495 93),Z5428,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),Z5708,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3041,Z6288,Z3041,Z3041⟩⟩,⟨⟨(R Z906 u20 20),Z4430,(R Z7351 u28 28),(R Z906 u20 20)⟩,⟨Z1737,Z5500,Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z5774,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3320,Z6552,Z3320,Z3320⟩⟩,⟨⟨(R Z1142 u88 88),Z4538,(R (R Z7626 u64 64) u128 128),(R Z1142 u88 88)⟩,⟨Z1945,(R Z5567 u106 106),Z1945,Z1945⟩,⟨Z2757,(R Z5846 u106 106),Z2757,Z2757⟩,⟨Z3559,Z6704,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R (R Z6763 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1173,Z4566,(R (R Z7661 u88 88) u104 104),Z1173⟩,⟨Z1993,Z5587,Z1993,Z1993⟩,⟨Z2782,Z5866,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R Z6973 u88 88),(R u1 Z195 1)⟩,⟨Z1394,(R Z4672 u106 106),Z7782,Z1394⟩,⟨(R (R Z2290 u76 76) u106 106),Z5660,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2959,(R Z6138 u104 104),Z2959,Z2959⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4358,(R Z7238 u28 28),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1533 93),Z5454,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2474 80),(R Z5728 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3088,(R Z6406 u28 28),Z3088,Z3088⟩⟩,⟨⟨(R u84 Z968 84),Z4463,(R (R (R Z7382 u44 44) u64 64) u128 128),(R u84 Z968 84)⟩,⟨(R Z1817 u103 103),Z5521,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),(R Z5799 u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3385,Z6596,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R Z6829 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4600,(R (R (R Z7696 u28 28) u64 64) u128 128),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z2052 u8 8),Z5604,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2815,Z5990,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z285 72),Z3860,(R Z7012 u104 104),(R u72 Z285 72)⟩,⟨Z1443,Z4699,(R Z7806 u104 104),Z1443⟩,⟨(R u109 Z2316 109),Z5678,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2994,(R Z6187 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4382,(R (R Z7265 u44 44) u104 104),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1583 93),Z5470,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),Z5744,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6462 u88 88) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4494,Z7525,(R (R u84 Z1036 84) u88 88)⟩,⟨Z1848,Z5538,Z1848,Z1848⟩,⟨Z2666,(R (R Z5818 u103 103) u106 106),Z2666,Z2666⟩,⟨Z3465,(R (R (R Z6627 u64 64) u104 104) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,Z6851,(R u65 Z70 65)⟩,⟨Z1327,(R Z4625 u103 103),(R Z7734 u44 44),Z1327⟩,⟨(R Z2159 u44 44),Z5624,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2844,Z6048,Z2844,Z2844⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3884,(R (R (R Z7117 u64 64) u88 88) u128 128),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4726,(R (R Z7845 u64 64) u128 128),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2334 45),Z5695,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3023,Z6238,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4405,Z7323,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5488 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5762 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3234 u64 64),(R Z6514 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1096,(R Z4523 u103 103),(R (R Z7580 u28 28) u104 104),Z1096⟩,⟨(R u109 Z1905 109),Z5554,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R Z5834 u103 103),Z2731,Z2731⟩,⟨Z3528,Z6674,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R (R Z6882 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1356,(R Z4651 u106 106),Z7754,Z1356⟩,⟨Z2223,Z5641,Z2223,Z2223⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6090,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4334,(R Z7177 u28 28),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1499 93),Z5433,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z5712,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3045,(R Z6354 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z921 84),(R Z4437 u103 103),Z7356,(R u84 Z921 84)⟩,⟨(R Z1759 u106 106),Z5504,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2578 49),Z5780,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3327,Z6560,Z3327,Z3327⟩⟩,⟨⟨Z1146,Z4542,(R (R Z7638 u28 28) u88 88),Z1146⟩,⟨Z1956,(R Z5571 u106 106),Z1956,Z1956⟩,⟨Z2763,(R Z5850 u106 106),Z2763,Z2763⟩,⟨Z3566,(R (R Z6712 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z6774,(R u65 Z25 65)⟩,⟨Z1191,Z4574,(R (R Z7667 u44 44) u88 88),Z1191⟩,⟨Z2001,Z5592,Z2001,Z2001⟩,⟨Z2786,Z5870,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R Z6982 u28 28),(R u65 Z232 65)⟩,⟨Z1402,Z4680,(R (R Z7793 u64 64) u128 128),Z1402⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5665 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2968,Z6150,Z2968,Z2968⟩⟩,⟨⟨Z554,Z4366,(R Z7244 u28 28),Z554⟩,⟨(R u29 Z1554 29),Z5458,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),(R Z5732 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3098,(R Z6422 u44 44),Z3098,Z3098⟩⟩,⟨⟨Z980,Z4470,Z7392,Z980⟩,⟨Z1822,(R Z5525 u106 106),Z1822,Z1822⟩,⟨Z2645,Z5803,Z2645,Z2645⟩,⟨Z3436,(R (R Z6602 u44 44) u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R Z6834 u28 28),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),Z4606,(R (R Z7706 u28 28) u104 104),(R u29 Z1255 29)⟩,⟨(R Z2056 u8 8),Z5608,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2822,Z6010,Z2822,Z2822⟩⟩,⟨⟨(R Z298 u78 78),Z3868,(R Z7017 u44 44),(R Z298 u78 78)⟩,⟨(R u84 Z1450 84),Z4704,(R (R (R Z7814 u64 64) u104 104) u128 128),(R u84 Z1450 84)⟩,⟨(R u109 Z2320 109),(R Z5682 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2998 u106 106),Z6198,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4388,(R Z7270 u104 104),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1604 u79 79),(R Z5474 u106 106),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2517 113),Z5748,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3181 u64 64),(R Z6474 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z4506,(R (R Z7538 u64 64) u128 128),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1858,Z5542,Z1858,Z1858⟩,⟨Z2671,(R (R Z5822 u103 103) u106 106),Z2671,Z2671⟩,⟨Z3491,(R Z6638 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R Z6857 u104 104),(R u1 Z90 1)⟩,⟨(R Z1333 u28 28),(R Z4631 u103 103),Z7739,(R Z1333 u28 28)⟩,⟨Z2189,(R Z5628 u103 103),Z2189,Z2189⟩,⟨Z2852,(R Z6058 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),Z3963,(R Z7138 u44 44),(R u1 Z408 1)⟩,⟨(R u93 Z1487 93),Z5418,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5699,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3030,Z6256,Z3030,Z3030⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4414,(R (R Z7335 u88 88) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5492 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z5766 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3258 u128 128),Z6534,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1108,(R Z4527 u106 106),(R Z7598 u44 44),Z1108⟩,⟨Z1924,Z5558,Z1924,Z1924⟩,⟨Z2743,(R Z5838 u106 106),Z2743,Z2743⟩,⟨Z3538,(R (R Z6688 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R Z6905 u88 88),(R u65 Z128 65)⟩,⟨Z1360,(R Z4656 u106 106),(R (R Z7765 u64 64) u128 128),Z1360⟩,⟨Z2233,Z5645,Z2233,Z2233⟩,⟨(R u113 Z2921 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4342 u106 106),(R Z7181 u44 44),(R u14 Z476 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5437,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5716,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3049,Z6366,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z925 84),(R Z4443 u106 106),(R Z7362 u104 104),(R u84 Z925 84)⟩,⟨(R Z1763 u106 106),Z5509,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2588 49),Z5785,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3335,(R (R Z6567 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z1151,Z4548,(R (R Z7645 u44 44) u88 88),Z1151⟩,⟨Z1968,Z5575,Z1968,Z1968⟩,⟨Z2770,Z5854,Z2770,Z2770⟩,⟨Z3574,(R Z6724 u44 44),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,Z6809,(R u65 Z29 65)⟩,⟨(R Z1197 u88 88),Z4584,(R (R (R Z7681 u64 64) u88 88) u128 128),(R Z1197 u88 88)⟩,⟨Z2033,Z5596,Z2033,Z2033⟩,⟨Z2796,(R Z5907 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u14 Z255 14),Z3829,Z6995,(R u14 Z255 14)⟩,⟨Z1407,Z4686,(R (R Z7798 u44 44) u104 104),Z1407⟩,⟨(R u45 Z2300 45),Z5670,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2973,Z6164,Z2973,Z2973⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4372,(R Z7250 u44 44),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1564 29),Z5462,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R Z5736 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3103 u128 128),Z6438,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u84 Z1019 84),Z4478,(R (R Z7501 u28 28) u88 88),(R u84 Z1019 84)⟩,⟨Z1830,Z5529,Z1830,Z1830⟩,⟨(R Z2653 u20 20),Z5808,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3454,(R Z6612 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R Z6841 u44 44),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),Z4614,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5613,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,(R (R Z6028 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u15 Z317 15),Z3876,Z7037,(R u15 Z317 15)⟩,⟨(R Z1462 u76 76),Z4709,(R Z7821 u44 44),(R Z1462 u76 76)⟩,⟨(R u109 Z2325 109),(R Z5686 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3003,Z6210,Z3003,Z3003⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4394 u106 106),(R (R (R Z7277 u44 44) u64 64) u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5480,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2522,Z5752,Z2522,Z2522⟩,⟨(R Z3205 u128 128),(R Z6486 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1065,Z4512,(R (R (R Z7551 u44 44) u64 64) u128 128),Z1065⟩,⟨(R Z1865 u104 104),Z5546,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2675,(R Z5826 u103 103),Z2675,Z2675⟩,⟨Z3498,(R (R (R Z6652 u44 44) u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R (R (R Z6862 u64 64) u104 104) u128 128),(R u1 Z100 1)⟩,⟨Z1343,(R Z4640 u103 103),(R Z7743 u104 104),Z1343⟩,⟨(R Z2212 u44 44),(R Z5633 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2861 u64 64),(R Z6070 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R Z7148 u104 104),(R u65 Z441 65)⟩,⟨(R u93 Z1491 93),(R Z5423 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z5703,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3034,Z6270,Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4422,(R Z7344 u28 28),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,Z5496,Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R Z5770 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3263,(R Z6542 u44 44),Z3263,Z3263⟩⟩,⟨⟨Z1119,Z4532,(R Z7612 u44 44),Z1119⟩,⟨Z1937,(R Z5563 u103 103),Z1937,Z1937⟩,⟨Z2750,(R Z5842 u106 106),Z2750,Z2750⟩,⟨Z3546,Z6696,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3769,(R (R Z6916 u64 64) u128 128),Z141⟩,⟨(R Z1383 u28 28),(R Z4662 u106 106),(R Z7771 u104 104),(R Z1383 u28 28)⟩,⟨Z2238,Z5649,Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z6114,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4346,(R (R Z7214 u64 64) u128 128),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1507 29),Z5442,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z5720,Z2435,Z2435⟩,⟨Z3054,Z6382,Z3054,Z3054⟩⟩,⟨⟨Z934,Z4448,(R Z7371 u104 104),Z934⟩,⟨Z1789,(R Z5513 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z5791 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3351,(R Z6574 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z1160,Z4553,(R (R (R Z7651 u64 64) u88 88) u128 128),Z1160⟩,⟨(R Z1973 u104 104),Z5579,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2774,Z5858,Z2774,Z2774⟩,⟨Z3591,Z6748,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38643 ok38643)
