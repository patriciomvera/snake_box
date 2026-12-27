import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s29169 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 7084333434206809341976) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047669792) (lf 15570108443) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852564517) (lf 9003056044246666379320) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370119) (lf 963853888912908312) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218149) (lf 783713204902936606) (lf 15906218149) (lf 15906218149)) (node (lf 114912455598217) (lf 134149546344456) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040902830) (lf 1153055660864077932) (lf 16040902830) (lf 16040902830))) (node (node (lf 117110136283283) (lf 95667712540696) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 8265096203806836424750) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 135249863294996) (lf 1728595) (lf 1728595)) (lf 17248813248)) (node (node (lf 101165338640532) (lf 11677958190) (lf 101165338640532) (lf 101165338640532)) (node (lf 516157) (lf 1130531059885998102) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 9002758795676143108132) (lf 1826971) (lf 1826971)) (lf 3522875))) (node (node (node (lf 1089541) (lf 10603749406) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 6346391615862070296604) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 138004683128940) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 15973515332) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 864777994370547742) (lf 13624500363) (lf 13624500363)) (node (lf 16040452267) (lf 6641602578033813061672) (lf 16040452267) (lf 16040452267)) (node (lf 59928551710789) (lf 107761535320076) (lf 59928551710789) (lf 59928551710789)) (lf 8389566549)) (node (node (lf 7822230220957885309060) (lf 105563585773596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802505339063) (lf 1008905280899776564) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726246480931749908) (lf 9076734915458884042774) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3293449)) (node (node (lf 121506572181645) (lf 109964048269376) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056383) (lf 17181138976) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 15973253156) (lf 6241755165) (lf 6241755165)) (lf 3490125))) (node (node (node (lf 11074117765) (lf 12885426211) (lf 11074117765) (lf 11074117765)) (node (lf 15637749925) (lf 774704906136551452) (lf 15637749925) (lf 15637749925)) (node (lf 8412670170696942895236) (lf 6789140484234552836104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047028777) (lf 9076843028238220197958) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891447050372) (lf 954862087988478004) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 7527172394363048755240) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 107761669537806) (lf 130306960629957) (lf 130306960629957)) (lf 7986667575)) (node (node (lf 100615985488019) (lf 117658348077086) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 954875279510765644) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426781003847) (lf 1062950674377408544) (lf 65426781003847) (lf 65426781003847)) (lf 3408159)) (node (node (lf 18144022470681) (lf 123159530176596) (lf 18144022470681) (lf 18144022470681)) (node (lf 8389107757) (lf 891803996086911014) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323032608) (lf 108862791794726) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3473755))) (node (node (node (lf 10134560903) (lf 15033172003) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 6715371534432717832222) (lf 15771984011) (lf 15771984011)) (node (lf 40136939708425) (lf 8560117987306438590472) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501005) (lf 134155988795496) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161191059) (lf 918844288233209928) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 7527172396562072010796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 183623408467982) (lf 9932374036) (lf 183623408467982) (lf 183623408467982)) (lf 206715971502136)) (node (node (lf 31337759301653) (lf 100067101294636) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825541145) (lf 1130531059214909452) (lf 3825541145) (lf 3825541145)) (node (lf 1108003719927611542) (lf 1949728) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3457325)) (node (node (lf 1466531) (lf 7526983234382605828120) (lf 1466531) (lf 1466531)) (node (lf 516151) (lf 1130537659237564472) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 7305793459875714990136) (lf 1925351) (lf 1925351)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 7084369463003828371480) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559295) (lf 16846258284) (lf 17248559295) (lf 17248559295)) (node (lf 15638241477) (lf 1108016362565845048) (lf 15638241477) (lf 15638241477))) (node (node (lf 756688309476966532) (lf 900827138327379996) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739076749) (lf 810734802667208734) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 1071984263790657544) (lf 936859236700815496) (lf 936859236700815496)) (lf 24696946768)) (node (node (lf 99516071190661) (lf 109961363914776) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 819754096549871668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 1153051256911921172) (lf 16309215443) (lf 16309215443)) (lf 3195139)) (node (node (lf 253979) (lf 112162266251316) (lf 253979) (lf 253979)) (node (lf 516147) (lf 91269867290656) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 8707691955289546227748) (lf 2056395) (lf 2056395)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 11543085091) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 7379409283991684235292) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 140754334695542) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 8707908145663846449220) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 86869740642334) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 8264916056523206393896) (lf 16040583343) (lf 16040583343)) (node (lf 59928551661581) (lf 8560226075896518934540) (lf 59928551661581) (lf 59928551661581)) (lf 68727329169461)) (node (node (lf 47832447000599) (lf 117658213859356) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 7896107283534492270646) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319253) (lf 17181098006) (lf 134704470319253) (lf 134704470319253)) (lf 3244303)) (node (node (lf 990895282651873420) (lf 123158187999296) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056363) (lf 1130504672546062372) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 8707908128071660404772) (lf 15101304989) (lf 15101304989)) (lf 3490127))) (node (node (node (lf 13221798021) (lf 13423108168) (lf 13221798021) (lf 13221798021)) (node (lf 15637881001) (lf 7822230220953321111580) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 1071946880394756104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542600) (lf 1153056757825585222) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3154370575) (lf 864791188510081078) (lf 3154370575) (lf 3154370575)) (node (lf 12282388627) (lf 954855488301465640) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 1071971070053580814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 135805928259766)) (node (node (lf 118208171532423) (lf 95668786282536) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543159) (lf 747682759421771784) (lf 4362543159) (lf 4362543159)) (node (lf 1540295949585891350) (lf 936856480001851424) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3244321)) (node (node (lf 53328528793625) (lf 15033401440) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953559197) (lf 1044926383417786406) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 127554489745446) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 1335420) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 6641602572536254922782) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 8707745983091911983112) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 134156257230956) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 963882481382768716) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 7822338316140471222316) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 91269397528596) (lf 6510223433) (lf 6510223433)) (lf 1711436585663037500)) (node (node (lf 18143619751945) (lf 116559775957036) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107974297) (lf 1044920335231418382) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 130857453813792) (lf 761931) (lf 761931)) (lf 3506479)) (node (node (lf 88255274414894044026257412) (lf 711652312329994264) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 1044942876092203076) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1153030368606601272) (lf 1990891) (lf 1990891)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 116561319460899) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447522) (lf 8265006119719660945432) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17248559289) (lf 16846340214) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 108864805060676) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812294652502150) (lf 954870333855924252) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11142112669538808283150) (lf 7527136360068471586846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663051) (lf 1108016359344619528) (lf 1663051) (lf 1663051)) (lf 16443662547)) (node (node (lf 117108525670533) (lf 123155503644696) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772796967) (lf 864790092823658548) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 101165136543766) (lf 64327135158341) (lf 64327135158341)) (lf 3416479)) (node (node (lf 1269899) (lf 12080611380) (lf 1269899) (lf 1269899)) (node (lf 11584834534455200006170) (lf 138001997414432) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321749) (lf 7305793448880598712356) (lf 6510321749) (lf 6510321749)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 11678277678) (lf 2483200005) (lf 2483200005)) (node (lf 11342766245) (lf 6641584557038233780252) (lf 11342766245) (lf 11342766245)) (node (lf 125907840344261) (lf 1153003977105915912) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 8707800060372300988486) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 918841537910636588) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953444525) (lf 7084360464600666636328) (lf 12953444525) (lf 12953444525)) (node (lf 114912724082885) (lf 17181016076) (lf 114912724082885) (lf 114912724082885)) (lf 134706416615604)) (node (node (lf 100615582834835) (lf 94568603549726) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 918839885421969472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 1153056754604359702) (lf 134704470204565) (lf 134704470204565)) (lf 3424537)) (node (node (lf 10551816850933027127318) (lf 117661166649416) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4362575925) (lf 16845668388) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 140753461608484) (lf 15101321431) (lf 15101321431)) (lf 3424597))) (node (node (node (lf 1543577607) (lf 13691543628) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 7379562406379015110684) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789314) (lf 7305658325498614562824) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108407095464) (lf 134154378182736) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 783713206178758790) (lf 100066497888310) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638579237) (lf 7379508371979579588652) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 135249460641806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986913385)) (node (node (lf 7895918115861830975622) (lf 109962437656616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542185) (lf 1044920334828765192) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 13288128544) (lf 118211661586583) (lf 118211661586583)) (lf 3309861)) (node (node (lf 53330676293661) (lf 6715317487938654404632) (lf 53330676293661) (lf 53330676293661)) (node (lf 864795044384964764) (lf 140754334040102) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140752589668560) (lf 8707908129171172032550) (lf 140752589668560) (lf 140752589668560)) (lf 3539297))) (node (node (node (lf 13356032135) (lf 734173610880778264) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856059428) (lf 7822194193255813709854) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12101532530700077023300) (lf 8707754990291166740488) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1067481769849749676) (lf 2097390) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29139004465157) (lf 963886879429279828) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322573461) (lf 1008900882853265452) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 1153022669609173012) (lf 5436448841) (lf 5436448841)) (lf 25636552766)) (node (node (lf 10330428900450345598996) (lf 98967723868206) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115288703145) (lf 10403086356) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827037) (lf 140753863868448) (lf 1827037) (lf 1827037)) (lf 3424565)) (node (node (lf 99517413499013) (lf 7084306412609045069848) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 16845946950) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 127555697705016) (lf 1990819) (lf 1990819)) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 10940022812) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 918817895189413912) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 130857454231656) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 114362363281476) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 774706001822973982) (lf 11476770955) (lf 11476770955)) (node (lf 1360121175480778766) (lf 7822320294045380313118) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 15772246155) (lf 9395503116) (lf 15772246155) (lf 15772246155)) (lf 16309182643)) (node (node (lf 7822122132367603810436) (lf 94568469331996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 900818889842688052) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 8560172038198548529174) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 116560447045686) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2056381) (lf 138004279394336) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 8560181053094384680996) (lf 6241820749) (lf 6241820749)) (lf 3424585))) (node (node (node (lf 10000343173) (lf 12080144436) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 7895963154052764991516) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747289221) (lf 1044909887320227848) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 134153707094086) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 864790095440904244) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886327468) (lf 7822239234749645635624) (lf 12886327468) (lf 12886327468)) (node (lf 130306155323589) (lf 130851413426190) (lf 130306155323589) (lf 130306155323589)) (lf 2023543)) (node (node (lf 118208171548823) (lf 105563719991326) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 954873080487510088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 1044925280483049504) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3473693)) (node (node (lf 999886538786652302) (lf 117661435084876) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 138004682539044) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 8707691956389057855526) (lf 1843297) (lf 1843297)) (lf 3490135))) (node (node (node (lf 4764852231) (lf 14227767363) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 8265006121918684200988) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 9002758780282980319240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 1153051260938453072) (lf 15772246187) (lf 15772246187))) (node (node (lf 95668115988614) (lf 954868679756505152) (lf 95668115988614) (lf 95668115988614)) (node (lf 64325255864357) (lf 7822239236948668891180) (lf 64325255864357) (lf 64325255864357)) (node (lf 5033746447) (lf 1153051256509267982) (lf 5033746447) (lf 5033746447)) (lf 206716105818216)) (node (node (lf 7896026205551422750854) (lf 123156577386536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639465) (lf 85221546655756) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 1062963868517138464) (lf 135804116066455) (lf 135804116066455)) (lf 3309863)) (node (node (lf 319523) (lf 6420178589958019465240) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 1130531062167699512) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1108016361357885478) (lf 1925349) (lf 1925349)) (lf 3375473))) (node (node (node (lf 9740061028098481635332) (lf 864780748853870616) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11611234469) (lf 7379481342685233922078) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035271) (lf 1071971069650927624) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040935654) (lf 1153051262549065832) (lf 16040935654) (lf 16040935654))) (node (node (lf 99516071190675) (lf 85772107743256) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 7822284274044454305838) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734856) (lf 114359142055956) (lf 123159329734856) (lf 123159329734856)) (lf 2105568)) (node (node (lf 101715094462601) (lf 112161863598126) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992488) (lf 1130537656821645332) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810587) (lf 7305658340891777351716) (lf 1810587) (lf 1810587)) (lf 3522871)) (node (node (lf 8412526037914533249156) (lf 6715389545532692463640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238779568160) (lf 13959913552) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258149) (lf 135252279214136) (lf 7047258149) (lf 7047258149)) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 7527055291976643887128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187618913452064) (lf 15570526312) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 6778560549) (lf 1153049060304551992) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325701) (lf 89620399226904) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684992653) (lf 7084360459103108497438) (lf 12684992653) (lf 12684992653)) (node (lf 128106595131529) (lf 135249057988616) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726417) (lf 140753999085686) (lf 7315726417) (lf 7315726417))) (node (node (lf 86321931657349) (lf 98966247473176) (lf 86321931657349) (lf 86321931657349)) (node (lf 6936804533563976614036) (lf 954858786836348974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 17181081620) (lf 5839167571) (lf 5839167571)) (lf 17248813248)) (node (node (lf 101165338640520) (lf 100067638165556) (lf 101165338640520) (lf 101165338640520)) (node (lf 499763) (lf 130852286808086) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 1153012775078117412) (lf 1728715) (lf 1728715)) (lf 3375425))) (node (node (node (lf 872488965) (lf 13087522846) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 6420178592157042720796) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 135255903395958) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 134153572876356) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 954852741804097566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819226791) (lf 7379472340983537303592) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162629) (lf 8560172032700990390284) (lf 59928820162629) (lf 59928820162629)) (lf 8389566517)) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 7527136373262611120182) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 127553416003606) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3178765)) (node (node (lf 846763051944411276) (lf 112163071557696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 747687708499165220) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 134151425392676) (lf 8389369885) (lf 8389369885)) (lf 3359055))) (node (node (node (lf 13221601413) (lf 12886237248) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 7084333436405832597532) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172895966150788) (lf 7305649318299359805448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047028777) (lf 1153049061244076102) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828892453707914) (lf 963869287243235380) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282405043) (lf 900812292772921384) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 1153029266276384782) (lf 121509793800333) (lf 121509793800333)) (lf 135805995245751)) (node (node (lf 118208171532435) (lf 123155906297886) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 1008918475039309900) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 130854232195104) (lf 65426780905495) (lf 65426780905495)) (lf 3440927)) (node (node (lf 35736342749213) (lf 14228095060) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389107741) (lf 936839992360697894) (lf 8389107741) (lf 8389107741)) (node (lf 193520556703776) (lf 8560181054193896308774) (lf 193520556703776) (lf 193520556703776)) (lf 3490139))) (node (node (node (lf 11208302727) (lf 15033720928) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 7379454321087469649950) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 1071957875511197704) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389500973) (lf 135255500439656) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013723795) (lf 954873085252239432) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 7822320301741961707564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 1044916484389994516) (lf 1712209) (lf 1712209)) (lf 2056435)) (node (node (lf 18143619768329) (lf 105564659515436) (lf 18143619768329) (lf 18143619768329)) (node (lf 94298575369917379513745432) (lf 738675560569667598) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1108007568553853078) (lf 16375513120) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3522861)) (node (node (lf 29140078370853) (lf 7822131139562495524888) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 140754334187576) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 107764488110136) (lf 1990887) (lf 1990887)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 7379517368183718068248) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559225) (lf 1949851) (lf 12953559225) (lf 12953559225)) (node (lf 15638241445) (lf 140753461772344) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803497552822404) (lf 918820090991370268) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 7527091324072197799966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 9003056017858387312648) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 24696914000)) (node (node (lf 117108257235077) (lf 112160387203096) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 7379562419573154644020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 1153055654958497812) (lf 14430134419) (lf 14430134419)) (lf 3219847)) (node (node (lf 1286299) (lf 116560312827956) (lf 1286299) (lf 1286299)) (node (lf 516139) (lf 101165472088096) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1071957877390245924) (lf 1663131) (lf 1663131)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 11544059948) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 7526983236581629083676) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 81372987424776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1071984267817189444) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797112474035109892) (lf 963862690173468712) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16040452239) (lf 774711503206318120) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114947140) (lf 127552744914956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 134706483601589)) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 954863184882860086) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 8707908120375079010326) (lf 134705007206597) (lf 134705007206597)) (lf 3277077)) (node (node (lf 8117414155484147122316) (lf 12885917760) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056347) (lf 891802896575283236) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 9003056033251550101540) (lf 14832804045) (lf 14832804045)) (lf 3539279))) (node (node (node (lf 7231862348606289805445) (lf 13422362691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637749897) (lf 810733703155580956) (lf 15637749897) (lf 15637749897)) (node (lf 127008023060679) (lf 9002749773083725561864) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542568) (lf 127557308317776) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9961448981879698046982) (lf 954863187500105782) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 6715398563727063498796) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 127552879132686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 135805928128694)) (node (node (lf 118209782210711) (lf 98967321215016) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772715033) (lf 828747552714588168) (lf 31339772715033) (lf 31339772715033)) (node (lf 1540295949585793046) (lf 13153894432) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3277089)) (node (node (lf 53330676293663) (lf 5829873772398985314328) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685058221) (lf 1130533259983028262) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 134151559610406) (lf 123709958095056) (lf 123709958095056)) (lf 3473761))) (node (node (node (lf 13355835527) (lf 1015875) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 7084324430306089467934) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 1153029265873731592) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497500845) (lf 135255768875116) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004497941) (lf 963882476215304259) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 8265060173910305767468) (lf 101716973740181) (lf 101716973740181)) (node (lf 663625) (lf 8560036929110215540756) (lf 663625) (lf 663625)) (lf 1711436585662906428)) (node (node (lf 31338296188949) (lf 117659287601196) (lf 31338296188949) (lf 31338296188949)) (node (lf 106115288719529) (lf 1130531059349127182) (lf 106115288719529) (lf 106115288719529)) (node (lf 761883) (lf 140753058463776) (lf 761883) (lf 761883)) (lf 3522863)) (node (node (lf 99517413531813) (lf 6346436649659320827928) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 1130531062973005892) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 114361557975096) (lf 1925315) (lf 1925315)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 7822320290746845429784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151800) (lf 2097307) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 8707755023276515573828) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812294652502148) (lf 963856087936163868) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1360121175480811558) (lf 7822284265248361283614) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 630859) (lf 140753461379080) (lf 630859) (lf 630859)) (lf 16443662515)) (node (node (lf 117110136348821) (lf 10201563160) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 7527172400960118521908) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 1071957876450721814) (lf 46734814781461) (lf 46734814781461)) (lf 3449251)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 1269792) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 107763145932836) (lf 6510321741) (lf 6510321741)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 11677491246) (lf 4630683653) (lf 4630683653)) (node (lf 12416524455) (lf 6715371533333206204444) (lf 12416524455) (lf 12416524455)) (node (lf 112713432342661) (lf 738665108095631368) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 127556637229126) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 963864889196724268) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953444521) (lf 7379508369780556333096) (lf 12953444521) (lf 12953444521)) (node (lf 114912724082829) (lf 8707908114877520871436) (lf 114912724082829) (lf 114912724082829)) (lf 134706416484532)) (node (node (lf 118207768879251) (lf 95668115193886) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 954868682440998976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 747687700647411744) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3375389)) (node (node (lf 10551816850933027127310) (lf 123158724870216) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4362575917) (lf 1044925283906158628) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 7674674288259443916838) (lf 15101321375) (lf 15101321375)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 13690830915) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 7527136358968959959068) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 7674593206973476683784) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 135253889826896) (lf 16040960235) (lf 16040960235))) (node (node (lf 86871016292486) (lf 900825483422752832) (lf 86871016292486) (lf 86871016292486)) (node (lf 64325255864371) (lf 7527082324569524437036) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436432455) (lf 17181032462) (lf 5436432455) (lf 5436432455)) (lf 7986913337)) (node (node (lf 7896026205551489900690) (lf 112161460944936) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542169) (lf 1130533257969762312) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 140750776483872) (lf 135804116164759) (lf 135804116164759)) (lf 3326245)) (node (node (lf 53330676293657) (lf 7084252369413516525592) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 12349300792) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 1071984265803923494) (lf 140752589652176) (lf 140752589652176)) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 810737553325326360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068532857727317475340) (lf 8264916051025648255006) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614661) (lf 1153030365385375752) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307833036972) (lf 135256305746036) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 46732801187861) (lf 963886874261880899) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 7084369475098456277038) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 107762072190996) (lf 6510223437) (lf 6510223437)) (lf 25636552766)) (node (node (lf 10330428900450345582600) (lf 100067235512366) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106115288703129) (lf 16845537300) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 140753998102560) (lf 1810643) (lf 1810643)) (lf 3522869)) (node (node (lf 6641602578041397330052) (lf 7527028270378879615000) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 1044943975603830854) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 129754720993336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 954846692208443416) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 138004683096168) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 8707800059272789360708) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 810737553727979550) (lf 13624254603) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 900806795214782494) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1053954476615417994) (lf 1062926485121400844) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 2007157)) (node (node (lf 7822230220957885309074) (lf 95667980976156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855654) (lf 918833288352202804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544200348022960848916) (lf 108861718052886) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3383707)) (node (node (lf 85837127663781805736280076) (lf 117659958689846) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564851) (lf 15973179424) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1153030367264423972) (lf 8389369941) (lf 8389369941)) (lf 3375437))) (node (node (node (lf 11074084997) (lf 12215148598) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 756690507627036700) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172896167502018) (lf 1062924286098145288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 860263) (lf 135253218738246) (lf 860263) (lf 860263))) (node (node (lf 112711552966797) (lf 864790088998453300) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886327464) (lf 7896026211044618059816) (lf 12886327464) (lf 12886327464)) (node (lf 114912724033677) (lf 90169483231246) (lf 114912724033677) (lf 114912724033677)) (lf 974935)) (node (node (lf 100615582834823) (lf 109961766567966) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 8265105225299742343240) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 140748494503968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3490077)) (node (node (lf 999903581552459926) (lf 123158993305676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074909) (lf 140754334023716) (lf 4094074909) (lf 4094074909)) (node (lf 193520556802128) (lf 9076626837863919976486) (lf 193520556802128) (lf 193520556802128)) (lf 3359067))) (node (node (node (lf 2617434119) (lf 14228676692) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 864776898684125212) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 1153012773199069192) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 1108016364176457808) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 963875879145463872) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 7379562415175108132908) (lf 64325255864341) (lf 64325255864341)) (node (lf 183623811153990) (lf 140753461428238) (lf 183623811153990) (lf 183623811153990)) (lf 1693418338862825528)) (node (node (lf 1253401) (lf 11275305000) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 10403020812) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951430) (lf 130855843004448) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3424553)) (node (node (lf 1351843) (lf 6641539518842936737816) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 1130533261190987832) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 140753461624870) (lf 1990885) (lf 1990885)) (lf 3408241))) (node (node (node (lf 9740205152082650513412) (lf 918823944382414872) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906218155) (lf 7527055295275178770462) (lf 15906218155) (lf 15906218155)) (node (lf 114912455614601) (lf 127552476479496) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407344877742) (lf 1153055660595642472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235091) (lf 86871619387416) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 8265006131814288850990) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027423944) (lf 8560226080294565445652) (lf 14027423944) (lf 14027423944)) (lf 2105536)) (node (node (lf 101715094446217) (lf 116559910174766) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 747682760361295894) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 91270471270436) (lf 1827027) (lf 1827027)) (lf 3227961)) (node (node (lf 8412526040113556504708) (lf 7822194189957278826520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 16846028880) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 17181376568) (lf 7315693637) (lf 7315693637)) (lf 3441021))))) (node (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 6715425574329711493144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575609) (lf 16846225512) (lf 12953575609) (lf 12953575609)) (node (lf 15906709733) (lf 1071986466035171384) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 810737553593761820) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906349229) (lf 7379508364282998194206) (lf 15906349229) (lf 15906349229)) (node (lf 128107132035209) (lf 17180983304) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317388120144) (lf 1153056760912593012) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 99516339658901) (lf 100065759117336) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 7084369478396991160372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 9003056024455457079316) (lf 14430150867) (lf 14430150867)) (lf 3162371)) (node (node (lf 101165338624136) (lf 105565196386356) (lf 101165338624136) (lf 101165338624136)) (node (lf 499755) (lf 140747891458070) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 101166076067876) (lf 2056403) (lf 2056403)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 11275624488) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 6715326497336932417564) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 17181925614) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 135253084520516) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 963859941058854942) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 7527046293573482151976) (lf 11745419407) (lf 11745419407)) (node (lf 44535388872717) (lf 108861046964236) (lf 44535388872717) (lf 44535388872717)) (lf 7852564533)) (node (node (lf 30238650343447) (lf 112160655638556) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 7822284278442500816950) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 15973138454) (lf 134704470319301) (lf 134704470319301)) (lf 3260685)) (node (node (lf 990878240020267148) (lf 116561118134336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 1130494776941264932) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 135250937036836) (lf 15101305045) (lf 15101305045)) (lf 3408207))) (node (node (node (lf 11074183301) (lf 12885450816) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 6715425576528734748700) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 90169080578056) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 140753461887046) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918828892453707908) (lf 98966986260532) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170899) (lf 918826691282436136) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 108861181181966) (lf 130305886822541) (lf 130305886822541)) (lf 135805189939383)) (node (node (lf 118209782145171) (lf 10604216350) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558569) (lf 1008922873085821012) (lf 35737953558569) (lf 35737953558569)) (node (lf 1540295949585891398) (lf 1098979471933243424) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3473695)) (node (node (lf 53328528793629) (lf 123159664394326) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953559221) (lf 11141341222) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490641) (lf 1153030367398641702) (lf 141302345490641) (lf 141302345490641)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 7822176178857304195102) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 1153022668803866632) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 17181769832) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 109964250021960) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 8265042159511796252716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223437) (lf 140747420729364) (lf 6510223437) (lf 6510223437)) (lf 2056427)) (node (node (lf 31338296188951) (lf 109962706092076) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115288719541) (lf 747682759824424974) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 16509747232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359023)) (node (node (lf 88255274378863047984037892) (lf 7895918115857467949080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516143) (lf 13154607172) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1153029269094957112) (lf 1892547) (lf 1892547)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 7822239225953552613400) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728441) (lf 2056430) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 1153055657374416952) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812293645844612) (lf 918841536836894748) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 7896026205547059920926) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747592) (lf 1153049057083326472) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 202317388120144)) (node (node (lf 117110136316053) (lf 116558433779736) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 7527136372163099492404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 10066591766) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3260675)) (node (node (lf 1302683) (lf 117659824472116) (lf 1302683) (lf 1302683)) (node (lf 516123) (lf 107762541953056) (lf 516123) (lf 516123)) (node (lf 9224371956932425629850) (lf 9002839860469435924516) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 11543273516) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 8264852999531353325596) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 82472499068936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1153055658179723332) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270128132100) (lf 864785690951942188) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959233624260750) (lf 783718702461075496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 129751768203276) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 134705544077493)) (node (node (lf 84023517546404981246148614) (lf 10469998620) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 900825486912454720) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1153051257046138902) (lf 121510330671253) (lf 121510330671253)) (lf 3211543)) (node (node (lf 1302559) (lf 112163608428616) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 1130512369127571492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 1153049058962374692) (lf 14832803997) (lf 14832803997)) (lf 3375445))) (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 7084369465202851627036) (lf 128105521160329) (lf 128105521160329)) (node (lf 118210990497927) (lf 1153011673687425032) (lf 118210990497927) (lf 118210990497927)) (node (lf 1049465172316979368) (lf 129756331606096) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938911371) (lf 963870386754863158) (lf 96217938911371) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 783720901484331052) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 15973072910) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 135805122822326)) (node (node (lf 118209782145159) (lf 100066832859176) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655849) (lf 10402988040) (lf 3825655849) (lf 3825655849)) (node (lf 12618104419007622332438) (lf 1062957271447273504) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178789)) (node (node (lf 35736342732825) (lf 6420169582758764707864) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685058205) (lf 130853025046566) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 135251071254566) (lf 140752589668572) (lf 140752589668572)) (lf 3490145))) (node (node (node (lf 11208417415) (lf 1597564) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 7379472335485979164702) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 108860778528776) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233612) (lf 17181802604) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 46731190542357) (lf 112158508154947) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 8265096202707324796972) (lf 99517816152213) (lf 99517816152213)) (node (lf 794705) (lf 101165002326036) (lf 794705) (lf 794705)) (lf 1711436585126035516)) (node (node (lf 31337759285257) (lf 123156845821996) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 130852286742542) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 140753326932000) (lf 680011) (lf 680011)) (lf 3375413)) (node (node (lf 99517145063557) (lf 6641584554839210524696) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 1130533261996294212) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 8560226100085774745656) (lf 1925283) (lf 1925283)) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 10201096216) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 7896107267041817853976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1597507) (lf 2097403) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 9002902928456405270596) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 85770229014556) (lf 1006739467) (lf 1006739467)) (node (lf 1360112928808026126) (lf 8265006123018195828766) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 15772262603) (lf 1153055654153191432) (lf 15772262603) (lf 15772262603)) (lf 16577880275)) (node (node (lf 117110136283269) (lf 86871887822876) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508519) (lf 7822320306140008218676) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995510293) (lf 9076626829067826954262) (lf 51132995510293) (lf 51132995510293)) (lf 3482023)) (node (node (lf 18143888187405) (lf 109963377180726) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548467) (lf 2056224) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 1153029267752779812) (lf 8389402717) (lf 8389402717)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 13087653934) (lf 4630814725) (lf 4630814725)) (node (lf 11342766217) (lf 7379454319987958022172) (lf 11342766217) (lf 11342766217)) (node (lf 125908377215173) (lf 747672307484590088) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 129755660517446) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 107213927448620) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953428137) (lf 7822230227550390878248) (lf 12953428137) (lf 12953428137)) (node (lf 130305886871749) (lf 1071984264059093004) (lf 130305886871749) (lf 130305886871749)) (lf 1103514964915290292)) (node (node (lf 87421443301511) (lf 98966650126366) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 7822338331533634011208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990909030104334484) (lf 828752495148040224) (lf 990909030104334484) (lf 990909030104334484)) (lf 3391773)) (node (node (lf 10551816850382935736334) (lf 13422788680) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 1130533259848810532) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 101166210285606) (lf 14967038111) (lf 14967038111)) (lf 3408215))) (node (node (node (lf 4764803079) (lf 13691805772) (lf 4764803079) (lf 4764803079)) (node (lf 7181033515) (lf 7822284264148849655836) (lf 7181033515) (lf 7181033515)) (node (lf 1035937878814244998) (lf 91268592222216) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 17181573200) (lf 15906726091) (lf 15906726091))) (node (node (lf 95667109314694) (lf 918839888039215168) (lf 95667109314694) (lf 95667109314694)) (node (lf 64324987412501) (lf 810742499248603180) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436432399) (lf 8707908115977032499214) (lf 5436432399) (lf 5436432399)) (lf 7986815033)) (node (node (lf 7896026202252887867526) (lf 116559507521576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543157) (lf 138004682309640) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 13959299104) (lf 135804653068487) (lf 135804653068487)) (lf 3162407)) (node (node (lf 10625756967207516209176) (lf 8264843990133075312664) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592311) (lf 16845832248) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 9003056034351061729318) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342691))) (node (node (node (lf 1122313) (lf 819744752580083736) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059404) (lf 774706005648179230) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147973) (lf 114358336749576) (lf 128106595147973) (lf 128106595147973)) (node (lf 1067481769849749676) (lf 17181868148) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840614172431630340) (lf 116559172304980) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 819750798014988334) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 8560172037099036901396) (lf 6510223433) (lf 6510223433)) (lf 3129406)) (node (node (lf 84122774184073) (lf 105564793733166) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973658265) (lf 1044920335634071572) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810635) (lf 6789149506826970382372) (lf 1810635) (lf 1810635)) (lf 3359031)) (node (node (lf 8412526040113757855906) (lf 7822176175558769311768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 1130531063107223622) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 15973417016) (lf 1876069) (lf 1876069)) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 963853891463200792) (lf 22542605918217) (lf 22542605918217)) (node (lf 680003) (lf 140754334580840) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 127556503011396) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 819744752982736926) (lf 11476787339) (lf 11476787339)) (node (lf 11745452199) (lf 918821193724297246) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 90169349013516) (lf 1679437) (lf 1679437)) (lf 8389566579)) (node (node (lf 7822230218758660702340) (lf 98966515908636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 8265096207105371308084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879316) (lf 114359276273686) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3178761)) (node (node (lf 85837127663780156267462668) (lf 123157516910646) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 16846274592) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 114360215797796) (lf 6241820701) (lf 6241820701)) (lf 3391821))) (node (node (node (lf 13221568645) (lf 12214362166) (lf 13221568645) (lf 13221568645)) (node (lf 12416524453) (lf 7084324429206577840156) (lf 12416524453) (lf 12416524453)) (node (lf 7822338331541218279556) (lf 130851010773000) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 860233) (lf 17181491270) (lf 860233) (lf 860233))) (node (node (lf 774704907278172292) (lf 918833285130903604) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12886311080) (lf 819747499480105000) (lf 12886311080) (lf 12886311080)) (node (lf 130306960662733) (lf 101164599672846) (lf 130306960662733) (lf 130306960662733)) (lf 974903)) (node (node (lf 118207768879239) (lf 112160789856286) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 963880279742267464) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653250196) (lf 1044926379994693664) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3522845)) (node (node (lf 999903581552459918) (lf 13691224140) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107765) (lf 828753601303609382) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401323032608) (lf 1153022670817132582) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 900805695703154716) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 7674674271766769500168) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 129757942218856) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 918844280247222307) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 7822284272944942678060) (lf 64324987297813) (lf 64324987297813)) (node (lf 183623811153934) (lf 82473304375316) (lf 183623811153934) (lf 183623811153934)) (lf 206716105818168)) (node (node (lf 18143619768341) (lf 95669054717996) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543145) (lf 16845471756) (lf 4362543145) (lf 4362543145)) (node (lf 999917328870719638) (lf 15570108448) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375405)) (node (node (lf 1368227) (lf 7084261376612771282968) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 130854233006136) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 1153055656166457382) (lf 1876163) (lf 1876163)) (lf 3441009))) (node (node (node (lf 79791760605869319544422404) (lf 954852741401444376) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12684992677) (lf 7822203200455068467230) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147913) (lf 129751499767816) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407344877742) (lf 1153056760107286632) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626131) (lf 92369177608216) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 900815591307804718) (lf 134702591025301) (lf 134702591025301)) (node (lf 15034097868) (lf 127553281785876) (lf 15034097868) (lf 15034097868)) (lf 17248813248)) (node (node (lf 828746454143238280) (lf 117659421818926) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495894168) (lf 16845553686) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827019) (lf 8560036937906308562980) (lf 1827019) (lf 1827019)) (lf 3359035)) (node (node (lf 1368103) (lf 7895981166252251250712) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568160) (lf 1044949473161969744) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 8707908139066776682552) (lf 7315693605) (lf 7315693605)) (lf 3473789))))) (node (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 7084360455804573614104) (lf 100617059377319) (lf 100617059377319)) (node (lf 141300197744825) (lf 15838961772) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 9003074058645175894072) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261243017) (lf 864776894858919964) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218125) (lf 7822230222052832739358) (lf 15906218125) (lf 15906218125)) (node (lf 1044949476249747652) (lf 8707908112678497615880) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 24696946792)) (node (node (lf 117108525703317) (lf 105563317338136) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 7379517383576880857140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 9076843000750429503508) (lf 14295916691) (lf 14295916691)) (lf 3187075)) (node (node (lf 237595) (lf 109963242962996) (lf 237595) (lf 237595)) (node (lf 499739) (lf 90170355646496) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 8560118002699601379364) (lf 1728667) (lf 1728667)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 7084261378811794538524) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 1108019656671526939) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 17181474884) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932939) (lf 89620801880094) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040452263) (lf 7822194198753371848744) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162573) (lf 114358605185036) (lf 59928820162573) (lf 59928820162573)) (lf 7852433461)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 864791192335286326) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 135249997512726) (lf 117112149942421) (lf 117112149942421)) (lf 3293453)) (node (node (lf 990895282651873428) (lf 117660629778496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056371) (lf 828752501791981604) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 17181212708) (lf 15101305037) (lf 15101305037)) (lf 3457359))) (node (node (node (lf 13221666949) (lf 13087801408) (lf 13221666949) (lf 13221666949)) (node (lf 12416524425) (lf 7379508363183486566428) (lf 12416524425) (lf 12416524425)) (node (lf 5839069255) (lf 8560027915313891016712) (lf 5839069255) (lf 5839069255)) (node (lf 128108474212521) (lf 1153055658313941062) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1171471) (lf 864791194952532022) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 8265096200508301541416) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 1153030365788028942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 135805928259798)) (node (node (lf 100615985488007) (lf 94569274638376) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 738675560167014408) (lf 35737953558553) (lf 35737953558553)) (node (lf 1540278906820018198) (lf 140749836845088) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3490079)) (node (node (lf 35736342749209) (lf 14362312790) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559213) (lf 16845684774) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474257) (lf 8560226090190170095654) (lf 141302345474257) (lf 141302345474257)) (lf 3375457))) (node (node (node (lf 10134610055) (lf 15033983072) (lf 10134610055) (lf 10134610055)) (node (lf 24741897609229) (lf 756691607138664478) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 107761266884616) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 15973843052) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 954875284275494988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 900814491796176940) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 663629) (lf 90169885884436) (lf 663629) (lf 663629)) (lf 1711436585663037532)) (node (node (lf 31337759301641) (lf 112161729380396) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974313) (lf 16845488142) (lf 101717107974313) (lf 101717107974313)) (node (lf 761939) (lf 2097184) (lf 761939) (lf 761939)) (lf 3457327)) (node (node (lf 88255274414891845003001860) (lf 8264852997332330070040) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516127) (lf 16845930564) (lf 516127) (lf 516127)) (node (lf 1892515) (lf 108863999754296) (lf 1892515) (lf 1892515)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 7527136356769936703512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17248559293) (lf 16846323828) (lf 17248559293) (lf 17248559293)) (node (lf 15906676933) (lf 1153056756886061112) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793297612932) (lf 954852741669879836) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 25841409253391) (lf 819742001921966110) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249731208) (lf 1071986462813945864) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577896691)) (node (node (lf 99516339626117) (lf 117657945423896) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 7822284277342989189172) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 130851950297110) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 1269907) (lf 123157382692916) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 138001863180320) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1153022670682914852) (lf 1810525) (lf 1810525)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 13087637548) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378424328) (lf 711654511353249820) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 117111747322053) (lf 1071939183813246984) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 114362497499206) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 900827139401121836) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745468585) (lf 6715425583125804515368) (lf 11745468585) (lf 11745468585)) (node (lf 100344827939109294114947084) (lf 134149814779916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 134706416615636)) (node (node (lf 87421443301523) (lf 92369580261406) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 7822338327135587500096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206549) (lf 1153055655092715542) (lf 134705007206549) (lf 134705007206549)) (lf 3408153)) (node (node (lf 18144022421519) (lf 116561655005256) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 11007123492) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 9003074047650059616292) (lf 14832738461) (lf 14832738461)) (lf 3391829))) (node (node (node (lf 1006706695) (lf 13690830883) (lf 1006706695) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 7822239228152575868956) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127008023044231) (lf 6789149491433807593480) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108541313192) (lf 15973613648) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 96217938911367) (lf 963877534855512118) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 7084360466799689891884) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 134149948997646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1112522164304265398)) (node (node (lf 6715326495144419672198) (lf 105564391079976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655833) (lf 16845438984) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 140750642249760) (lf 135804116164807) (lf 135804116164807)) (lf 3195173)) (node (node (lf 53328528777241) (lf 6641530511643681980440) (lf 53328528777241) (lf 53328528777241)) (node (lf 12684992669) (lf 138004682555430) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 17181229094) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 734172511369134104) (lf 13355901063) (lf 13355901063)) (node (lf 11068316684945203691532) (lf 7527046288075924013086) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874249) (lf 8560181037701221892104) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307833233580) (lf 16510730358) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801155093) (lf 112163273277516) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 954857687324721196) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 9002839851673342902292) (lf 53331750395977) (lf 53331750395977)) (lf 3129462)) (node (node (lf 31338296188937) (lf 11543740460) (lf 31338296188937) (lf 31338296188937)) (node (lf 101717107875993) (lf 138004682358798) (lf 101717107875993) (lf 101717107875993)) (node (lf 1558296054108602394) (lf 17181818912) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3391797)) (node (node (lf 125906229469349) (lf 6715371531134182948888) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 13288824902) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1071971072872153144) (lf 1990851) (lf 1990851)) (lf 3539321)))) (node (node (node (node (lf 1335435) (lf 13087473688) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 900803496679899160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 1130533264412213352) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1153030369411907652) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 107212853706780) (lf 9597722763) (lf 9597722763)) (node (lf 1360121175480811534) (lf 7527172388865490616350) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 13758980235) (lf 882782497342226444) (lf 13758980235) (lf 13758980235)) (lf 16577880243)) (node (node (lf 6641530511650192507012) (lf 92369446043676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 30239992635415) (lf 7896107282434980642868) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 107762206408726) (lf 64327135043605) (lf 64327135043605)) (lf 3514795)) (node (node (lf 33537319477261) (lf 112162400469046) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548459) (lf 127553751547936) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 108862657576996) (lf 6510321693) (lf 6510321693)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (node (lf 15637749927) (lf 7527028272577902870556) (lf 15637749927) (lf 15637749927)) (node (lf 125908377247941) (lf 9127067656) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 15973531718) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 819754099167117364) (lf 112710479093893) (lf 112710479093893)) (node (lf 11678351528) (lf 810740300225347624) (lf 11678351528) (lf 11678351528)) (node (lf 112713566560397) (lf 1153051256375050252) (lf 112713566560397) (lf 112713566560397)) (lf 134705476960436)) (node (node (lf 100615985504407) (lf 100066161770526) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 918844283468480584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 11006148640) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3440925)) (node (node (lf 855771350710796430) (lf 116561923440716) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389140541) (lf 130852890828836) (lf 8389140541) (lf 8389140541)) (node (lf 123160269340830) (lf 8560118003799113007142) (lf 123160269340830) (lf 123160269340830)) (lf 3424599))) (node (node (node (lf 1543626759) (lf 14228414548) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 7896071240443822080028) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 8560036922513145774088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 8707908152260916215888) (lf 16040943819) (lf 16040943819))) (node (node (lf 95668115988618) (lf 918839882200670272) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339638464533) (lf 7084369473998944649260) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436399631) (lf 1071984264193310734) (lf 5436399631) (lf 5436399631)) (lf 7852597305)) (node (node (lf 7896026205551489900678) (lf 117659019165736) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638497305) (lf 140754333794312) (lf 31339638497305) (lf 31339638497305)) (node (lf 122609976533143) (lf 1044949469739221024) (lf 122609976533143) (lf 122609976533143)) (lf 3211559)) (node (node (lf 303139) (lf 6346391613663047041048) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 1044936279022436408) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1153049059096592422) (lf 1892581) (lf 1892581)) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 819738699561877528) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865973856010252) (lf 7084333437505344225310) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 110514274869385) (lf 8707800026287440527368) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307430383788) (lf 17181884534) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 86321931657363) (lf 117658683932758) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859493557) (lf 7527136368864564609070) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556937) (lf 108861583835156) (lf 123709085556937) (lf 123709085556937)) (lf 25636552766)) (node (node (lf 101715094462613) (lf 109962840309806) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288604825) (lf 1098963531162615828) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056413) (lf 7231871364596804927524) (lf 2056413) (lf 2056413)) (lf 3424567)) (node (node (lf 8412490009117514285188) (lf 6641602569237720039448) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356228129) (lf 130855172530246) (lf 35738356228129) (lf 35738356228129)) (node (lf 7047258181) (lf 134152767569976) (lf 7047258181) (lf 7047258181)) (lf 3391869)))) (node (node (node (node (lf 7158066364012550996100) (lf 10940039198) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 6198817663272125448220) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 130857722282011) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 129755526299716) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 864780749256523806) (lf 13624270987) (lf 13624270987)) (node (lf 11745452175) (lf 954849990743326750) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162635) (lf 101164465455116) (lf 59928820162635) (lf 59928820162635)) (lf 7852679221)) (node (node (lf 7822230220957683957892) (lf 100066027552796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 954862085371232308) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308434414017740820) (lf 1071971070590451734) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211529)) (node (node (lf 103914386137229) (lf 12214829110) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 134150821412896) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 127554355527716) (lf 8389369933) (lf 8389369933)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 13087719478) (lf 10000375941) (lf 10000375941)) (node (lf 11342749833) (lf 8264916049926136627228) (lf 11342749833) (lf 11342749833)) (node (lf 8412634141899923931268) (lf 6125057697579801018376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 860201) (lf 8707908146763358076998) (lf 860201) (lf 860201))) (node (node (lf 918820095354028164) (lf 918841538447507508) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466419) (lf 7527136365566029725736) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 1071957875913850894) (lf 130306155323533) (lf 130306155323533)) (lf 7986667575)) (node (node (lf 118209782161559) (lf 116558836432926) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813353) (lf 1008916276016054344) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761367) (lf 12348489760) (lf 1761367) (lf 1761367)) (lf 3359007)) (node (node (lf 8191210140077751713934) (lf 117661971955796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 1130504672680280102) (lf 4094009373) (lf 4094009373)) (node (lf 193520556802080) (lf 7305793449980110340134) (lf 193520556802080) (lf 193520556802080)) (lf 3440987))) (node (node (node (lf 9597689991) (lf 14362894422) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 954848891231698972) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 101164197019656) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389501035) (lf 15973810280) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013707411) (lf 918844280247222339) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 8265006130714777223212) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 183623811121166) (lf 9076473705580984451092) (lf 183623811121166) (lf 183623811121166)) (lf 206716105719864)) (node (node (lf 13745439023113) (lf 98967589650476) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 1044920335097200652) (lf 4362543129) (lf 4362543129)) (node (lf 1108007568553951382) (lf 15838576672) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3391789)) (node (node (lf 1400995) (lf 7379409281792660979736) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 138004682702904) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 1153056755678101542) (lf 1876131) (lf 1876131)) (lf 3457393))) (node (node (node (lf 92919001325703) (lf 963859940656201752) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611185293) (lf 8264925058224903012382) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035269) (lf 15973023752) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040935598) (lf 140753462198380) (lf 16040935598) (lf 16040935598))) (node (node (lf 117108525670547) (lf 94568200896536) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702859460757) (lf 8265060175009817395246) (lf 134702859460757) (lf 134702859460757)) (node (lf 15034097864) (lf 134150351650836) (lf 15034097864) (lf 15034097864)) (lf 17248813248)) (node (node (lf 84122707067016) (lf 123156980039726) (lf 84122707067016) (lf 84122707067016)) (node (lf 864792845361676440) (lf 1044920335768289302) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056415) (lf 8707610890496253411364) (lf 2056415) (lf 2056415)) (lf 3391803)) (node (node (lf 30239724216359) (lf 774702707113295896) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702560) (lf 130855843618896) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7852564549) (lf 1071984267011883064) (lf 7852564549) (lf 7852564549)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p29169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ba7dec6230c951fde1eb83fa8e231fdc38887c90b7d1fa63fd86dd0e271c4c3f44fbb8b2a1b9a215c41708551e563f887949f73075c0f24fb7832a245a7dac8fb0386241a7d9c3bd0dd11a4631186488bf31b8c348858c80630b5c2fc803103cd3ec606e81189f5f06ec1f980d8818b04e42da81be8187030c00280c49d9b0fc47664fad8b5610bc2644fab83120f7c09281b09f5306241f180c903653e1e1eb8f869f4f1aec3774fa58782199c3764fa38f9a1f3c3c441bb831a06ea7d0c5910b75090e2cf86611d4504862a48f270e85046e08d80070241024e0ed803b0c2a0bec12181f88123024c00180908e17011c21e470980021c2c38446578cae126a7cfc09b0966030222cc06f08b13e762e08f9b8dea3e6674c87c68e631fac39844598842156431884589f2f182421d4f9583ba08cc19182149f271494295858c9f23181c3254f8f85960eb27c6c5ab099937366e486d51b993e2e16183309f13011c08e4f87876e0ffa7c2cdeb1c961b547294f8388e63d8a7c0c41f03b6012400f4f7f8a0a16327bec60f098210ea7bdc60f0982110a7bccb6f16da16327bbc617009210fa3c9c7c50f253dd63f9874e9ee711e47b7c6271ec51d4e06f83ac8e1f1c3c3a940a38322028a151c2a3053a0eb2229c42108a53d8e21084549d7b10847b7473f9ec61cfa3a2c7150e891e9e75e87a69ee3194c33c4f6f8c6a11527b6c63304293dae0ee82169ed303740a74f6789ee172a39dc5a90e753d961e781a69ec720143e34f61822203fc00f4f5f81f6042c00f4f5d8bd21ac20d3c5ad034d3d6e2d585349eb3108422c4f579e9217027aac4210c6a1162746c18b1d193d4e2d384f709912ace0c58ab28f4720143d1472b8fae1caa7a8c68f0d5d1dce2d384c88e331c643b94f4f8c6a08527a6c7c70f6720143d947158e2a1e9a7a5c7f90ebd3d2675087c89e8f1ecc40287f48f731f3c3dc4f278e261eda746c5af15670f240d44aa38f261f143a84a358b5e3a3250ac7710fd61cda505c13903051c6e0c6819101a51a0627b84e30d021bec4bb83e5136a1bd4401871b0fb21a2c344863f0cc6254415a896493bf1a8c1de86ea8d03169c2e284f70d021bec7938aa3078a0acc20882b10c9e0b3c2718a0b02b628544ef83e70dea200c38d87d90d1618fc76e8a349417138c50582c312a218fc79e86b906620a9c72f4a0b92a2138c31f8f3d1be21af41b08a0a9547171427b86810df6138c7a382b305622a8c1ac898695472acc1ad8aa29e8f13dc37d82b30822193c6f8863f12a13c8e74c86f295472b0c5518ab3142a1a8c1de86631e461ba27a2cf2d0d113d0e3158f3b0d913d0631286489e7f175c36446519aba1b5c69f464f8c9e175c3284f3d8c7e3cc279dc5e30bd219e279cc5d70bb219e279bc7170ffd3cd631586c89e4f1bec27b8f269e671fdc33187110fb61a32798c6ef1e5f1a2c796c803100a1f62795c71b10061bd2794c115087214f2793c4e3136a3c9415889649e4b3b9433187fd0d121f7e38a87de9dcb0efc7724f238fea1fdc38d871110061f6c37a868b07ce18fc5314f218de63c7e74c87f4942b06340dd8a1510061c6c3ec868b0d1218fc551866315853c764038ea11df5285650a86ee9df70eec77d4a158d761af450a8a0b02722ca250acecd0296285278dc3fb07060c7278cc3551e2f3b2437a4f1587663a4a789c3391e230e8c1564f0f816e06a2786c1df03c20eb2785c3db07fa3c2674786f49e0f0ed47494f05892e1632781c21905793c0631f868a9dff017c046800501a53bf638d877506393bee2d186a30dd53be61ea8ed49def28a41fe4ef58f0a1cd63fc87349de728a41fd41bd819e06f2778c0e503751dbe3fc876e9ddf108c212858c9ddb140c28e4eeb8a061522774c66315093b9e33182749dcb168c33186ec94bb0edc1da8a5c9dc7095c1e583ac9dc3061c2d18198950b0d5435183fb0dd228a6750878493bf28a44ef8a851dbf0f3476ec10508053b6e064893a9db324240e689229daf06a40d283cd02393b56160831c9da70dbc0c14ed18b461baa767c10d03093b360c6813703753b2e30386489d77184c22047558fe21d52340c4f71d760f4c37a88030e361e0c34083eb07de26844ca834908011a0606c8d608cff3a3c20040d98cfe178434040d781ae003406c4ebb89ee169c2048eba9d93203c763c3fb0f171c643c5476b8e321daa762c3fb1d871e0c760c71b10061f4a75fc6bd0de11f4e35e86ee8e0f1c1c3e985d49d7b1f844054ebb87a6268475d893b07e226541a486bd0dee200c38d878307f60ecc1da89651d1a248a75dc849109a0f4c1cf8393038e070c48489231d1a06a420181a7020a259405880b701d203dc4d789870766007c1aa86a707f61e14388876f05ce0b8c0f182c112a2265475cc36f1d6f01fc75ac13b03053ace37a8eb1852e3abe40587678fc21d9a756c10d03013aae1f586fa8ecb20143b24ea981ba007a753c18d03793a9628285369d471a2437687db1d431fe43fb4e9f8f063a76402873e9d3720343a3c7cf0e8d3a6640288029d2f200c405871b0e2a1fd43d386ed1d2b15a426e4e9387b61bd4748c3ff1d1f200c40287829d1b062c05d873b879e06a238bc7170e753a2e27685c0834f062c08381a68807062c0d3440188060e042004e89810e0612743c495098d) (ReplayFast.packedGroup 6 0x1322833c57d0b95417611a80630c5d40f62d981b88e1302543844fe58a623aea7e6c06508a53ca603287f09e27125c0514bad97562eb42c64f0f87de3c4a77cc4a508553b9e30286489423183c21f49e79e7640da3a5c3f10e4b16cc75340ab812a065401580ab03aa1d2c39249d58b520692395c5a70b9d18be153862f042500063958000900b28444f381c313a91fe631a84568fe3189c22b47eb8b2e16fa3f1ceef20cd1f863198fe48c3718ac30d47d787823b9a328c6511ac51f5620f90868f9f017c83c47cd8c0a40f23e2c05d20b91f0e3688fcc82af05bc0ab47c18b563ca20ccc187033106ce0c481b28f1b16bc78741e983ae07a20f3c1d703cd066e0c3819a833b061c0ce4449867a3be20dac189036906c60c481b08407106422441d983b2080a0dec3f303791de63c687788e7b1e3439e477f8f9e1dfa3dfc7cf0f991ea63e787a88f431f3c3d047278f8a1c9a3cfc7e10f3d1e663f587988ee31fac3b8475b8fd61d6a386c7f90e190e463fc83908f3b1fe43ce47bb900a1eea3bac8050ee91d2e3eb874a8e931f8c3a447058fe21c122eac7d50ba915be3df856e8f7b1f042b747bb8f7615ba3bfc7c30add1c363de856e87231dfc1c840018e1a0002382c7050001422e2f4866ea0ab062c82a50898c5a114281dc5a91fc1402e02e903a861b108418645fd83b6402a0f2c5fd03c903160c680c48caf108c32b4031845200c2385c41f0e153df620f8f7c9ef7107c7bd4f97883e3e5a7cac06d1f291cee0c5873a81cf063c073426383be098a109c1dd0425126e211849a8347062c0d141a5831606920d5c18b035507ee0ed81fa83f3076c0fc41f583b607d20fbc1db03ed083e0ee820e887b107c21e4443883e110a32dc6e50cb5115e2108456859b0784166450d884a14320f9c1db03e506e60c681b8837f06340df41b7831a06da768c3c31da110fe20f843e8877107c21d432580da0c92830c63120c13dde20f8f76a10f12ec21f508587460e7419850838d7a247a840c5050ab541fe097801ea0fb08d4046507b85e20eb283cc247011141de0328f58a0eb18c47b15073802a02f2838c62d1ec541be0318235011141b60318239208908161118204a0d715cc2ad432d80be0cb281bc62b0d8d3db61879036865b022400280d4864b07741968f6c842307741928633042119de2d78676a08b077482250698f921ebe3fc87ae87f33bd41fc50678bf21634072850ca0670a1c15e4f5580e23d52804c0e10b19186e81986c68a5b14b4804442d882e10b2102c1d90c36081210bc06d03ba0cb410b50658c1a3d423dbc56f0f6e1fac3df506381361632822c6332089195632a858ca09b15548265061884201bc2ac845688ab108403284548efb20143be8390a08f189c823505f8c4a19342ed86c8a0bb0c4c81d505b8072022a82cc68f0d91415e210862708fa11527a7c1dd1e9d1e5e0ba808e8a7b00e404445398a7215cc29e4441883e1102394c7290f2d41562d681a4a0a7189432550518b0615f42ad420586260812175c2f505d60eb2827c5e50bce007a261c4c3096e1632823c609208d41362a7858ca09704fc0c1421583ba0852824c62708ea1824326504788ea1922822c3250429410e2b1866c8f23097c1d6471f8e3e1e42297c52f0d5d187e0ec861f06320812820c68f0d8d40fe314903d846e192a81dc1d90c42081281cc247012140de29f86caa06b15f426350338bd219ea2b1c5e90d5d15862b0857b0ac53af60388ebca06314142af4ebb883e3aea390c07d066f1f143904335866a0e6c19b502f806e1b32018c1d7006140b635782c70d651ca63f18728a057001c001814ea053000c0a8445188421142186c06b08a90c2618683950611409e2d290258b62172a7a7c0711e9d408e09c85b50abd408608385ad0a6d407e27b86b6a03b11fc3048648959f406c58883c1159d406e1db83b107662b5280cc0370112003406050179a7e055e0b68ce082a7055c0078152a02b076c02081f29daf0d841ae8a068d6f16942e546b38d6e176c3594677802a02c476b46738cee1764339501389ee169c26850118ffa1d863f0876096671a8c3538b32a01f1bec2e8476390023b9c3c68762a01b094c14b500b8c2e07ea804c5270b19401e34786b0a00b1a3c30986b0a0070fbc19750018be2007a7ffc0dd02a13fe67fc8c9e9ffb175c7fdc5d90cf53f9e3ce87f90f491d7e7f3875e9ff332bc36b8caa9fef3fdc72541e583ae00b413681e49fef394436b8dea9feb1a3c79a4ff381ba04727f8c09701a11b3604b80c08d971b2c2f186cc9fcf1fe44034ef1831a3bc42c640ff81fe3f9a10bc633042d3fbe06a8259012e0a2a2e9c41f0b4a169c22145d18ba615c42e84fed901e1e061c8878d0f013fae18e8fe990121dde3f587769fcf16b42014fe58d921b1c196855c864f0c9c2ae41a9831606a27f1c3eb0cf53f862d985ca9fbf06440c580be9fbb025c0694fdb83be096400f4fd991f623e40e289109faf00442f9467d8c5e19f27eace730dae37e27e0c2b11f813f4e20c805d08913f4615580d89f9f0b0c1d64fcd8da637c27e5c04702311fce3f989910d42262a3f9c6a30d4e270a3a7c74f0e3f1fcc38f4803900620143d64fc9922e07144974fc78a323f163fd87b18fd61ec27e1c5f30dc61a542c64fc1855e3efe48b894f0386)) (q (ReplayFast.packedGroup 6 0xf2420951e58d463eca8f1c80b0fbe4786276868aa3bf094c13a51dd8cc647528edc59f1f4947661c482e2a3af16c42e751d587b63b6a8e9c3fb0f063a648ce4f2b9e561fd238cc7190fdd14763d8851ca3a3082c80151cf8d7647361ed86f2a3971f9436f51c990024532224c4491275471e897854899931af436e4449999211244d048038a061aec28e88030de5471674c91c387ce46728e0c3e70d763c86790914ca37f1fd48dece9923770f9c37a44498386112449151af83d60c0a8d3c2c3060d3b162be84cc9093183c22047878efe1ffa224c3d91d8a0f3c8d685a922ce212442684031eca469c8d780e9135e0ec43538787132a0b0419e91bb05c6048c09e876d13621dd435f84488f0f3b148d69167234e0f3c2d48f65135e1a9c424884d235e0f648b3813b0762060c03f895106a21e1a8ddc6a7030646ec03f8950a3770d441d882e30ede1e141fd51ad839626ca894c6b902460cd2779c3b71de61baa762d1ad03963b144d94edd85821aa48cb4ec5a35a459c8d691291dba0cec1c183df1d8946e62cd86dd22621baa8d3c3cf0b52100c08289869dbb46b48d383cb237216a476e51b98386248a8dbca290dd9469e89491ad03860f7c19d8923130e0f3c7b285a908060ec44d780e90d4e469c17147a18f4212aa7f4c6c1063a3fa437951b5892612aa8d9c63f0dbd46c62d491af8e76100c01f80af01ee007a8d6ccc91341465e1de9196a357184c21f51a98b52100a8d3c76d1d323afa8d2c6bd0de6451436d51299992268419d81c322ce0f644918f65132a26bc1b7836912a2261c1d886a70f0f18fc1fd91290f0d468e27d85ca8fb33cac3ec51a18a0e039a8cfcef322d9467635d86f2a33703240da51998c2207e28cbc2e30ee246563fd86eaa3270ddc03f8182a32326cc0e28922999333241f382b5136625440e2863f12461bd451a880b135a1f7c279868aa31f14142ae518d8d4e1b728c5c69b060d460e0ff831a9e8b0b0435e81ff06361ddc40487d296531aec35e8b2899930f1c7a291832222332449183e72316201c750918f06e646328c7c2b50c9e26544a8863f069a380a8c6c9b51df6261a8c5c6f30d7a26528c1ccc908220f9c37a91831369462624984dca307201c750918312463b441e185a30d421bb432e8661135e26b42d28681230f419c2665183900e029413f918312463a8439a8ed11df6168c0ce869b130e46160748308a3070f0c4915181821a0c1a8bfc63f0db544862ed9120a2fb13ec2e8517b8d421a8c58a517986b238027a2cf45121145de3ff87bf0b7545d635e91470fa545ce3e986a1100e3a847dd5171869e45be35e87d30d42451a8b6c59b13bd45ae75086a10dcd45a617e86b29e8b07040e389231342332651a8cc89db73d1437a47458e8a1372664c9ad0562036427d80d712ee139c76d8cc8a2cf24ec0e38908a2cb16cc76651638d82458616090c694f30f941f38a78a2bf0f9c3798e9b036545763188450a2b71e9c26d51598926454a8abc6bb1e4145560758198a2a71bd43d384dca2a3166c35086eaa29f1ff43cf84af892612ba8a6c6a11da1452e0898402a2933c7c37551478dba45163898808a2873c7c3e951418efe203289fc7b10a3144f6074913b8b52424a89cc6c10de544de2bd8532a26b16c42e651338b4a17323d5c3e10d7a3c844ef476b8ed61eaa898c7130ff544be3dc880ca25b18c422a47a18f421ffa0fac61503e944ae3fd91298e261b82893cccb1aba06bc691472f8e6a1cba892c0471421448e6a5819519e544862f4866ca23f01140f9511d82461ae4199511b86d6193a88cc60b03e9445e2d48ab2a22b16a40d4511380de114a888c3e906da104a887c1751ffd443648080c911f5442e305803b03ed3ca623e8f288fc715cc29487e2834300fc08f818b03421632754c0671d51076631081d88a431eec3d68520a213037c166509b8a2e426a883c2b503f544163be875d04e9440e02081f6a20310241d650ff88f24392874c61721d143f62da8ea6a1f71a4c16650f980da0c8c10a50f7808a185418081f8a1eb010c21e45578aae3d62879c6170092110a878c78507f943be070850c80f7008c03d50ed81ba0be408e50eb847a0bec0fc50e9809211027f2c0471fc91f5602187d4a1cf0be40fc50e185b24382872c06f1edd438e301842aa1b3189c86c50e18c02079a77cc6031df1437e24a865aa1bb0b0c19950db8432193a86cc4790619435e31a8212a1ab00cc16b81e6a1a70b0c1f78332a1a315c42af50cf8266039a047c06102f2023a866c5a50a6a432e2bd85caa193185c0fc50c79fda1bc2862c1af1279430e01e84810119430630b81f6a17f09fc0fb50bd80c205e404450bb807607ca82bc06520ad42e601e84830119134608283cd0b5e100a265c4cb0aea134285bc5bf0e1a1f2285ac2c3060542ce319821284bf097c2f950b18a62110a857c5e10cd942b604c8262a1573ce47de4da18c46429a65dcda1197542a62d790929b43367426b8d9700ca3682853c6050c95429618f8154840b016c1024da19eb218b46d050a3806e0222850c5a50a69427e2d384c6a13b0404073509b8bfe10b284cc3930671425e01e8609087d4256312864ca0fb018c83e50938792100a848c3ed036d423e16280e6847708ec031808ca11b189482050878b5e069283cc5350b06) (ReplayFast.packedGroup 6 0x2a325b8cb71179208745d94b71844a08ac5d14b6997ae08945de4b479692087c5a34b65845a08845e44b63845208b45a34a8d96a2089c5d947cd827e060218cc31904322eac3e68bc504362eba3e6c21917560c6482e87cd176e08a460c431986322f4a38dc17501110a26308828903ed0c6610c85810b0e06345b2817906321c6c0ee904524f2157c3e68a8d0ff249fc2248b92951b07740c78191010a413c00f821506da4a045c947cd8c521f3238dcb6502f208642c085870e362a34302847d24de3ca2546c3190e3610849398b68909311dc046471b86321c6c18c8b6504322124302864f010a413c325484996ca08644248085253921265b28a8d02f216042c3855d0632063c0c8818d089249fc9338f81254632ea18ccb6502f208640c6808100be018c0328319151a21242244a8d84322ff45d58b86909308645b281790102017c03180650632000c0bd85790b0e4a1493f8b631092024c29b43198b02161c2ae839f074a18146d0909506722e0c5e68bef0b02162c2bc8587031a308c5cd8f790632150c0d78a8c96cb08645d58baf16e22d9410c806300c22dec10f8b7f1b422e0a5b8cb6504322dc45c28bc317e60c8c9514bf3843216042c38b7f043e4a0c5bd4bc38432063c2c08587031a053c5bf821f16f641147a78564970b063c0c6815116fe087c5bd905d17052dc60c7839f074a0634302905316e205443258b850c520ce25c2c37d08222e125d5c03b23e12dc632785810b0e11f42ad4b6596ca2e4c01c818b0b0215e40c68bab0b9a2dc42088bac978318143384bab80722dc45d54bad9f6a23e25b8c15d16e12eae0c6818b1fb12da65f98bc496cb086404482190f9e4a7c032806325422d8c6d08bff00ca2fdc26b900a96c72d8c5e18b6509ae2eac5e04b6596d2087c5b24b638b02162c2bc85871b3a2eb426b8b62a547300c10f8bc497fb2e2410f8b9697872f0c10f8bfca54308648f8529f84320244044848500c64a765e291f117e72ebc10f8c0297572fcc10f8baaa3e30a048f850eb8c2a43aa94dc91d12be02a44c452998496193a94bc03701194a5623a8690a52700dc05f52918556035a939c18f032249ca947d0eb03f20be617c8536a51b0714548528b9286070449552898b460f0c37652879d3e0ff2942d26700ca49fa86bc07121ad49662d19258a50741142af500b8b1616042bc85871ef13db63e98e9b1f5503d63aa879520163db41014001800203d2940c18b031a207441181c3108d49fe5f28c0308be2fba933c60f007a1204933527d890a193a93dc039023d49e60c78191083e00f400f5277935a248c0548964a4eb245c4a980a9128d49ce0ed803b003d49c6314864aa4df42542af4adf95be28f40e28a6a9ebb3d74337526d9d1649ae8de87c6a4d3107c210848aa003063c0c885ef2001499e25c843ea09f063c0c8904ea4cb0c5455752638e9e01e2930c6232039497e1ec83fca4bb02a40cd525b8c1e183429952599dee1bb292bc5ad013e025c2c68399035149560e881d311f1494e0a18149003d49460c385970e19493e2828534a49b107c21184c6a4971f4c7cc85bea4930fc42da814b03751ad62f185d70d69491e24784890c4e3d62922c3f1026e06da921c5b5027206e28f9c5b5027206ea8d6c3f1028e06da8b3c0b703551cfe2c1857d0abd09de39f85be84e709dc1c28272965b24840e2893888932cb42249166a3230f9c8f94449a32224ec22491ad134140b68168302a4830ecc8ef523f820e4152903c3cd240d3e962c991771f4948f634084faa47704f40c14ec787620d54763518d8de645148c652398cca48de27391d4a31b0d548c652358d763baa919c7b5244f3a848a64449927646442249227246316a476f522f8d4e16644014ee98d76140c249859922821bca596d19113410b8635183c10cc61ba43fd87fd0ee21d841704b0b87f62b6e74786f28893464449d844915b60f6480d898712ca3ba44da4adb95b62c2c59686630d463ecc3fe87df201e138c344522d8b6248ae37d85cca453168c3d54feb8fa61af47f552279246070c4d052258d461a9c59c476d8eea1db2758ceb10ded485e05281a2a3df16544ef5191a3de24ec22492172321488e1f582b6a32346444da522183c60d6431f84111b0d46468c883c9034e26cc4b289af243f16541e091510ffe48763df921b89da16ea90bc449127647bc4b289b50cc60f0490b83c9034e16a4201810522f646fc3745217a42e26d290cc0390119485e224893b12ca248c90ad1bf1dc947d61f386c123e9484e1e28373082501a6034820ea423202c8dd520f84a64832695c63f0d0d335669581af19a9147628e87faa41b032414b47198e321b82905ce9924130f8c37a42e78772078c1ac82e69d2f3a5c37a5207820a068a902c661240713cc76d51f18c2207da3b5c0c9052e1dac26e518b81d2462a8f7c44923de47c44b251efa3de112449d8909039226cc1e485a912ca26d41e091bf22a21ba44d786a32296261a900d1bf0dd947fe2cf86eca20b094c88251618d7a45828fec697221147be8f7893aa3f70f142094d2d835e34b28fcc6bb0fd23b428fbc6dd228a1bca8fac12b0dee47ce74d81b48ebb1df43ae8270a3db47b414b51f18cc626d28f7c9090382248a8f6c7470ed147ae78f9150a3d3169489a42e183c609c41c782e0a3cf))) (q (q (ReplayFast.packedGroup 6 0x46129c6c3b71d254e2e2829389885e3d6a3f7c60d0cdd1de63bc87eea70f1f7c3435385a0221ba29c1c30326ca07da9c0c05f1fb91e463728790a6ff14142d5842f0a654be62f0866ea56b051c0a0801e9eff0b0c97c4c398dc64ad261ac5ab1efd30ce61c8c35043e30ca9bec00301a94dee0028088a6f3428c01b800d0179459e2d783cd22cd4dde3478f3f0d5d4dd6285858c83db0f3408781eca6e74d4c3c1537187660ffa9b7c74326db1cc40b852bda1620f340c585af09a21e3433b92bd22a94dae36090d50a0604a48e353699e3e4c72881d36522060c0a88ec3e722394d9e3fa9150a23b3a7474c911ca6cb0c0c30a8306a6c70fc419853618f3a1ebc256856d0a314a061619280a6bf0f048a8535d807204629adc80d0e8e2f129acce9917f94d5e0a59338a6ab0f6c1ff53539d32442a9a8c05f01114d3e5148ed09d670f94759429787ca0a5a9a6c3ed1d4d131e2d584c6a39303b48e44c578c621b22627c6bf0a0604ac2a44c3f989e30fc1148c56a69715c429a472f8b0a15dc29a41738e5e05ca9a3c59d268d4d262ce83b5268f03b40cc53458276474275fc3dd1d7d4d0e2f285eb0cf14d061f68412a5db1ae409192eca633189498c86c8a67f15f405780a2a67b1af4707533b87863b82975c3e725d646ea99cc2c3065d4b961e185a325c94c560529314a66f06ec0338ea6a66b0f2c08780b503454cce04490a30072068a998c7f5265f3a6486a532d8d5e0c12188c061029d0a3e188828ea6571af48af53298dfa359a993c037011532366468c5aa4bb16b492e53258c4a1b228e4c3c31dc21cf48e453238c7a1a2a990c50d0b194c7e1f390d502564baa98ec3e523394c6e37c8412a633176c32550c7858a0eb2147c3dd062a0a3c86353178e8e203437b53158e2e2eaa989c06102a94c4603190b2a61f018c10a5283a5062002986c12506394a562d69294a617048c19c53098b3e129c3764c8d989a087c64652bf81d24afa983c2c506094c161c78296a6070edc3755301869210043c18e9907b63afa97fc10d06114bf61b487cc9d870f6c1a48ec2a5f72b6c1fe41ed83da0c0a97cc20717793b0e76183fca5ef15cc2ae52f5808614d2979c05f00ce05fa978c25d07594bbe09e844d0ac14bb65fe92eb9d3606c288ecbfd223a06c2974c35d08014b9e0f092c2a5cb1bb479b8baaa5c7048c1994ec58ae23b12970c6e504b60eb283fc78307fd04d609a907ea5bf017c04641ab817606aa96ec65d0dd11dd63ba876503fe0d1414852db830a4b660c0806101193b8e0c782c51dc54b5e2d183c325ae0662963c0cf258d46e635091b8a2cf043c8b352d79e6e3b4239cc7610e710a468c1838f05213fc67f880030d994b56753809725594b4e3578306a5a303f4087801ea54316ac95052cf8f0a1002966c01901a54b2e92981baa5930e8c1cb8304a58f033400f4ef183763bc40aa52c5860a0c1c02281f695d7198c57552c3858a007a933c5ab085e499c29951ed9f520f8c8f641ab8b5e06aa960c42f021a3d6a95fc69b06154a76086929ca57b03f400f52bb892a125c13152b988064ae40d4425f9e1a097c1d652b9807e030295bc1a9080600fc36652b5858e0eb2959c421090d46c68d8830aa5630eb4786825b0be54abe9438faaa55b06ec75392ab80ce0352954c01502a94a9e3308d6ca0ef123c83b8486a54b018c10752a3871e0a4a950c42f098d4a7e04e8262a53b10bc29c42e985d20eb294ac1130355308e2d68c22a1bf096c86f52859da203a434d8538a5071e2c1ff528187e20eb2920c761248142fe02090bea1630f34858526f825606c2933c583098d49761e58113017606aa8ffc66123fd495e0868538a3630e8c14551a58516095c15d518b820a0f340d55155879a100a8a5c3e51db51f8e2c187e2a2730f848d2510f8316495a33bc0050ced442e1f286f4a1f7182494a42e186b20b82871c3bb22a93be60168ef8a14b038c8524fb5877e3ed286ac3e122712eae1e18baa83b300d4871405d80ba076284dc0332135155e3168556a183018488750b18b5a452a84bc3ed0e492a161db8a849fab3f5436886d51bed1e360c5878c837b06340de4ba78792069a178c2f1174d2e8e3098ba2a12b01248605045848a442a821c483212d1fe603887f88bfb01242fe500387ce3a7474c9002a0170fb48f9500397fa06c435c81230abd3f662c98fd789e617027dac5a124b93d5e2d985cc9e5316841fe8ef524b9308e20181a9012e3d825ffc11103552ff61f386f297ef0f0c2d187351d4206648c58ed097e7166c07683c303312f5e103900297a70f6c35d8adb16b92f261e791b096bb0d7c2004b5b96ba2d6c2c64121824206c2015c3cd034d000604a802b00012f1609381b0978716fc7cc86f2977b04dc1f8832e97673a9c2244baf876e45425d5c5a30335130601d823f23e112d625a84c10b192e9e06f90fa9747011c8584b9b8c1a410a5c2c1c1039224aa5c1c23d060d2dfe01a86031f712dee0098fd68e431c843a849cb83a2072c4e549d3838a274a5b8c60321a92da65b4890301da24725b4c0f301de23e25b2cf570dd90a26020828896c7104437d4b51809247c25a5c287097e030a546cb4b151a2dea5a5cb4b16c62d425a4cb6516a22d241118b4a968f2dc45a38b5096cb2d945b44b7b97ae08ac5d34a8d845a) (ReplayFast.packedGroup 6 0x3cde79b91daa8c70f645e24fff80da3ffaa30d1db12c5517e5d192c888af01bc22b545d801a000c05e545b864a156a130c2610cb5010e021843ca88350fc633944118f551661cd8393060903062e18fa30801005600a80070181515e40b81d3108d51561ed8f9ca8a702741d64cfb8b2a165c4964ca999f606546545451800e0b140809382a52b0f3494a4b858b722e1284ec5072139513e2838158a89b073c40e544b88da3862940c18d250113be42a84ef109951269688402a88f2fdc3e45445884a17bc2f286c90ac950fea1f8e1d08c238caa21d43f18ce510622f8c6ca87f119c2368e10a6ab0edc9aa50cf8a16433aa1ec13f267150ee7bb843b0e16184c1844675a496265a2b1c60d0ac619d2a1cd2c50bc61abaa1bc6070c160c12a1ac1230ab950ce3048440a8630f6c941542fa1e60c12021c04900852e165c288fb039e24525c2cb85038a23e2a16c7130dbd3ca61df8f28a64323f40e4892e858f0b141d382c7264150ae29a85370d5a10fa958c375021a3a2284ec2c52139433e16290cea51b0f641ff502d8b2a164c4de4db7934207444914d87929e074448b4d7d87964ac26bac6ab0a6d31567178e4b08ce31d2515ca2b251a294a515c1cb03a228aa4e9cba30609272e4e589d3139627740e78a269397074c4e549d38392274a623c60f087531061e5902c94830ed41d983b7148130fe032803b011909de13b81b085e700ec96f42e985e60ba2116cc47045a310410f822b187d08b6623822d044630fa620cc41044a35d2623cc4718aa086c1138c3e98ab36dc10e8c60988f361c6be8221188d3116a158c45043e08ac62a4c45988a08946bd542b9b3e31ec10e8dc8a4ab495449081cf120d50a630986ae80870f2c021804723612cb659681d103962452a13d26f132550962ca859316614fe69fc8534a8470f340c592c39e1a4b0c1d654218bc6175c357532d83b607849965283876e4a0c981532d8be2177c9964ef7975e0edc77b518387ba460a5a0c5950b2616445a0541fa83e07240e98938a83f23ec0e58906a6cb0c1c34792d3a6ca4b4aa0ec3491209506e1db91b8a8330d3c4c952a9801a4aa2a0bc00f0006047aa0ac12b03693bd67da8ef526e1474e1ed91d28ebf477c3af910aa55f071c957476d8eda0b8aa09c1ff1bb94e4e9c989dea70f4e1c40553f58d4e44e27fdcfbd0c463fea50ac6a714294dbe093936f17894ed68858f1f23fd447e35193b4a02b0b049fa4b45a02a447c0d14b218c2a1ac258ecb1d168a2c8258ec6a316394fbe2d681a881a34fbc06885f2a82302d408181a28d2f0cac34b537b80be4dec069537d800a4df2952c0050006034a5bdc03b011103465bd801901a11a5e07182cd8d2e0b32951c1ff069a4a8c8c1417d841e4a94036817c834b16bc08181a4a79b04c49e6540f9d924352514c3b7067a45b451487f6a81b451436f4eaf8d4644e214aceaf0529502e8a1916ca2c7094c8b15409a6623b92a03c12b1fd147ee1b891faa80b04f402f81829e8b0cfc1f28f44a59716d496541ab879e06aaa01c3b11d252ffe2d683cf016a2ffa911c5b520612c763508b1c8f03488c20942678772099c16c82d10f0150061529244a7e3198c9f853ff8cc62a129fec78326e1069605b81a4a7f70edc37653f980861b329fbd0590d1e4efa7e1c6311f854fce35d8e768e873eac3a1877727e54fd612983b907214fce35e930ca7e31a8c374530d85820d04986535b87ce4d6c8ce53c59d4247fa976c3ef040e0f9c5eb92ed06612d0e1f4836b08252bc65758b430cca2bc2575c66115d53b869e28ee0a7d316ac26793e9099928561dd8a1527854fbe00b801101a118ee31d868aa7db1afc36e53eb802a003c06a53e9885e13fa5a2c6a716891a4e34986b0a7cf00fc08b46998d32142c16652af87ce4aba165c2cb06614f9623d808aa7c747cc36553e1802a001c05f53df802a02fa9eec6a90b3603bc8cb53db87624cf29ecc3b507fd3c8e7918782a7af0ef48ff53d5a7863cdc8b653d386a60fe487153cb871e0afc9e54a1581e628529e7c1291fd14ee6164833285ab1fd439983bb1dc20b547684fb98b464ee2387c70f1f714cf61ed93ce8d4b09ac3be469f86924cf22eac69f0d4a17529e8c6270be54db69b68736a79f0d541fe42db87860b6a9e6c2c917ad458e1ee9162a7970cc40fe8292a10b0e3c168826e9fd30f847f447818f0220043744f5d8c1a3d7214ec60b03f10a6614e9084852b0a641c58294a793455c77d53c78c0e192c2f186b0a7734ee477d42db8e6a3a8477082db1da14f1616e8ed0a7870eec2ce80f303314f0635c855ea4df0f7c93753bf8bae1ac29dec0e30599432602490c8a777181c3584a15942a0b8a9dcc7ff0e2e438a9dbc007001e02229dac5a3232d4ece23d855ca763010401f8302a75f3a6437753ada6b21e0a9d5c3db0de92e0e5c1830a84eb0ecc13a4f7f86ea3dfa9d4c00302314e9e006800301814e9600c800b01794e8e1f381b0a74318fc89c41b387ce06ca7adc6bd1e61045621c81151eb54e6e1f9939aa73f16ac26785830a753c8e1ed8f22a73b49141528bbca2070f34881539ba666033c03081b6a7334e0c01d830283b3116c0ec5103820a440c90353958c7e4e548a853979f624ce29cac6a122554e4e2b38548a723112c246538f84ba02c478951858d36)) (q (ReplayFast.packedGroup 6 0x1be460d4b8f992e306c20f85c50b8e2e3c5c68eee992f107c6a448bf8bca17bc3634245848a2132264c3db07f9091692c84e3083e108424384890bca17743258087049a091443384e3032617ac2ee801d001617bc00c8fc302321abc18484c90cda02fc64b88e727aa22fa264c5a70991325e8d5841f192e129c6a64c97883e325a92cc4e3083e4a143e487351d42493492c8bab1da24a24052865d09961a8447352858b4616fa92cc3c30e6a3a849848baaa49b1cd47509285267546ae25284a325c943de39a8ea12676145c7684fc3883e10942d28fc30a6a431634d80e925ad3f0e20f842529251326211841f249a132432e8c29814a4b9260dc41f1a9d2fae2eb85e10ce12f8e282934b231d18ae1e086630b2a1bb22fdc3c9184514c68b293e28a571834803402f8bf600ba27ccd5d1aaa118c6a842fb8a6a46ac29b42f98daa38ea049c4b90c1a10ec29585250caa171427c402585f200945fd407d8d021732012c09317c600943408c14804b009403e853121920beca5b8f7708fe3014a5f862b181901f601285310c2e15dc2c2807d21ce14dca598be38df230525aac23d180901f65ea853116aa11fc03e8c0496ab14c40498f771f86301403e90f717c51e561e1925885f30be429894b7004a2d443ca8c2117b6188c31594c5182d1e5629884e327a2306c87942f997d6138c29894b705f21e54241862316a91e56271857f0aee172c29884e327a243cc60d94b70df21e543158c2918392fae03a84e30a6252dc17c909b091a18b45f5509b8c46303260dc5310c2e012401285770b0a4a3a5f5c68318351e5637c8c248e37074ca44462180c21c6a298c53117e243b4606402f805e530a298c53117d6431436b8bd48a634a2c2228093004a1b8c2bf858517ce30442988c0f0c422dcc87385d70d8e0c9c3644621888a1b8c2c2857f0fc22f1c84d878f0f2a188429f89e718192fae607861517d54a2ea5d90c4a1cf011487350f78d021be2862cc051f87182c0128fbd18192fd6436866110a92fae01286e321ee1cbc3574b818dca19b2049d4c11702024c7e1932517e92e067e18093169e119c5f84b6b970a4a2c4884b61a83e24444d481c71285184692a89111352073449540939f86009401d8093053a432430894bd17e918467e180250126432401d829d03f218440f983a1296a017c2bf8061037e16242bb827f099e2fac22f8c1716d62e045b084a9218a2e625f5d4bd17d50be69e88f76812752d41d0806100c600941d394c701260cec1978bc716fa0c4c111894c81273f0c22d85770b0a52f45ea90e901260be2a63cc052983116c012864ea96b00ec22d802501194f4601285890aee2d447e984cc9f874f44a5a8be71f8652ee36894bb0a62303a7e1c57f0842076c2bb86e50b120eac30b8fc3182152d69e8846d08b62d3c0128c3ea7a330140ed860b02d943b6372862d0cf1315e33c8c20847b01f45ea4025846208f4012471d808a43b230cc6e318ad14c637182fb1641009601294c082db1b94371842127a100960128bd50dc61b5c60786150d5e2c84180872e81eb10847e1402597aa52d4a63802500fb1b5c6074025804a14c4a644025978e05b42338055296e186410c86d516e63044012807d01ea1c72a64c6170dc61aba0b6c16d16e5531e11f8b4ea98b1b5473554b597aa2fc42bf861703b6107c2bb86e50b120eac7e194b4a98712a421554c184823012011c02300f14c966028467169d233e35d88ce952b2d3c5f8846117cd29663719324945b157436549cb965a250c4d481c3125520164e58805145a071c0e08a58945b2a540e68a2c98532f8c36a8c28a97f52d45ea54bd97e2117c5f354bb8daa2f52a5cc5d70d8d52de37286e303b6107c30b85f2a96b1b5460854b3a1d213dc879423980c608e4046525b8b4a496aa58c6131d4952be08c9213023d2d96279866116c952b63328663137952ae1e481a29a6730cc11582251a6552a61f293171f5152261ed85952911529e2c885bea94b0f043318b64a94706ec22454a18b660fb40dd479780c200e43cb549f8aaa4572a4ec2d705b2342aa4dc49509993f4e13f90948c4318847e95499806a07a2a4bc3db15b64d52a4ac5ab099d524e2d2853298a7086c629549187924fbaa47c5830aea14caa46c5b1231d522e2d58532847700e411d53a9801e4ea2965c3c528b2104a555c6651555496e299857b0b9946c61f692ca84ef04941ef82769d4b169475241eb879607ac8d84655a4b619b43728654a79f0b049e75489876e16fc5e187c90fa23a843c593030da60ff2a43c2c306d246021c3c6a10b3e140c7d087c70f921ebc75085190dd61b9c1c384a10f751a262768e8b0d1252163ef87ca8fdb0f6c78b47b98f721fb2a41c5b90e0152063138450a67b170c7d1933ca8ff247c9248928a8fb3e642e1547b92423c8e35d83b11e464cf2a3cc3b128ef0d548e94fed84a63fb488551ed819247b228ed16d0d521472a3ac3bb033106d61f381b4a8e70f945e14677831619daa31c1c728c550561ef9414a79b0dbc9e6547187924d02a37c5a51ead155e0378556a2c30f848b04b658b2a2d928c6c3db23192bce1f08af2a19f0ed48674f9b9f3616faa36cc6708d231eaa35c3051fca0c0aa34c3c10dd5519e8ed8a3ca19f0fe40cd489781f2433a448c8910d42225aa32c6130885) (ReplayFast.packedGroup 6 0x100c08e86f909fe0f2400c801306e22d0ca38814e8bcb006427e84bc8b6f0f9c5e2414f8bca17bc364814e802717942ee8013001602249344423991a08741158dd6883f16b40c58c251dde085400c88670bca17bc20f927f0b6a1b1c9a1885f08431aec737441fa68635820a7c421003a004c0a785610b6d085621185e50026107c2f58215042517ae20f900b0bca17bc33886c70bd51e3e1a68df88e0f1f4c367cf991f4119c620f900b119e17942f786cf268639ba2f5c36d026e0cd210ac5e50026500410a441f8032219c41180190bca1774211864b0bd617bc1e48fc30cde1be488886c90f02107c2d788b11cd639e43688e80883f108420f840302f61c1c24584491169108e2118ba70792006443386f922221e3c338482f87ca3fb2211c01910ce4c949d283770bca177400e800b0bde1be441183ed20164d0490986c7072a1ac438388ef109a08dc7448331295e233c21188b11cd5208e411802f805e207234ed1770c5513be0bc8560897b13bc34e84bc8ce321b442d9173107d13be2778c25105e4a2c8a7801910ce49fc2da84ed2686217c45f8670905f006443384ed2686356a338c6bb1cb513be00c8867105e13bc41785e50bba19c432686710496107c45788e11c361084718882f18ee118442648e18bd62f04338c5eb0bba19c4457882f0842107c7188e1b1cae117c42648af905e1c1c457866511c120be20f92b30bba1794325939f056621544178835278b19948a5539f803213b4433534b8df24442612c0190df24d0c61253258bd61774337518d9e3e476a742c59b0a0603bc28e4e7d87e206ea707c6bb231914ee00c8866884b107c21281070a7535ce1e0920091df23bc6b98e7d0da6380a6b9c6d10dae383a477ce0d1d0a1b5473d48b59ae635ac3688d70916322c445a866511dd108e211841f29294c260e88846919f1af446752e5856207da966c3810dd949a63259268a51f3a84373469d8842107c34e51aba356211a945c5eb0bba107c9d2866f0995208e40e81c510451a7624485e50bba108420f869d090d4a161db91fe9d3f518c74f925ea4ff208c0e48816a4b34f143c2524d85864e0a017c02f10d905ce9a380ed02e546ae0e588229f473e8c1fe519fa2ee277a8a7c18b0b5e3bba87ec365082543de07581709f8717742f78f9b8d6242c43574f3789ce453a78ec4210b6a04e492494449cdb16746ddc6a71dd935be0cc87350f0a1322257c4e7095d13e627c87829ab3277c6a6d3530fe914ee2d6853a97eb0f145fa4d498d7a0d340ff8dba992f1aec78e8bfc98370ef48cf4bf585860d941834bef85860d945cfc3e9065d2e662728fa4971f0f947cd4b8d8de623967cc85ba91c70d748e948118cf6308233cc5810b9900662f585e50cf2006440885dd0cda239447185c517ea30346038eee91cb171c471cbf51cfd204640880188d3b021c32540198842107c34e8489003217742f2824b0c951a7634e8018904f16c42ad4019897a0064210841f090e13dc423885510da0edc8ff87f509f33a649d544bd8e0e213200cc01909f2174441388e30b660fb42e68413097a0f1c43688b11cd9238e41384f90ba2138c41183e717ea3b6a413c4f90ba220463838b8c89f31c1c210841f09f2169c3408fe1090e2e3a27cc7070bd6177421085ef083e19b4408848711ca238427c866108923f842d286af11c61a8473448118bd61774336882710222fd460348b18cc2198c4584b8f91ca112427c48278bd617743368bf51811034e20885d080331c1c21080130016107c00c884d0916091c85e88272942034c411863f224d2e3627b884c96b30b04a0348e78b6215723a1c3df0e8522461f690fc897b17ac2ee84bd0cd922362d485cc8e0f1c1c20f889116b2239c125888c91cf2244383824b171a107c210927f16b2116c473845f171d239e5c6841f084249fc22d88e71cc92e4e1f991f2972315c42014b8f883e13fc4088e26971b108420f94bd18092d66210841f1c22116c2f285dd16b238bc23486491c652d662108bf117de116c71e88e7902213fa448c00b0026116c0468706911b223470c845f1c952236231845d1c391c1e20f8421111a1c1ca1f488d883e108422d85e50bba510c3248c7a8f1f21b4331882e89f300bc2f585dd09f21e3c2d385a90cda223433084e71ab11e3e27c8d550bd617947f086790f1e135c65c80132599222635d8d648f431aec73544f9805e13e43d085eb0bca222433c8b9c911317ac2f28679102235ba3d0c5eb0bba002c20f801903162e3444487a109ee02fc446866d16b212a460347a1831616042ee85ef0d6e22443578b9e89f31e844738b9309f1239e2108b9108be1c1c5cc44f99ace2044210870709f1204621184250b8a171c2c647a1883e352a017c41f1a9600bc3c7845f0e0e35723c7c4211aa11c1e22d869d8bca1774324465f85860f2c8d7463b9e6e3ed22ffc369287917062d187a1251110563ef8684805f1054017885a882b17bc01785dd0d5e1a846b1402f9f8600bc433424587e606ea017c2450b46170460d88e7171e091420f87c90f961cd475090f70fbe4cec5d58ed1251203a4052802f0d3617fc32e878f273e197c40884150d3a18ec3834c1b971e306c3e487351d422eac2549288983709142d185c091cf09142d185c1171e107c3e490f7249a239a5c7c245171e)))) (q (q (q (ReplayFast.packedGroup 6 0x34a40af8d0291833a848f7489d87b20f5444e48b7a676223e0748ea4910b497c3c187851d3a1cd49a48fab119521be442886f10f92216442888f118121e643c88b7118e0d4c43a509b8b2a51a2814c25322c1234635e88d099bb426c615c6a3205121ce43486a3106d21be43980f310dd055e0ab8c5f02d630aa0abc15702d233b2616cc2d02c605a466e4c2d985605746164ee182de058c688488f81d6223a747c1dd0022006c0f0815126c6055269ece8f0fed34ce2d39186986734cc6198d3d043a34e269dc1231fd10b6669d8d4705ae0b6269ac7351d420b6c7708d34a167002400d85a50b52047a5cfc1dd03c22e7a7c1c5e700223e0a16cc2d925ad221607680ef11093e6e27b85c89173210c0e1881890f322e41a0833d10f122e6439834711712f4e27b85d091d3177c2f88f9a91ab16542df487b90f623a45e988d4a137231435388f4a0531a844604fed89ce46227edc6bd133937ce6f986d31cd13f0ea5689670cc225ba05fc00d000602fa76ac12b06861afc1ef8ed49f334a1c0d84f8b858647427b0c5a5085e3d4c2c185349ebf0434752430785860da41834f1da03e1a0422984471c753be62cd870c9ddf12b42b6851a9d530fcc3924e9f87e62fea744d3730fed39e60d78cc09cb71a9c4014dd7a2da3d247d04da18c0e3d42656c3c90b52445465684029afb3a9c99b8ab09adf0f6c0e6835f233a3a3c25e44d389a61c3440386ee995b52845e49096984b0edc8db83fe98470ed46b74c1581d21cd499d4c0f8b6606f2606c3db039a0ec42d193d297f716cc392800b037501ee1af83b7038e3a7a03cc46b00f5013e027816f00f12fc61258da097cf0214040801e9793025c01f800a978f3a9c1c981a8978301ac22946538ca618b42f94023809e008a5d8c3b72519000699d800117552ea62d890808017002c75445fb801617ea5d2c00b23612dfe005944896fb002c6be4b6780164b9a5adc00b25852c6e0059422960f002c9684adf80164ad209ac00b02692b5600592bc9583002c963425f8016097a558c00b18452a860058bc8952b002c9394a738016494a477c00b1ebd23860058f60917f002c7ed45f3801617ca00fc00b003d014602888be8fc33d8c2f0849a8fab333426b8e368e43140c28ec59b0a39083e01e843c812742cc199820e806300c439089ed01260816371857f0b0a1f84a5f40939d7a00c6390863913da30540128a950062093c55888ef178e2f541028b4f004a0ea42c483ab073215fc2bb83a70b0a11b45d88c0f17ce184c7f280930faa0c0c5b98c0905162d6c16b826d154108160128639049e2d3c01283a707321a6c1828a9508ce2ec45f8802714e64384470874d20c21d541028b7c9563305437c87210c7227b40128031049e2a545618c150dca15fc2bb85cb0d022b043308c090cda183411e4a95804a2ac454a8ba8956300941148223174928b6896855c8c3315fc2c28619145900c639089ed004a0e642bb83a70b0a2ac401888b506061fbca5f49f18dc615dc2c286b10d66184c29a47ef8d66401429a403195a62a5437285890afe0e842bb83a70b0a0cbc5ea8bc716fa0c4c10287571eea00c45b98fe517ce2dfc13287ef181207945ad81bb172a11244f894bd035e01947ee8b6695a700945d84ab193da08f43904a958452087c5df4721980a4a643904a7397aa0b6460748e1874e0e841988bd5178e23846084a5994b2198c3308ad294b32c6c3328ad48e431c845a748e184364992390c025176230144f6864f046e08644708a730e422964608872114b2303c1d383a1066200941cc830517aa2f1c16c8315160d29661d083a720c20cbc52c4721804e2f546078bf1172a438402a816f0e4129ce602909b1d95238660289ed0c9e086401286e307320e9c4708a9514e63f9418193ba94e7009c5ea8c0f17e22e5451fd0e100aa28f60b7926291c3301460a86e511c23032510c347255d1c7e93190e080f73be438f807a93e3198c54749ed96c63052477cb4f08de2fea470c6270cf61bec159864e919f1b8c31286c6917f059c03c48b5807201840ba808a916348948bd8b18915f141429943a387460e5c181485590aa2b7c51f81c314e521b60f1827290cf219c4f8835513d9219e1ad835f1561217e003902890b71a3c16544a5894a216c65384a31941216e25384a91c3112967268cad094a387a42ac855038a072c51e485594420744535484d820a46ba40ed10b1d363ea2212c3b1267900661b490d280170064212800b26511f462a18d508ce316fc3e385ef9d32473a29dc5bf0fa21e2c9ec44258032219c33885ef07b6002c8d5853b1e3a217c212885b233a201c7508baf10d917be005801910ce4c2440e4425a16210922eec6bb108d109629d85dd0bde1ac421248478b2220fe2dd93af0f8d205e350859b100514ee40b853a906b029413948178016211c40b948910d9208e2c8926c902f002ca2b46718016211a264c4f50bd512f61da84c880170064433800b10aa164c9cf84bd0ce1002e9cf800b0032219c51a8cfb056219c641a85eb91ca442a009c3e9002517961b28f8a897b0ac4005421587ca3e72017c8e50fa5002e00582150032219c017944d102d00be005802e883f16ec7cc8fa6829f0e0437a401d877e4d1a009c36521b9002e20f83c9042a12f46128019003a002c2f285af229e) (ReplayFast.packedGroup 6 0x20dc408882511360ac42f685e703ba076c33d8b5b1e1a2f745e6821b176d2d6e5bf8bdf04362f3a44dc8690bda177c337882b0cc6078c6038bb51e19204643485ed0bce177c15982b50cde20ac3318c0710223c32147c409081e21a42f685e70bbe077400481df0022005c147866f1056198c6038b5b176a2f6c5e5821b104a0acc408428f8812103c2f685e70012077c0088017056a0ac433d828f17ba2f7c5ad428f906220940f081db060617b42f3867b051e07fc10d8221107631243108b9e851f077400481df0022005c5e68bcf16b5034643485ed0bce177c0ee85f121660f14209889b07d20fb41f5883b103e034441881891bb6336c70581ff051e20941e082b5105542ce43485ed0bbe42cc41282b50cde20ac33185df0be21ac44398e80a16720dc2f385df0432192c31f83591c054216434883710e640761aa8ef29fd32a1441b4fe3a2522ff27d1c167186d3e0e84a80450a713ca67a7945a9de31aeca06919c9d6301bc7ac470581b6015c3824b91972206ea74dc61721cd3a3e0c28b768caf026c25986569cdb165435187e913bd131e27b84c69adf0db43654cdd800e000c0aa4c6f89da170a3bac3dd0ee931460e787ea988f03cc7364c2b86824f3a3f1c57b0fc530562d291d68c4300e431045e587d21792457c5a5115d1c760bb871c9777092c93e4b818c0a2e02301c60329312ee633490de976b00945da4b7f804a2ee2136c0251775099e136826696f30d0c8a34b77a66e3bc256dc3dd25450e261c493ca942b0ee48b14043988e010a47bc3cd16fd0b1e1d282c691eb0ee49f848f187064212468c3e51d611f8e2c387e285d3009417448cd87be4c3245cd1bd0f0522de8e287c6916716544ad48ab8a0e14d2453cfa30b7d2296421881900360744431489f87de20ea43cc8791172006c44f48a3a65a044c181489d82460b047f4489b8bda179c7f148858692474a441c1c510ff33ec936467f8cfe482243eca3510a121ee31e8f5a90f3207c43181cb108521d62738eda90e3314410f8c6e90df05e42af44bd876a16840cc43d190161f7c69542f7a21607fc14a42f5a70e46ea047cd350f09006e43d808f10320bd4434801b11e2076c45282f706be0d2443a42f783ba076c17b8c2b07b6233217bc3f126ad006e25e886905ea21ec047881907ea177c004801b0be21ac408b83d105ee3a9443c8cdd10de2ddc5bc92d71e1a0fc461544bd90d221ec047881907ea177c004801b0be212f443886b1022e21e47528cdd10de4b5c9248c2a90e321a417a887b103223c46b744bd90d20bd443d808f10320bdc4598d6f07a60f540e68c2b10fe052c43a42f78bbe002400d85f10d62045c7528cdd11ed0bd644e833b10f6023c40c85df0012006c2f88adb11362064047887b113a2b6c19d83b5097a0bd4441887107b2497c77b88cb0f0a21f434d88b685eb0f6c40c808f10f6227456d83b506760ff43c184bd0d7216c444285052006229c45582f505ee3a92442c819076a0ff43c18e9d07f221ec2ef81dd0012006c2f881e103b6046435788a306164e8c1c9930b110912f640c808f10f6227456d8a1506760f6c25e83f90f0a3a8446888ab05ea0bdc752914e91a31ae446888f50296488a56dc1cd185628569249186913b21ec40c889d11e3073440948c587a63c32447c69b111d227619d881907b62b6c25e489b8d62045c7528c1510de23d42ce8c2290f7023c40c85e70be223c443d889b06d222742d28505021a14d436485a5226e2ea244ec08f10f62064478889b06d2227419d83b507fa1e14750914e913b0f4c8f9889c91370cec2ef85f10d623a3c66e83b5113623d446583d307b247cc451489b876a226c46293c3142a1cd41c490f091370ed446593d507a60f648f9889a9d1f16c42d288af1d4a05dc8c78f830d6d21ee478887b1d1e21ec04788f10bbe17c435885b10bce002400d8e9b0496061408f90b3115e407435b4e9b8bbe17c435886509d1f177c2f886b10bce192c32848b78e6a22da43dc8f1011e20641da81dd10f60e4ca1e91f3113a3a6c74788a69d370774047887b072650f48f9889d11e220640ed88cd8b460ed41ff88cd25053a3e1ff878311a24d62478c08f0b620fd42f385f111e2459409c86c90abe15cc91548f191e220626b7c3cb118530ae0e681c310e13056615886f25ad23de4378cee8cf315e433c48f18386207a466c69b0f0a305418448c383c2076c18290c5060522ce2d181e103b60f2c182869b1de522961ed83b50b462292455c3db076a07840ed85a311964afc61148a591964614611487f839a070c43885b30375023e40c88cd07b617c42f386c703ba0784047833b06aa0cd419881231d1e0e4c1f8887b1136230c0e1919d1d364e8a43dc1e103b64372047c3db011e23dc6b7919d1106203c8b2878b114e19360e184bc811f0f6c2f885e70d8e0ed41fa85df03ba00240f081db0b463b2443f8ef71196308c86788f10d361a8c07480a511860c24185836906ce0e4c1e588ab067222cc794887b1ec2023c3268c3290ff07340e1887f22ca2292764c3b523a523364668349107523361ed8ec9233a1f4c4664ec987b620641da8ec8a30f1af443a514f90d2453442b51379f06409286ec303021a4cb260dc3551835434e35b85a5226d340e16093dc91974d3c1fe43f9876a0fe49a448c7990a)) (q (ReplayFast.packedGroup 6 0x10e62f6801f087214d22a3c4eb0a8d2c6e018858c8a8f106420d8546960f114422985d7000610fa56fc43f115d2b062ae8aa18c620c32415c3cf0e7602bc20180b5105529ce20b841d22da1aa47e3484b8176212a503c6a306aa167c77948f39a9635748238d5091af00f4032808a918b13c442548c38832106c273915b0de9226e27384da910f107420d88c48b83105c20d85c08eff0ed43f643f9839a0fe205dc0bb09ee221c1fa877e817702ec43547b5885e226c34d9267291e19746148fac8f0f1c343da40bb817620842d987870d6e21623c3c0bb104240ec40d85a3030e221c20e841b0f0e2eba456c8c310b1221e43588ad082e106c44384e309ee1704429488791ae21ac2d988ad0d6e221c42c48eb89ce454a46bc0bb104122b605d8821108a206440d48938d361bb432e9266910f168c20b841d229a1a847e345cf8b6616a42e744ab882e106420d88a90b3e19842558fe709b5148620c841b0a411dfe20c841b108a29cc2a3d15b27551486273915b237502ee435877f110e16a405d88930a8e062429091bb11e6201c55088a30b3e23aa449c5b1204a236c2718a0710a5221e56081890a8e224c2d891bb100e228c2cf88db1115151e20c889f0a8d1ed6403919c81772b040c4841d083603a43da8b0716364e8c3a08ea11df2228c2cf80bb076e0f641af8f988177221c46c8adf11ae13dc2179389017614e42c188ad0d364a841e092dc9637071c4224b0781d22b0489d881a8f6b105c20c815d02be35443da8d4a95bf23647b088d695ab0edc92f4ac18312107420d81c10b461eec38687330e824cec5d581c1274603a420b841902be448c6a887b588ee30da2a3c189083a106c38687b50a8d2ac62d38f9a8a43105c20e841b0b361a842904aa1946a236c2be84f7216210bc9508f5d21a52a168dd8189100e228c2d1881a94e7139c4294a078312105c20e841b0b3e1eec3cd8661095523a63dd936691b7169c7b348c5a2821bd23bfc77f10d51ef61898dc08eff205446287bd1186216446288150f7a1dfc45ec3f5201d1dfe0c484f70efe167c429477f876e107420d877f0ffe4c0c4ef869b23fe23ac7af88bc8f7b23a446d84e309ee21145d387bd11ef168c2cf888a8f7b062420e841b0f7a1c54477c4190836136a46dc189083a106c46d8ba7204e224c2d1877f101a46ea46dd02711b523a60c4856f10b1238633092888b8319842e048c3882e1074350859b1f8e2eba44fc8c3113d15be2cd856e918b107420c86bb0a8a230e793880923851466350859b0a3115be20b841d08361a8489f856e8a8f107420c81270a8d22962da918e8a470f147e7451f8a3e159c29148a388361074386489f8ace1aec2a2489b8b564b5c76880e90ffe4c5483c487d8ffe1efca5348798d163cb48dd487386920d3c1a18a06823300fc9ef811890d316cc38181ba90c716543d54857859e1a8c3598d448d1319943444221992238241108dd890a3007c08b811d015e4fba421c3cf035120ee12b82ac906f0e6c7884415882a1ff2004c009179120c60048be68ca70024329482b80123a7a412c00917f5207e0048d7c90330024656400b8012002a2fdc0090bf5204e0048ba482db00240b64811801223da3c4c009160d03d600480f48e07002456f4135801204d233dc00915a9187e0048ac08be7002455845f1801249e22f7c00914e517b600488ee8bcf002447045df80122a82211c0090be5007e004801e84ef072413b405b80b6187a1fbc9a3124a070c49e43518e2615ba147c571037509b62d4902483c3198c0efc4ed0b2a3a8a0eec253052d076e2118c8d1b0608946d640d19d323a747f181b0811f1af46b2401b975e17bc3fa4017a292470a008c6610b3e0f6c61240098022005c42184050816104440888250012207c00d8f0d0af216040c58ba1103207142e688628037179c2ef81dd17a209b410f864b183900260ee8009031a3c342bf8bd104da06ec10e90bd16ad005e008833b07b621a41db83f507f61e143c48ea10f7e005c40c88a50036168c7458862802f21a41db91ff10a228d4415866327f6166c42b90b1002d004643481db01a2210c1db8011011e077c41b83db1fd20ffc33186610f0a20ac4288d35146a20620efc1e103b60c0c18288c30d36206408988570b3650c2047c1e103b6229445188a50316210c2ef85f1106e1ac4439801706aa2f844624017906e21a484293ff0b3e21f4415401190d203442f685df0012077c008801707260e64047866f1056198c1478b1b06a220dc4218869150a0fdc47488731c0d0d460ef8399002e0e4c008800901a2023c1478b1b106e21a441586630572177c2f6866f108607846a08fe9067a0d4c1ec883b10264e7440f428f90d220ac33185df0bda19bc42188a500361c0c6b6408f851e209443480d110860edc0ed82af079e0f2c4188819114a20dc0478f86851f21a40688843076e076c10c82bd051e0f3c1e58819114a20dc1a88d35259d0a3e068828f04320aec421867b0df6179c2ef85f103c2076c1368d8f04be0d1444f467b81a20a3c10c82bb1086179c2ef835d0cf6087c43c864b1c0521e6068821905760a3c421835d0cf6087c2f385df0c963aac5ec8f0c8cf7179c2ef81dd0be207845df8dbd1d56097a147c1dd03b606340c58879170e2e2410d8b8a81a303442078409051e) (ReplayFast.packedGroup 6 0x1f060f58941025a24a40e183c3134e206c4cd92290fa6263440383731d423b948a68ed123fe25ac4df869b13720ad40868ecf253a1f0496c481b83d6250409689290386269c42c840f10ba25ac158897d2412201c7508efb229a3b444c6881b137d21764a09215125121664a0812d1252070c4d383e903d6444490983c7131a25ac77d82e10fea255c74c82b3102b48244be41eb938e2504096890f038e269c0f5899b02a61b2c092834f0d7a34c42088d1483d7250448783e7025a07244e281c7134e07044949117014a07ac4c6885312d60ad451a8957137218fc40a4853877a0b8433189570ebe0acc4be41eb9282243c09681c7134e07244e281c1125244ec85889bf0b361a840f587f51d322ff435c884580263ffc2f241eba8d207ac37348158cc21f6434347ff8192105a3e5c3f31d5206ec097861e8e7316a488a8403007e1ce23a2c6630ebd1ce61f88869012e1c9238bc0c70e2313948ac438ba21613944724347a2864542179c4e509263ea4064874484eb3bd433280a91f6a0e2c39c827485d313d499141eb92d6198440a41b386be0fe20a7c3db1d22442a096c9c7025a25040a789c503d624a440c89a7076e16a40d9890f05d225ac1e7873b080602d4057882507e2266c1a38f0a85d304b44a0814f138a07ac49488191e2a269a0d9c12d1282053c4e281eb125220644d381b3138d07ae4e381eb134e0f0c74941b3a2ca06cc4cd41eb938e053c4e2871103d60ac44be41eb825a25041f683c70b664cdc84b83c3031a0a3488580d925aa4ab44038b9d013e027439a8ea126763b4494491ff01d21a6c35086a30cba26e44df898d1fde169c80f8bf505d207ac1798e8e8e23271c4b5812d1282053c4e2863b13723b943ff87170fea3a642d987d313363b344878bf31e4a26fc275901f136103061af80c0829f271c388896b0b2a1f2c51a89b91fae1f1c74c814f16c91c461e085950f9620cc4df90b10e222632419c87d22a11f2e67d8e8b106613b43e58f9d134e1f7c1f2897d05663c044ab483989ca5152419c4ed28a920b61e282c306ca511a410c4ed2949205651a89b88f5b1984947412d825a20744be472d878a0b0c5fb841a83e707cc0fa8f828e130b0c1b392ec83670edc76140f1a74603c40d9412d825a1c244c69403134d1c26096898d138e0ac44b582e104170acc4ab412d825a1c244e289c72462243c1f3872d134e4d541db8a210f061e144cd8e9d1d323a841f782c327461bcc88e81230d720cec19c820b1dee26fc94a909d0e3647fc4dc472da462243c158913b12d6044c1e08663137e166c37687f51d423a7420d8fab13351c2609689c70e124e344d34709856225ac1e0862b16ca1fd475089b91d3a106c2d7899b1dbe3eac487412d9252271c096921512d510762cb926c825b0ac478389a681e302ec35180571f723bec96b87ff01b603c438b812d17561c24396441b8e82201c5fe93a30d72048c0094419856a34ac4ab410f8866491a05dc0bb021e165c20c841d0836061c85b4419821e02ec0e888450f5a0fb43d68419102a47cc42e481b8d36521a40ac4190176107420d810f24a2201c3e987ad039e21dc92488808f5b043c05d81c5104117ce1f685b5105a22420cfc19f022212ac00485f300d622920dfc5b50bde06fa068d37101a21e0a38dc0b1016e007a2b7c1a7072647ca256c09702fe4bcc01b801e895716d428285ad031606e47538bc70bde0e84831441784a63aca087c419103602ec435885d021e20542b78821201621148f98393034e22b2087c85d0956165444388210b6a0fb444887a5037621640a1888b107212b4074810f082e187c3d69353106512b62da83ed266e1e9442c888b107219ec4298595095912ae25581d3108912ae25588a10e362362450c595110e217445181d32162228445d924910c62322451d4891089151e1db8e888a3723343bb8546882f105c20e859b0a3520b600481ba8adf20b40c48595108a15bc1e4888710b2069c40a4887883a106c0c481c9216d03f6285814301fa423a416c595110d12b62728417083616ec7d287c9105a1e741e792170959226609a828e912b0fcc30f81b69117166c53940d181a2081c15e4887883a106c0c481cb216d1c4638889de8b831aec2e048658bce41523d2c3c907da207a05dc0bb10c90a3e1f6828f212512aea5387c90f5e12aa2e0c35b0db9151e4048bfc8177106405d45218c7a1b6220cc6bb083a10642a28f2710121bba28cc3e703822f1205dc0bb10b912ae20b841d0a3102ee05d8547108902ee05d85a9103216c42e584e30f4a148425540bb8f4a02ec40d85c110d502ee3d280bb118920f624a84228f4b1e942d88887107a01f2443c7a50176237c41ec63d1079212e35c8b56907b105c20c88f28f4b20f405d85b10f4a16a48d147a58b6220f4425888701761e92443c187071a230c44547a58832106c45188870f4a0f4c27084db018e13ac5d9484b91ee22542d088ec907b212c41e8a8510d520f64109249103621ac41e818707c2168c443484b8b62169c2e584e30a8e212c44c88a10a8e492446480bb10f6234a44cc5a70b96206444c484b8b62169c42585ca913328d42a384171142226488b88a9097612fc3318e1e9097138c47787152421151e2a3884a80fb169c03e85ca911f3a8439a933b111e3b425abc5b12061))) (q (q (ReplayFast.packedGroup 6 0x4444100831310c63d144ad4313931213cc189431b8e0e267a189c70713050c2e1f180c90e210bde51a8ba7168224f41c5893285d70d6431f912a852b22fc1d641df803e20c491d41a389ca3e820cec3cf005a507c0d3819d039624fc4998a35127a1394367910a833b00b451a893912ea0f8c064819c8293268c4d5806989ca375a016c18d0b6a492401683cf146a01a41f982571d4e06ec06685ef016a4cd40d18843008a15dc14583ad22424422034c02d00d216d41f681bb0286224480585b9052a077c0a4429587da4cdc1e780d525aa001442894aa83bf16d41f681bb02864cdc0c69335117e4b5455994ab0aee0baa0a4c6f928e101a6034802d146a0bdc0e989011216164c1859249120a0f3c2da8ea70372077c1ce81430292243414a801f016a4cd448981a312061aa407482c1067a465a185c3d7146a1c5c485419f833e100a17bc90705ee031c4ba924913260f7451a819c85ef49244c985b51d4e06e40ef839d134a0a542f79335135609544c24295815e028c2ba884284ab0d0468141df97fe12aa0cec711134501a68f9839b005a22b492181390ade0f3c92485b5033a01a41bc80fd1dbe04149038573015e007c035856526ee09fc1854069a48604e40168255248649240ce8069005a16e48f983d3027215bc37e8a3516821acc3f98e0d1a5e377418989931306077c4cf425581fa04142569206833b00b48f9839b0ade49242dc8a350e0208040ce833b06ea1af43e988090e261fcc36e419d946a08040ff819c84032d044b9838b132d07fe1e7884c833b1acc3f98e0d06920d0c4c2402d805a0fcc8f985b905621842016c1ff056a495492180c7249200b448d8921123e0d243e9880f0f1621f43fb402d83fe099492a81d12492264c3e988090eee201c3b787350d7a21044ba818719f647cc1e9813904320a540bf818301d20cec1ba898507760b048b082df033a0b8c18d82550c0200b4100870f0ba90a5692a80871b6e0a5417b477589d216ea17bc975134a442c27a86ce852b04e42da918f225a40c2148c295221507fe92482f724aa490c0638d8703fe074448d891f06ba1af43e9877510121e0c3bb87f70706460a0ffd243018e47cc1e99249132625d435e87d3069a07fc404880b0eee1d9c14842f7a492402c44880c71252073c48288fd05ee2402494c91b122e0bdc48f490f868618fc9fa48f78bd217843634207840e0dbc16548f389ee10bc24448f19e9623c2477d08d1ac923b605a801e8d13164c34446958d2a039428648df8d7a2aea46cc3f304ae0f3c45688d3112a187c09a933f1d4d234e09780f7172123362ed908a9193169c2e284f7163523160308158918700f40c248bb87264b52456c3cf282122a680887d6914b1c6c74648a38cc2452a450d10b1e3e45b244cc0af1131224e31f83590dc1222e86484ce84fb09e413e83ac910f04140c04881820602d4a55487d870a3aca415c6e31f1d1c162d4882a817702ec3824001817600022eac0bb0ba921de063812320791ce61e7873890d741cc0a8453388fe14ca434c4870c6241da42ed0f50e16275242cc3cd0e71214e2d190e28c3b1bbc30e84da9037187c9c74815816e21923e0c6b31ac507861e081e08f6b3a343c680ff01621c0c44a477186b639b2396cc390d8d1cae27187b48d3f224c37545cf86ca1cb220cc63f23c6442a1a2c2a5066907ae161939c83bb106437d8419134e271c39589c5076e07740f5812d0b9e24a40e6890f22ca266c34f897d055e255c1a287ec8d3f07ac39589c50832269c09685cf12520734487946f137e45944cd89c7051a28a415d898d06ea1b2c34f45cf8832269c4e3872b138a0edc0ee81eb0b9e28d4271824313711cae20c89a703ba271c09681d1125228d44dc8661041510660f5872b103224a484b81dd056225f415a895707da271c3b88411083219844dc87c122ca14c44cd80691a911f064ab863f03d616cc48783610f8226fc80f89b10c9e024403b8c608f831a84895914c88330774158897d07ca1f6420c477183ba0ac44be89c703d61cac84b82b512ae0f1c1f68771121e4594a379213133601a435987f328251dc60f583ed08260cec4be83e5103224a484b80c712ae1dc44c68365133601a436586bd03fe377a3b8cefb01d61fd488f876526091cae4e286f903d60fb40ee83c7025a0ac44be82b512ae271c1f29205137228d449481cf121e4444909899b1e8a26320eec9c712d607744d386fb03d6198c10589c50b66477491b84e30e5626e2105c4ed23a9077e351901c83bb25ac4e381eb0cc6077c84b8819018e24a477287f50ffa1d943ef81dd0415077e4b589c70cc60f040ef89c48d0f18fc43c420b8d0e25f431f820a8e3318fc17383590e3107ae4e381eb128204b41f387c10ee2269c0e589c52462263440a8f65183626fa40ac96b03d61f044a0812d0ee2269c0e589c5246226341f393fe8ee31f040f58941174e26fc3b889c5246226348b687f51d32206c4b582b11029206e0f587c10ee22714918898d222e029442947718f8225041f38771146a48144dc477183d61f045d389bf12d60f043b8834713351dc60f5836d07821f045d389bf128218ac33187f50ff61ff474c87710ec2442c5fe897d0d720acc14c8957103626340f186a910da09c4052838f295603a4172481b87d2062c76f85770a45) (ReplayFast.packedGroup 6 0x30448584990182074ca4489bc89330c6c06089a2863720b418d80c1093206740dc8a77137a13b434e44998636030424c431b863620b6060890a86370c6c0608cfb105a26f2542c8a71e9218aa078cefb0fea3a74078431b818206e4816831a8ceb0f041a34499839e249218dc675137903062768c25063616d406083f31d4e031c9248493120a0f848a9431b89ca309454292490b6a00b462484990b261e946148fa50636270a624c1cf0b263122629c4fd1cb13126017891e985300bc4b04c259852309447d4c29984a00b447f8af71225309661281c9005a24c42798fa5128930967ec926b0d1300b43448930983b51844d5486787de3f3a31dc63b12890d5e43383571dad27863df87688e2344ac4ef439d873a25a2060c71113c203040ce890b249216d40e78925132e1e944de9171136d2f16276802e96b7032475947118e2213cc016895d1f4a26024dfc9bf003d2bde8df862a8ed7094c1f184930ed51c46388802d15ee23fa388c0c10e2227840e48b27805a24c457bc4f327892b5e0e7891a95230f9480a49e193c22a444bc4a778b6a29da548d02d171d29de3d28b408ceb0f0441985bf0cea26dc3e48ea1213647bc34d898902262fd2416c9250cea3ee42df882d13111c4644880c70e2127764ee849a93ff198433289fe940719843328a74842f085c2ad4a0186b643da4f0c4e50b7213f406c8d5a93bb19641d6471187ca1c4246bc3e11fd5055e0ab8b5a91ab0f3c5e2488786e6221a103c3ef040d07fe1ba81fe8a470fa429144c7885e131a465c1651f45229e0e488d4907300b40ee47e388ee235a2f7c5850fc516f61da88ca837300b44b340c1837203042de81d3121516f60dc802d1402030210ac597076a229a060c873018106e627280c18182277410a40c1842a03040dc8a030b26515210ac0c10b7a29dc1f381b915ee164c7ce40c18bde06e406085bd037208542c9881d152108560dc82148bdf17bc2de81b9103a20e44f0425b84b2096c24d4abb964e476c56b48418152258a2dec5bd157621040dc8a019e2a259a4eec1b9018121062de81b91073164c41c45bd9346164c0dc85bd0f8e3a6492488408bdf280450781b90b26085217bc3b30fed06e6a0f82f703a649242da8901120a06e448541a3975e3d240d141b986920f5c35e87112216031c404880f03721ddc3c581231e350c2e2f781b885ef3074924830b039229dc17b8a908617283c500830b13b9210642086f4983b264c4d18593005d126624c81d3134626ac7d289628933244c47f8fa51215098624c826095e729045798ace983713944924bff930203244a24bfb8c4e156a166c3e105992fce7ea8e60805b15940164be787d243f25f0c03d0885213642681da859b0f944b94295859a0a52361d20912890b2e36182ca977f2efc2b0404b82f205dc02583dc97bb1a9c54f4bd98bda06125e8d36500252f3e2b89034979b15cc2b8855c9797123424486091f792f26879945e978f176c79f4bc581fe1c1a5dfc5090d912ede2828ba1173e022a5d9c63120b12e9612c80a2974300f401c8534973f0184032918e842f085c2ae4b9d9d7a44b419a4b918fde14da5c5c5610a123cd25c4c1851746122a5c3cd9d16ff2dfc62e821d1b652dfe1138c5296d300f4a324b659b3a2d94114821b1b8d2d966f6821f1b652d6e80b8c369667175c85746998b0e1a623a9c18f0ea52c462ca859314311a662c2869907592c1601283c704f24402579c3bd0776296a504ca091ad52b6e243803d09192b06492842912452aeea41802c950b16e427e84ed1aa929ce31886250919010e21d861300851c5e3568716945314142ad806f20612886313856094234f0c39a87c9294d282622f8d52940b04e42da8ac12045271e01e8a10938b1a9c48e49bf831e4dd24dcc18324f60602387c70f0166007a4d8cb69124e2434075898a934f13944de499ba83a241a4c6c35f283121ce27989a286f70dec4398d3e92fb03244bd496b813e126a439c97d10e625aa4bec87306be0d54502496b94120d6c582495796662c443508b0e928320744c0492989ca26da476c9a5135645b44c248978ae64342016c02d1acd19ae2dc932886730b0c19c46698cd619a4211470f8e1e007a445c5950b22270a43ed1991115214614e884da192122a336d2e10cd921061f28af2816b02bc05a4717886e522a387c8bf1e2502d605a85ee803304fc00c43dd827a0f72383c0af11d91b3e03293e48bab126c2f485e10d9101a62da83f31d4e06ec0a1861e805b01a42ea802d0b72272c367863f09da21e2367c2b51f911aa635e8ada8c234604493460190c6247a2eac02d0b7201a44e582b1005a16e403489cb1266442c40587df0baa18fc8f045d5856a24ba255c5bb290a3c02034c02d00d212ac158941e8acb16e437c44ab80d20ac425544ad89da375a255c3cf034e28d425581cb134a268c1ce89aa89570f3c0d38a35005a24f449f839d12890f76099801e873b13cc2c986a10cc245dc7dd4313869e45d2034c02d00d2080451a819d09e600b451a819d05ef164c2f5420192660724480419d9216072449e4069833a22040348373112e481c057801f027a221a034c19d174e28d4100897b12f226040348970840300b40ce82f7146a2e9c5a082011386262c4ef920b0fe908060ce8ba7146a0f3c2dc86f9056a)) (q (ReplayFast.packedGroup 6 0x2c8e26985449577258c1f2910b10161d9c92180c720191b3653b86cc8f531efc3d48e950b7529de1f6856524251b3649084d1284a0f94366802d03ba21cc35d8b8c8d9b04148aa85711d9a1344903942510e61b3492181dd0b761f1c3e48e991d42435455d8b228637362461d831a92170d3c664431b8636241c18d8921121626ac8589249134a45c44c9490b833a16bc1f281dd135642c48aa89a501d2205a18dc3c514ee242c18d85f311f1242e0ee88f9216236ac4868913121613cc1c34daba16207742d7915501d2442c40387af111624346be89129b5317cc18d4d8f8d964fca53bc19d0b721be46c78da9005a0ad40ee931d10121c4c53b89169b5324b40f089188be716bc84985f30351363e1f68a3523f60ada6c4c5971b0f336c88546bf86921afa6c0c665240514ee0e8853a98b313b442346bf8d7e506a61dc3f50b7203643808e708d9b4df4366483d9d421a7a3cac6c1187643523bcd0d5133114ee2cb853a84cf0ee41f182668dbb1a8c36e87e50fce1ecc75093928ebb0f8c8cd46a59daa1de49f644398b464ff43ca86a5219d0b462d5843884e304c49dc426784a6198c13882d104ce4412169c663240109c63ae82d3270a09c2265c4cb1f1a10dc41e4c4b98b2312c6d582251b01322e1ca909881cf0e540734c599916087c1158c589917375410e8c8a9aff361c6bf8229043637426bfcda9044635fa6c3cdfd1b12087c6dc4d83a8da31d2689c047087d313e049832e822f000c08b47b78a061edc62742fd83060bf40bf429b88ba11220dac3e704a603241c881b5053519361a486bd0c9903ee16480fb234119369d6864c861716d41854c6387ca4832617cc6302de05946174c6398c6058c6894d7386ca0b0ca1b864b24e218942f24b799b6210446c54a9187ce48ba3becb790de51d9654888068de30d8431f8ef08ad33a643b2877d0ad21bc21c1c3831df9006635c80188d1b18f4275868c9a931aec8a3931c85ef4dcc17b4d4586d223a2695c3e51a813096281914121a9307ea03838316851aa63548ebe96870f6ca074a1d838627fa50dc0c711d527fe1da8f0a91d30b0c88147ad8d7e313c3d991ca81f303e4084801e80232444008890b11d21eb440c9249212e031c47c89051226139c33083c31a891eb648587ad122619842cf88fb11f20f0c90047ad92161eb485888fb1226309448147ad91f624341f385990dea244c40386a10f5927f635d8eeb1e8e4542474c8e9121527a61f3881691d323a448981dd11f21aec4f447a78dde1e9c7f648e991d2244c2cf90b11032077447d890313cb1a8c1de801693b31aec9198eea91d323a40ee89d92942048c35d89e511f227a647093af0fe9279635d8a1b13c730ec7d349d9921a166435d89130cc21a8437387f50ff63a6438991c3263a1b644ec863f056623f2474d13b01d220644f182b10ce623a24f1c8fb1a56244a4ebcb43056d23a64f4859f13fe23a44fe8d7313c923a62cf86bb1a9239ac4eb89e313ce0f042498c1f11d127a650e89e914361e1e249818907ce1e1a6a4c59f07ce470c43b880713f61ebc6be48e98a0623a20f8c1f1003d21de8c6919c8bcf14142d285b3037a3aa406680690bce4bd4432473ba04a0772333c6670e76476a3fbc1891dd11cee92087fc8023242c48380111222352439d87f71b060fcc48047f789ce1cec1eb82970fee0fc448247f78e4a0c760639158852f0d2475f880f0f16202c3b388090eee1af43fb838507060a5c43b831c9b07360c39248eb892623aa39dc90712162eb439d80a512260edc2cf86611e6e47fa290d1c30d76202438985209b07139c06383db22b135f63508eec9a93242c483923911fd1e1e2cc87869a83124c2738d409a7b48241d883551a7906d618b81b49a8b0f8474b4d418192454a354c80b0ece20243bb86a89a6b139c121476b89ce1daa698c5a50a6d34561cb825d25711e1e2818786987744bc77542739e124ba2008c9111216004468a867312264a9c4898d150ce619846989117014a4e9c13988ff0782476c3fe876123be2402139c8ff23b61ff43b080a50cc20acc20890a304e6350461d822711f934c633080c3193623e405488fe9a2b34544854d2f829a004a68acd151a5e206447d4d2f92260ac448088f907864ed268ac2b112263454695c6610b3e24049da9209077a201c4818ea121621b9c350890c9a2b323447c40db8c7e23f2000c0db0001207e1e7881e9433048c5ab4011802228649c68a0e8023244c00889069a071b04a4b4c8da3763c7c4704c25a37e4f5a5e1c127191a438a090c1210ace09da436c0a5107f198c315901110d915a635c838882530f8436081290ace2f0a0cec38d033a340c0e989a289bb336c377419d833a0fb461284ed0d761bbc41f8809101615a42b38f270e2a152426e8123018e06da681cc250d7613b4a3e86ee833b30941c6819d071a4d6c49e4a7786c229da66dd21d101930a6276841e82430f7c35f8120825343540948c28995b0f1487e4c8d81d64db2630c365216931760948127126d3126a338a5a874709e41d1438f84ba219a16fc38f05bd30a636091c68b2703a4091828e871b13cc61285930719309624c81dc94ef1aec8d9438d8b761f1c3e48e990f46124c37786f509b615041c6870c8ee31aec3b848898252349a416c6cb11111a7635d94728933) (ReplayFast.packedGroup 6 0x3c06791ad03ba225409181a3120e264c9b589a48347074c335890c8183042404281848057005415c80150b721c0401584d10ce613b427e8fc31cb100ae00a876b165a00ac1b481ea80571dac00a8b2d07e647cc36581dd0b721c049f94015818200ac00a83c51b52077416781210b721be453d87b681831dac00a82cf024216e453d80c1039e2f1448f40c189da2742017c6bd0dbd00ae00a876b059e0484159932109da12aa00ac3c506e600542b29340802b0304858802f002a0b3c0d183870055068e2dc8a0e81831dac00a82cf0b7200bc50780c100560dcc1e286f922221e0449881a305261124958893e805f0dcc167831707da0c6c8f982b303ba07ac35d802f0c7e13b4798438d8d7a0e3486a402f89da00bc4a6438d90123c9c3664317802a2512149c253122a24dc1668187077e1aec379882f1012202c793876705263baa135c6a100331fa4a3440158ed606b400a826b039607241c6876b0032005408290b1039626ac4d2896307820d1c3508993002e0da447481ed114d006600a876b039607141f385b9035a215452d83c1100a0b3c00c802b01824c7443b8017101a28ac34d86a10f7e29542dd929d062d00662dc81ad0ed621540e581c514b60f044028019100e203475087bf1892454484d8a2b14aa1a6c94e849e80331f4c8e18bfd149a006452b40158c221dac85881c9059e16e400a812114f6244c47f890d0cea241253dc3eb14ef1be46564015859e16e43b58a0f018214fc0d68a0f020a52ac2688ff1078a1be43398fc32222336400a8d2c8c231dac0d68b85078a1dac0e282cf0b720dcc507802b01820f8c0c4892d123246741e08253100e0e4400b82bf0d361a843084a0f86e60f1415986f90f011e560958794871b0e345074a2f87c223aa0f6c3cd06ea07b401290b483db0dd41e682c3279a0e3c9a281ed003d2896182802514470b0c9a280f9071f06441c74015a40e134400a93a702b1080606680cf0401283617f907a93a300bc48248b7904228ba454cf4f11524c3a408cd6513ce358233bc5af0cee20423bac77503b922a6319856091130b0c4338025060920e633084ae9067119471947eba86e4b123dbc53f1b1d1dd629f882c8113018c044476b8aca359a34ec2c3078a0a8c5f746898c8a191c21141bf9c4a150c68b4129977e157208ac505022903f61f980fd22ce187c9c781be8243030418d8129024119ae3ca8904893f1dd422441298b722dac8588129121a06e635d8c58825316e4a0f83c502520fa41b2931a825314fc3658153039224dc35d8888824304a4335831b02420fa41b282c311f6447434441218636030409488fb093e3a743e394a702421fac85881b88d131f1c637449fa4de24121cec3c517cd04a6060866b00ae0c6c09442f3804a09f4118938282534d6c094836507d20f142dc931a82530bcc8588129171e165c51242f3927e164434e41b9a63e2742090d31f141903060ee88a700ae0c6c09081b9164e07141f1849d018200b41ce8ba7240e0294179439d9b022462179c02d05e609dc1ce42f3805a1dac4b741b98242015c18d82f30d1104864538057093e1edc09081c5106624941b983c5174e04144db89bd03720f041a38997058604fc5e8483389a2071401687ff12311ede3db849e8243048424f47b780ae00b440e81c90ffe23fa24fc31b093d1bb6799862a893f00b44a281e112610e1e88588071d4224c49af893e84ef094c454862a836b06248858807101620343b38747036909aea0f84d11659066e09e80f88243207402bc9710057048418d89810056066c02b41a38b2a18ac27a91768337165413b84d1174e24cc0c4897912f6066c016819903ba25cc1c387b7093e45ca0cdc9791732257202bc31b130224cc2ca8057107222dc2df41999dbe15dc082818b06e60f141f482c304fa42d202bc31b02422604015895d1266015c1b983c503320f040c485950b7e1f2439a8ea117ee066c37682bf058609ac4b983df072106665d3891a80af25741e0883312f500ae4c081210636015c4ba81cb03a2288c01584d114fa068c53d4057930252244ba400180ae00040cc48a790720ae213bc933038a246a100c0f9030904864b8831b024229da0d5c8e5238504861008cc9120224cc0d5827710720f1409082c306ca2b5c3e48acb13010486090897284ef0f1449989011302165445382770f922a14161836515972fdc48d41ab971a20e492e81ab159603a42df87c70f923a643d791c3150235f453e4b8d926624047b68a8507d20b0c1b2911d0f8e2b5e45389808243049c0904acb8b2a16445814a8595ea2a14565409381262fba53bc31b14a3507c335431b863630ec528897114ee25d2528c31b12e2294418d8cc91202336c1e281dd0d76362456b891b19f631445c687c905860d945fb89809b1342c462c897a99b70f1401685f315ae2604410895c999306744804b8da49625ca528c31b187625d220cc5e3277d0c6e18d8a511876261415a841912952c8e06c8abb8d9639ba528c31b12be07844c848479206073c48e44e989ea529218bc4e914a10a4e18b82928d9b165c0c385031646211a18dc31b18761b3455d85972016077466d931c95771b342cb8187157600b45c64abb8d9a165c0c38abb171b077435d931d1012203479387bf0b7621cc3ba89a11646140428192c11349))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164e49981cb12e906de971875c80d7114c889806b036d15b62b684da838b04842c981c5139d164e090831b13b515be31f8e648a77286c92144f58d76237a168c445286904b609682d0819f033c3b544e986d2288a26ecc2d19c113261e28d728873166c6be441d8b363b720f6c10503d90ba61e48da884fb009413e42e78b66207a16dc4ed002107ce1e485f283a32c440084121859e04820cec15b033906e629f8f1c825f086442640c5825e074406281b9083a24c2078d22901e107460dc80c5025e0714498412f837207440978ba7123106e60dc84dd03e607440978ba7183606e41f389250cca3b6a0f9c1d1025e07cc0dc8ba7018a005443f8ba70a760c5c0ee91bb0ffe4e2c9bf8807123603a434d876f05660b9c48b41f3837213740f942d39d42277c48e41f383a204bc5d3892303a207cc0978ba719f60acc264891a84cf1f4c35e940c83e707440dc812f174e005413383b903e622cc1698a3a83e704bc00a81f3002a07440978ba704ce193c13b4267949628c452384f5087106e609780c504ce06e4174894505b61caca5242e9837207440978ba7018a22da133c1d1018a24ec13384f50372170c3e38e9922160ba2133c0c5127606e413384f50c821bb44a2426794ce13a453141b9818a0744133856f06ee06e4174c2b3126506e6885880910163c9c3ef82e90892021c0c18123037224dc09f81dd0d7615242b38d868adf03140e8812f174e099c7e482e10add12b64188eb5003d12ae6f98e6a84ef18fc0f192211b59099e00a80c503a204bc5d3853a825f04bc4b4812f04ce12b44b74267895604be062812f127e062400a898b03a2164c35989c30fe6198c170895506ee0acc4bd827704ce02947038e8d0ce5164e062812f127e220c49342b9963e078c564412fa43e005435982b903a226443f9812f0b260f242d781a51d1a100c05880e901ee007c1ee87192326256a097c0150fe6264435981d1057204bc2c9c6731f8639a2097c1dd079216bc20180e9025d16468858978857316ac411859303a2164400a81c5138a16fc48b82b30572246a2dfc3590c7e1b848de87e48b2700542c945ab83a216440628015126a245435380f30e3224bc1598d871265164e26e891c8adf25140e2892c8acb378c6fb851719d914ee49a81c512391396264844889bf0d640f1863f1b1a446470044dd838a1072268c6a706861a92255c01512bd0b7e09f8ed284df0b7c13744258f3a1ebc77742938d4e224a0e8c29309560742149c293002a257c80d84ab06aa3c2a149c29307b20ecc25591bd20fd0a4e25584ed084a031400a8292895703142558963039624c2255c4ab09a22bdc4d544d1818a24e4255c0c50396251427691dc81f703ec00f44398c821bb216dc63b127903ee09880fa825b064409642d5a85a1f7215cc3e32436278490742939e2a29a2105c11f031e40220e8c963104226aa096c5ab0b1a125c16840c5841612ac062812d041607742b7801515e616d409c90310d720a4c4d3887307b647344038e9909ca259c4c48925030e074416d82d508710a4e096820b03ba16d409c90310d7214142ae84452486031c8f983d30de6202c38a84de818b04b410580150b72077492180c50a0a16d409c855d140a01ac06a937f092e025c7ae93e8818b14142da81390aba0fcc0628a0500d60334149420b862e04b45d385b90dfe0ae40968fc30ce62e9c2dc820b09e6314a105c20b13450e360548ca6857304b418b8ba701ce0ae21c3d47b12390d162cb8c28862f33ec61442938bda4e2210ac12303730d0c16088d682931994257413587620e32096c12d063604d44bd89c3026f442c4608806825b04d409680e712d226dc5cc89c2826b04b409b8215063604d40ee900b037104d6281831b026a269c70783bd13fa14742c98148842b2e4c18b4137825a04dc073900b063606e600a85b90d661bf43538e74826f04b4073831b0b5e164400a81dd0a061a9c7078137212603a428e880307ca260209bc8ed26d225d209ac5911bae17ac4c0412f89da164409b40e7834a039c097881b0269039e1f98895037603dc469857b01cd04de2dd90691b7504b6096900b09a20e1c0dc8015131626941ed8355042904b609b831b0a7613440c38387037200544bd812d12d20a4c4d241378a7613442cb8387037226943ba8137248a0d1435c84dc8a7707742688597037219c2268c927070f06e4268853b14220c6c2df8565070e04dc92283450d720774a538f4d0d9916fe00a900b13090e1e00a83870259159600a89848a7713441ed853a89a313440dc8591171e246a268c1b9172604b45c981b9105a134449085910b7e04dc92287c71d320d1435c86ee868b0db41a244d183720054791891c8957402c0ee438d867a2d0a0dcccfb03710a4e1c6924506da04dc149438d93321d943bc4387871a260a0f5d24903b906e60f581d1037226948058c2903b906e60f5838703a2061c00a8963130a0efc0dc81dd24922e4c4c9902912e907ae0f58926893f2474300892c83d707ac1c3d00b062f06e40ee4293a6fa4fac08f818083d706e40ee8b9303d613b42f58a4283d70c6c0d1c3db27563b1c407402b921a072449f4015802a00ac8588cfa8057222c00ac01500561dac067849903ba067407ec4ed24aa42c42ee890c819f495485882cf0242507c33b80fd22ce) (ReplayFast.packedGroup 6 0x3f40cc80fa818b42c400a89a9018a27020ccc0151d9a15c476f898e81fb005402b80fd01f62e9c4e080fd002a250c3ca899c81f700b407d80c5005503f607e812187924d2a07ec057005a02dc1e68105060e033c34d83e50b3600ac8ab930281f702dc067c01521622702062c0150d7e267205bc015131d015e06280cf016e015c40c8121020e51e457c40cf81f603f406741378cc6198457440fb8a7e015c05b9165103203ec16786cb0d76031409081070d66255c5928add184e2852062c057016e033c06281218b5216cc4ea88bb080503ee02b80cf016e20648b282cf1eca03ec07ec3bd28ed03ee29f86cb0d66255c35d8e72816f00544bf9479016e033ea3c8057005a20644d54057a8f2015a066c1a501620dbc75b80fa802f167c00b40c581d21c8202bc057018a24e44998ba7114224fa062c0c500ae03344ba8ba7227625ec07489e8819b031402b80cd222e44ec05280e9174e033c51a83bd0e421d144b440cf877a1c849da89b6819b031402b83bd019a26947b2923f12c60294129876311e903362cd85a913be1c843fe80e90ec2275420180a5079e258c12987d6818b005402b80c515f629fc5d381891602140c8b6859b0e421fd43dd80e9212616bc2498afe818b015c05bc0150d460ef44d48ba71382140c8b687fb0ffa1474389876101d2224ca55909312b202942d782b515e2477c4b64057a8f226ac5d380570b5e3a3451a81a5212602c407480f7003e02dc5818a81159a1a9c268871915ea2ab409d9192816f0f944d580570b5e424c0748e8d014a28d45d380b7153e031453a40b79356015c74680a5146a2e9c0c482cf12de1b0c1dc88070fe602da062d10b0d4e396c1dc88071a9215ac478882e816f20bc4788d4880af26ac016913b01d22e9c4e18945152226f2016c015139100ae4d4801580561dac00a81d303960fd492a88fb00ae077424c92490b6a033c4828903067a00b44808069019a06f405b908710ca244c074841d121900b63b5801503a600ac1fa805703ba12640678903039623ec9248905067a00b417b88fe80af00ac3b5801503a6031402b8902818b00ac3b5801503a60fd407e4057a8f20052015c02b018a00b418b402b80561dac00a80c5005a07740e58f6511b224fc00d8944805700ac18d8015018a00b4a3c81dc80571dac00a80c503960fd42dc89cb0b263d9451a8b41071624f200ac02b00ae13b43b5819324aa2e141f681cf0b2e107c0ee802d249216d400a82151209015e01580c5005a0d140ee402b8c52015c015819902421dac09b88470562005209bc76b170a0b3c0ce88f882431dac09b8121108e2e140cec49f2492139209bc76b139a04dc0e241998056015c92a876a8057015c314802b033207240e8819d146a005412181e112bd090e0ce8a3505d207747428c2b03c225a433a896083a3074451a8015048607844fb424383a23a3405281c909da0ba40ee82b31bae090c16986750c5620fc3fa932f13dd0b4e41f89f484870f243c68a3513f627ac33a80ff13f20cfc44a41d183a20ac430041d1839216e427e84ed05d20f24159939b07d6062c16783bd1bae0ac45a28d9d121a16b4a4887a51a2a4ae495b93a70afe42441d692a9214a0ca45bf824313e50726159876b264207440ce81c9146a3a344988015014a20fc49a41d18ed60acc99082d303a228d4746886d05b50b4e1588610833300ac02b862903320b4c0ce8a35019a00544c284a103ba49242da80690c7606f440a44a185a6067451a801509e62612015c0570c5212842c8802b05d20c6c272c77103b900ae3b58591033a07240908595126a24cc1de85bb03ba442c4038ea122da1bac015869b26fe13922ddc76b03921dc449a45918b2a16446ac89008b23048448144a183320c6c02b8629120e1284279c7710c5112860ee924910c6264a169c057120d06665288057818a1284158862900ae066418d82cf0b2a246c88582d3100d0666276819883570b0c1e3911106da42d40c08185160a04ec54a4199922a031401681dd0b2a06aa02bc4a10c52031401681dd1eca22b451a80570c820c6c0cc80e90e4224a42ca919e83332264a554057894219ac250862900ae031451a8f65005a0774279893d0b2226dc3ca8807132e3a840cc916d1311015e0628a350c52165402b88e50b21015e0628f650c5216ec45180568b770ef46eb93b512f512863148921018a3d942dd88d9134a28d401681dd127206243ca899310e612822ddc0c5146a16544d1838b12e91286062802d03ba3d944d28503146a268c1e785951bae16ec4c287c70f92041490387bb1d420c1c052869b26c2128437342158376085442346778b821f943f38e990ede4764379464191b20312314c62912590c5e18b81dc8c531dac4d583c90c52244c0ce81c9146a3a343c680b1128a0054409899103ba13b4615899f0e06424406386408c5318a4335902d137a0e2c4c040cd819a4e3a33ac3c90f6919c60c5810506d242d401288668cd70ac406246418f5220347d3433f867e2272174d00b05d10e3ea13893883e30f2c1b4838f09d20b0c85a934503e118ee48389a504aa264a314ca350189126624c802d018918460628601802a240a16dc0c511fd074648981d105b6467a2f9c0c9126917ae064891a8bbb18a419a45c3879244422dfc06102a116ae4ba80c91271)) (q (ReplayFast.packedGroup 6 0x4495b82b526a201e430f825703f901e640c84fd01b20c6c2738d5b18f2058c68f400983ba005c1f683c90316051c004934d0ae215fc5599093007e1c0c04c83ad065601e499982b302830364210407987920fb40ee8017028e062c004934d0afe15c45599093007e1c0c04c83ad214a0cac0a08707114a004403c8beb1ee21aec6b28c9102de382203cc141028e229440c8009269a15c45598707071601e20b4c0d90faa393a03cc3c907da07740c58009269a15fc2b88ab3212600fc3818099075a0cac3d0400983ba005c0a08147114a004440c85fb001252ac383902f02ae0d9414883910d6632040b48cfe8013051c2fd81dd002e0504452801110320f2400481a90aee11c403c841f083a1e2203cc36506461c741b58f8907221acc6e5853d1b4632047118caf1ca2014c10e8078883f3fcc14883910d6600e420f4499805a198418d4471828e0504452881909f9107e640816f1bed0a461c887c083fb0fb41e4818b03fa4d340dd80e300160eb42bb909283fb0fb41e485710afe1d4c84941078056041c1a4833e820f107c171810706760414015835d05ca0cec14881fd05ee1c2440e832883fb0b0c0fe429185860cec4e581fda48a2ef47bf80c703fa0a441944105802e04143e681dc883f0d7c015441d813a4a0214dcd5d1c9638cc14d8e1c8807017c04b85ed264d0dee241803d08810056924837a8023005400843e3802a3f6a1c8c01516390e2e00a8af0815700540554345802a218219fc01513390ca600a897e863700544dd4317802a2702183c01516750bde00a894283ab00540ea42eb802a25b2174c01512550b9600a895885c7005448842db802a2cfa169c01515c90b460e28bbb03050afe1f3888f100e1d045fe81b10d72286215cc271023d0a4ea108eca84df087c6c2426987860ef448e421f9be2087c6da42538fe626c46854243817e4a5a10ac3e70d76081a108ce2f22263472103c6f71012202c79387150ada15120f6ce7113ce39da0f0c5b111b5077e406874710161c54064875d05a213820e9c5b30e4a443c41241d18dc61b9421141cf8b5245520e5c7d11ac907260e48a870d422a220e4c6a317b907165f981bd8d361f0c7ea8e62834b12ec87a41999b060664725846b1c390666237944a826f00544d94107802a263c1aa89a880e7015c1588057110228d400b81dd2016041c2d490250bbe04f48c9807309f504860908ac90d462ad2090c6a10d4e2ada039c01703ba04f4007800d25de113404081df01ae01ca083c057146a005c0ee900b01ef00544dd897f1a56250a039c21100e5039e00a897f2952250a02bc05701a316a400b922d03b9015e00a80571392263c4d483db01a2281c4dd40c5888a157202bc015131e25fc4d483b107ae3c6200bc01700ae03141f5921324621be2062c017246200b40738057018a07b46a240e7802e48c41e6805704ae19c4062802c802f039c00b80f710322e9c89d80e9132224d44f4898a81f72a2458f8ab7161218fc3d640f781ee005c0738a35159e1bec5e980171322257c4c386630c7a13ac34684470fb61f74750879922a21ba4238898b0d36109c083853881ef005c07380f7201e138c4c2899123ba257a07bc0e7002e015c3828f6501f63d9407b40fb926a26244c583db0fed03de5418b0d0f0e2c3a00cc5b30f95005e00b8ba700ae039c89d80e90566206400c80f7077a1a8c3908121068603ec9d08a6482432ae417082b115b103ee16083430eda3b5207bc0f7153e299c4878a8e81ef470c40487770e263b5455e8293165500665d386b3227603a4159881905620db400c80f70d461c8453884df14c903de54f8a67033229d200cc189227603dc08180e9222e0acc5d382b106da00641de86a30e42470c1f388070ede3a847d98137114a4d1415f82e507220b8c1348359154d006605291c3100e3d2c3b7801915de2b241dc82b906b209ba00cd1c310121c4c40387af07ce1aec35388030a3e1b648fb889f0b320d6422f8ac301f62b1200bc6bb0a7e005c36586fb1ced005ea3c805701ce069409086b30df6255c1de91650b52005c0de8a9314d61aec390859b22a2198c00c80e90ffa52744ea8761106906f66b891650a422794224859b0b3e2f4c5974017877a0f3c51a840301d21c845498017165d06962d481071eca1bec2e6857b0a6a408430990050d62081c15e4121a8f226aa07dc0b10959039e00a898f005a03ec5d3805707920acc0de8b450242039c00a8b1d0d6619cc57881a508223a02073c0e7002a26744e084d1128506f602b82b101f5048609080fa834b00540d28aeb0ce6381c6d781e305ae1c8456341a5802a0ef45548aed05d645420cec6bb07ce47da0ccc6a70e3103eea3c802a81a30054073894307b24ffc51a896c819b0f6c068405780ae03ec918897101f648c402b80cd10322e9c89d80e9033a24d44c583e3102d0336066819d03320edc07d923100ae22144c1419981f648c402b8984819b067407d923100ae26140cc83b700362624471898b1296033491f419d81f648c402b8990833303ec918805713220edc0cc895f0b3e199c8ed80a50ff6275491f87b101d21fcc776898a833303ec9188057132216a41e78a351eca100c4c487f3131603a42cf86eb1f8a10e207ed3310dd503ee00a897f00ae03f407d83ed016e1be490940fb80ae) (ReplayFast.packedGroup 6 0x33606689a0868f26d433089ac84e716b4330866315c1053e2cd859f1669033606683db068e09ca066c95107b603344918f09029d07fe35d81dc829f0ed41ed834707fd03360668a350d862592066c0cd132a0d1c98040cd87b60d1c066814f00223c245ae414f826e459449d40cd868e12f44ca80cd12ee19fc0a78d3d130e0d7c1da83b30586004449181ff12c9033615780cc897b0d1c09b83f51eda19343368010819b0d1c38480cd117212f2066c34707ea0cec1aa80cd15a11b0e78a8347826e11243619165068e2652361ced9026e11242d9903b0d7f01f427d46a9921211c44c34347826e11241fa86a914ba26d41a389af0d631beca3746a98d7a0d2435490b1136a506c4d746a9930e1af41ea89b50d461df2352ce751cca19c63688e76897b06b4224925f27b60ecc5684345897a04dc24e81ad089226d42cf8671068a004435285b10a0a0afc80189230fea277c85889868d4b06b4224868da6b607721a2c3e7035a11245d3836d1246168434681dd233a201c40687350e8e4e8c091818101d20434a3a83448d1b06b422482bf136919c60d68449036a15b627d9026897b04dc24e81ad089212f44ca86bd263e2ff40ee880d0b6214143a393a302462d5c2ae8bc70c6241642dd44bd835a112409b86710cea1e0c34681ad089219d43c1873312ca261c4d092e912a215b40748113097a248a346d3db134119d61f38e9d1d324e8c37991c3024619d2338c137035a112433887412746048c40383e723861bcc33ac84b03b919c675091db136919b606889228cd7057c00846678afa17321a5c34b053e4a0466e4665a1d251aa32fc1230705190681281b48ad7070c49643e3838e073448a43bf887e52c421e4345a6762c62174c449036b1b2c5948d6480f301e407340f181e2039a049c2c307d2024a078c88100e6005c90381dd015e0f7444340e787c6039c29f81b50cbe0bdc17483450ad602dc078802c81cf0efc0da865f03ba1aec195828d01cd15ae1df832907390efe0da8107005627fc17443298ad61c020dac65f13960cac32f89cb06520cfc17486a905ca0bdc15a82eb077e06d2194c65f139618a432f82f70c820ca43ff82ea8c83197c4e5864116d5197e1f182e90ad600ac1da81072492137a1f1c56b07c519661e28c608c830f1c9a5456b86560ba4320833f0ad602dc88588071d423bec016464185d20cac35482e507c21af437988071d420ad41758ee5005906de0648c6311a21da435c8747036d14762d1851c87c700ac17483b5020e0cfc1ea83e3161518ee05083ac8c57036465f4629851a0caa082c36902091516126864e8a7b315429e854518d9187e2ed94b88c271064820425f83a2097a308c1c1178518060e08fb88bf746448dd45d58baa2aac56245d58cc6198455245bb8b2e2b7a2dcc15d19e116b659b866515cd165e45780471d4916564c689bd1346506c4db4593936a26541c189ae8b2341ac2e642538d66046c129458f8d66046c4d887f319dd15b61b3865e882b1054944456b8df20e72115cdef1c0a1a0c6ff421d8456370c10e8d98845708ac1128d788a8b118c63d453d88de20ca28dc3b70a3514866fa81651a49037e5d180df213a50ba26ec5732195057e61684dd186e057c686451fa09201bc923451d8cc23cdc470451ba4b22ec2142c2850cd913f62ba906689e7225c81244ed8bae50e2272cc9701e10f461e8919c89c30f6c97d44dfa3a60772238c35b08e11346282850b0239115623d8454898f09ac77344a18fb21a121ebd1431dc90a5e1eb8296893f154c2ea858c89331aec4f14383869e0e0a238c6bb0db9107e0c692810b1a0a7c32c929e87071af41f086a1121646e41c187e4883b0b0c51291a6882f049c8e183d1a25e48d21c8ce4f13ce394a1c5c1e32156362a195c32306520ac417582e507220f1419583eb26350cae15882eb07160caa1c8c391016d0cae158832b016e0bac1c882e486570d94195439185c200b21c5c66300590d2e0c6829f218e187a195c2e507c60f44377432386460acc1944323851e0acc4c0428f85660ad44ae828f056a0acc191832b0782198c4bd89330b364802195c5b3212e00241f692d527d64df4a57832b0ce6169c2e6432b8cc635b465b8d09032a246a191c28f056a0acc8f481dd0cc61aec06c8e7f1d06233413586c685234e1c7d3428f85660a44147431b898e15f480f429185221fd48df8e991266002448d8f251f4e138c81381dc85233b9447a891b216225c2147c4090782198c159897b0b364d7c3fd8713051e4804499428f8d42528409189fd03ba47cc9248901121625ca135c5d725f107ce281935f1e8e15120d4ca0314de198c54e41a78a7a4e620a3c3a7004a0c0a03cc02d00f20b8c1e481a7062e166c05b87ab067d01e605b833f00120bdc1f1851a80132064004900b249216d40f987a5002201e418d802d062e0bac2cf833f07c60d3c13540798012402c0f9801107da16d40dd87a5249220641e480b50352163c15a833f005a0c5c172834b09321a8431f912b0dcd00260048819067e077400b82e300f242c49b5831680f30b8c19f8c2b016d00260048819028e01e451a9091018e0bac20b832883fb30bc6a14147801242441f681bb0ae22acc04b828f007e187c14f81fc80f3002484883ed037615c45598097051e00fc0ee80170792))) (q (q (ReplayFast.packedGroup 6 0x33c27b8ba283c716c42c841d58b321092095c011025613dc00e84e310f60752095c1d5061e004451a80090b52172c2d881dd02a6435436586c11012203447d8f270e8e04aca0a8d2111fe244c1e0866309ae48042b3854c83ab004451a88ff03aa18fc00488fb05ea198c48941d583c60b3c004819307ea23f4159837101ae443406c8cbf19720d8c3bd874903a9078e4818011146a445c05283b903c623f448986630ebe0a3a0f1c3c90432078c1ac8b4504ee42ac5bc4317902e10e4350859b07021ec48ca4307896630d217bc5d3204901c631a80710b623d62175c35f13450ba61f182e59272070449042e38d9607120a8c06126261d2c0a842db830a055c00842d982fe19aa169cd2502c631fa15fc63d003909ce31f8e5e83330664247801c847713c400e41f5804a3ddc87484b1186907c600e8a091a9d06d6223801c82e316cc0154137803200aa083cbcf020b236c01540f787e61c9401540f1931a266a077cba927ee165a03bc0770039033e246853d003902de1ed80ee80f3510400e402d88520072015c0b700f203c4067802b016e01e407380f721620c5c016801b03d503de0678107005601e407382f716c20f6485883171dee00b2078c10501cd033e05b83e914ee01e205bc0b701ce01e4067802d067e1f4c4038ea122e24d7c17180f105d502de016833f00f2039c01587d3100e42c47508baf062d01e603c802b016e039c02b82e306a60ec41ed83fb00f213e401540ef8d7647da03cc0b701ee0c5c35380e700120bdc03c83e7026e0b8c1ad80ef23ee1ae40b882eb005a0ef415a939505c905c61f480e700120bdc1dc871905ca0dac1958189241220bc4058767071104de37c813681ef039c00481710c5203da0b8c0b701ce2e9c171835b00f2002417b83c906560a3406480d70c56104451a89d6829f2acc02b413781ce170c03c40cd9dc607c2047c35b0d7619da00ec01d019901f635080fc803b04dc0a78923003a11244da83c302e20774a508123212e16cc04789fd0d7626bc01886a90b4a0f1403e87f51d321ecc86a931d0a9226544bb85010562107a03ec01d0892053c49189b50b66238403e89ac82e304dc00e84490b6a01f42b6801d011e004422483ed0b6a528c09192490b25007609b801d0b6601f44da8171029e248c5d59277135a0ac44708d4d12ed007611d8171029e248c00e8853136900764c381b51276053c491801d03ea173c4ca41f5829e248c00e83c3011e3db43e991eb142500760b8808f029e248c50b8b39268e00741c28ae7056247b457e41b5927607d40da4041804a010413f80bd0322026429141f5829e248c2e78345166e04dc0478a1726b612bc59e41b5836a24ec4ca8137011e053c49182bf1eda285a0b8c73d10021ccc74c817104e60b4c0fa814f12463b9453686f5056229e20fac23b03ea1ccc74e8735026e053c49185b7057e106c58b42d382e208ec0fa8735029e248c13991c91532106c58a427382e208ec0fa87351632106c54d417184e604dc11d94a102461cdc398814f12460b4c9249027132a0d3c4d780ed02e10b4e39987b3026e0774a508123246a0b4c2d289ae85a704dc7f08273826e16cc35f423b811e24220fac23b0e6e1cc40fa8137011e053c4918a17167a2804091812729422a6a11dc73d10021ccc74c814f12463bec7608995249246ec54d41f58e7a20040a78efb124506f69f093e6811f04dc0de81f523d2402c224823b132a09cc1b982d326ee023a169d2cb0ca20904327427383ea402c2248137037a47a416d423b87d20db4888839d027e1f341ca86b303060cbc11d865083eb04dc0de814f124609cc16983e906da44448b283c7089226d416786a305b235c40fa8b210462216a16dc6b3116235c2169c273132a0b041a18137036a1124a508d3b03b909ce0de82d3089209cc1698449037a0b6c88883c716322b443318d6d098e3d7413588cd0d8e1a9216dc2e905a704dc0de814f12460fb4a50946f242607740918b1513b22c62139c39d036906f61948995097a402c0ee81bd05b616cca50812321aa20247939235167248f435b41bd897a402c0ee8329132a053c49183c30b460b4c2d994a102460f848ce93c901fa276427288071d424a2413981bd22f6238435b8681162509ce571830704e506f61b983ed0a620ad432781bc89cb053c491919d100e3a8477243078d021ada169c14f1246402c194899505a6502418344bd865211242d684bd05b62cdc2d386810c8112f62d686f908920ca44ca814f124606d42d8807d152e1f4c15f8807244e2cd2169c0f105a50ca625e832922ca13942d6c9b51276053c646892289cb11240a7892311ba2cdc54b84e50b9e2c4a194c14f065112f60a783290b4e1a048129165089207744da893b029e248c2e78c97130d053e0a785af019a0f2409b84bd0b5a005c88881dd0d0240922d6c9090b5a033409b80090892053c257868c8b5b0334004893a897b053c0668137001211240da84af8b6201f21ffc12308e10d1e1b09394829f04dc1a389b5029e12bc1ff93d7130d12be3fe879f0fea26d40669117014a0d1c25e859f095d12f674c80cd001246ec54b414f936a0334858814f0b523b7c008800908920d1c49d89af22d6106e7b6841b13290ffe1ff814f2162479458943ff8dce277c3508b1321622cd21d9c5050ca9) (ReplayFast.packedGroup 6 0x59e61781fd187a059c68744c78436374a16ed19d062e201c0748ea122760b748a844af82465282234cd111bce150c6fc440d9a4e058c64144078ba200aa1efc85f28ba21aa1e3d2bb215a13321e0d13d12310e462d48017226a0772190c6bd262e3eaa0b9c07702e50c3e3fe879f083903361f780cc85bb0f0c1e0891885a718243484215836a119c10a4295805616c40ee86bb0df607b2121c5a1124108e62d881ed0b8a0e420cec3c7222103ee2e89133090215ec85040d38056067407980fb0c7e05e411c8d6f01a611ec2428320847300ac0ce80f302f2104419540fb81f603cc0bd802b033a44ec0bc94a106da0cec11c8a1f14660f7c5ac86bd0de628e440381e11d4228ec9eb8a36847303ec0ce836d12b648a44a640fb833a0dcc4a5863f01e606741b9802b0472262c12180fb01a635bc23d84f706da05e430c81f9010202141b9817b227616c419588e70252101c206850b0d322ccc418829501324a6c52c8cb281f708e4079819d06e605e4015836d067603ec23d82d30ac2077207dd4a109e6077435980fb0d423982121c30f01a508e60798081033a00ac0bc817b048635bc11781dd05a642e418790cc845f11ec23b90cc81e706741b9817b005644ec0bc94a106da0cec327823908d20ca425780f3045e1acc6ae8cfd1cc206540e48cab224e00dc96f422f9492292c8b78a4481e700ac0ce864f047211a4194837302f605e425786b322760db419d80f3045e1a9c730422f949e3abc52f40f380560674327823908d20ca41b9817b02f212bc35980f30fe63412079c02b033a193c11c846906520cec0bc836d294205ec1b984af01e601d426381c90d460b7459586bd17fa20243ad822e898f00ac0ce864f047211a4194837302f605e425786b3082239ea079c0f319f912be2d28ea50a0a1fbc5ab44698056067411c837302f644ec1b6833b095e0afc89c8a33155e11a455e44af8d363a9409044699df61a8c895432185a6077211cc19d0c9e07746b782bf0d76398a0cec02b02f208e40ce903d08d24b7a156c897226908e6042802b033a006415d419d88da067425741f98322063c41841cb8c3e414a0cec4e5007a07e411c8179033a07e42638fcd03ba072c0d68eff0576131c4f386cb06420ab2275c3cb2349139627281f90c9d139626381f9033a3f3423744c7805607e40bc829b245911be1c38d5c88d7352c2318d54870f35442238d4a86a344d414dc573112e44b447341f982f611b40ce8085053607741a8838707ce253c0ee833b263e264c1b489850d7618fc8ce8d651012187c38981f920a645fc69c82dd19c50e1e19d83b508b50d4619d8921183e247c1b48386865716c42e885cd08f64bda14dc29b0056078419589a3191a26aa195c33b0efe0a6e01581e1033a11b449289210a3624b20cec46d08d611bc0ce8917122a0fdc273868684871694121924e833b0cec235835108da11bc0ce80a508d60fdc0e1851d1355090e2d890c308ee090a0cec46b08da11bc1fb819d01020a6c861817b065606542738cf88657139c653429b88da11ac23783f7033a00ac0bc817b06760a6c19f85a50a72493c29a869b03ba140426e847b090a0cac1a8c77f12710cae2d0818709ca124c31f82d30d720d4436d429b853611b4263836906561af41f381c31e4226aa263c29b0386261435380f30a1e05ec35986fb1a150a6e2358939076a0cec3f68938848713742ae419d88de11ac236817b033a0194046803d006e090c1fb84f904860674032808d006e00ac0bd85a5174214143f882bf098d090e0ce8065011a00ac12185a5174214147e6424388de11ac236817909d624520cec46f08d611b40bd829b0486067410782bf177613c227cc33f005a33cc0ca8ca089e313c427c83f7005a0cfe19f893e89f333d40ca8ca289e33874560892689d7083c1fb833f005a345c77f8e7889cb070c4a7419d88de11ac236817902f60cec2728be30a72077434d864f033a0afc1218cfd0dc232ac3f281951d32473c513419d86760672272c02b08de05ec01e83bf2086077421ec2bf036a38ca14dc46f005605ec26e829b05f700f417d843c853711ac32782bf0535138671c8e510872388a17dc5a505f5135e2d884dd145a13ca247c5750ccd11be0bc802b091e11ac80784f7061e3bfc23744c799fa12f60ca8caa891f11ac24744af867624e43bf8914891f24e42368915076a0cec3f6446f857e449a0dfc1bf1c2111b6068802a88d700ac0bc85b303760fcc15d446982f200ac2d981bb07e64df481e42ad855a095c15e445b8d761382216c45b085910ae22d842a8407116c101401d88da0072233c4eb00391196235801c88c711a400e446188ce007222fc46500391176231801c8893118400e444788be007221cc45d003910a6237801c8653190c00e42d3865238ca03ec59b00f9024e1b2809281bf037406f41d385a63582088c11103a5109612b8d14829f462c0a7441d8b3e20e21e8c3db07a10d5e0ad835688370da420e43b98aa61a520a3c399028d0dee304837a837306e435b43b187ca15a2000c3c30001043e001810e871307445be43639f9a52040cc435389ba4e221a2c6091a25045e0078116868714145149031026604b219fc92703862692195c9930386247a194cd230a86398a187c4850a89072e0e58d0c85eb27742c6428f8916)) (q (ReplayFast.packedGroup 6 0x4f849d88041003e22fc15882b51fbe1964182809b0a46132404992e1174615dc2bf80310c42122c86b85e50ab2187c07a408b805648c4008913b022600242d4818b078a06dc1598425039e022c49f894522e224da045c02b0b5206dc212818b078a44ec08982b3039e445c05291bb100e1e740458997083a267a045c02b036e0f9c2d4842503160f1489d811305660fac0e78c392462004488b80090642022c20884ec836f00ac88b80a5001206dc49e894512660f9437a8385900e1e7420e41b7805644ec08983e7036e25ec6a089b6836f00ac88b80a50a220d941f482c32376201c3ce8ea10c0e10748a88979070a06da303c60713791446004802b246200442889171137a2514303cd2b130114464cb89371a5625ca276c011056219cc9d390191f863da40e98f391e6a1abc25541cf87d60d94161886711120ac427687910ac63f0c62b408b8056073c1e69115246200442d4808b073a17342d881dd02a61b2c0ff840d203207561588140839f00ac91880110c0e071c85889a5129e268c303802b079a445405281cf01d248c400885a907ce0754378873a83ab0d842cc818909c618fc24991bb100e20240ea870d0e2614443704607805648c400885a9011624bc49c8607204a07741ed86f08c0f022c49784e30c7e151e79793aa861b26f42a38978812f19ac33f408b8116002415e408b8056002438282ba80bb16c428290a109021ada00cc083003101562d2808b176e3372029c64f004e1922028ce1f1cba111c71a404f99a21b4c667404d87ee19844968945038626aa014d2c90a45009e79c866d1c9e2eec11b82490cda182c30386470c72175c10c84ff0052013c86c8f6321ca1a5402681830d7e009c770887911f5009e69f8d631a6e34344658026809f0924323860b0c12181c10c86c30d7e013c02a80531b81013e34c86a702de009c6c984491b2d009e013871e8053175c124864709fe13ec2d3860b0c1218143038219009e0c3404b868d005231ac6398c65189a316c01a90e10e9a1d543e2805d0d9a30c2014c0291bca365470b8d4b004e28fa014c6d9005211240298de91b36354c51e90e0809f0924323860b0c12181c10c8051009e1a363548c94809f1a3436d8de51b2a352c6618027009d1b6e0148449198e37a46cd8d53009f43843a7804e8d1b31ac6398c65189a316c01a90e10d1a324a028c6070492191c30490e50c1608647138c851bf639d46d38d29005243843a780508db337142248c5a8d9b0a3495546c3986e352c2248d508d7f3ce463f4097813e025c26746a99c5a112472346a798be378c2248de68d33388c71c844919011a5684b86fa8d1b1d343aa868c8d23386463a84491c5d19fe33f8e1a8d1b01741468ffc8d0f41348ae46818b8e2c6a33fce31089231da33bc6a30e2119d61f38ef08cdb191c233466b8cd610e422f8c688cd7384c2328c708ccf344c29685d707c600347b1465d97f210a4601464d8c9a31f2328d3a900de057a326c45f1c69190e889817e8c83457484491131e1d18f688980788c77451436c4233846618a2315ce5d1c6a118463e46298b623d3c79488e68bf731f470f801d1cb916de31d858c8b2731f470f84491c6913862328e1e894f0b6c38581988827138483081c487c7176421b849a86cf39942148e5485cb3e5c67941739c4e39542328c8481cf039c1b385c70b6e169c14d801102e60b946b3436781ce22f40b942e5a4920f8a0b9c0e70b4e0a6c00885a50b6e05cc92482e507d20f141b2943b0bf605341b384130b8e18640cc43678122416c149c23f0cb105ce07385a7053600442d285b70b260a4c6b385c71a963df487a943b1abe0cec1b381731aaa129c64c429381ce16942d3836528760a4a2c9c0e7084e0a4c2c9461986ca0f1416194370c9e3d04235c2370bc90a4e1b283c50b4a0b0c235864f0526090418245fb86ca0f1414d80e70b4a16dc16180130d8a4d949d4905b073a171c0cc94370c91164e07385a7053600442d285b70b2617ec59791c9166117ee07385a5005a269214dc0e7027e0da414d818288d7359c2e3846b1ab917461b482c3078a2fbc9b28183021241f2073c5b701cd170e5f790610bc90c9e2b88573064d16de2d4802a864f0c9c2ad45b5857e1b7a2a5c1b50a950576238815d011d16be23382bf10f10c6e08d8cfe842332a46ab40db8056036ca50812b0022077447d88f9122646ec8e082150b460f0c403890d09ee20f206dc1dd042200ac06d801102460c6c091910d0bf623ea2d6c15325520fb42d992ac863716cc80f85ac81b70a34015821106460c6c32e80db05210c6e0088123063616b624c890c842306d488981230b5a119c10884ff212e3f4471b45ad842a23ea077c1e1212e16cc0c69027186a125c2588813291e045420c830d01dd165e7c994288623039418843ff87fe06ea2cac1b518d905ce5978abf1662294c1e181728b2729540168a528b2333046628447199515d6069803725b515b665585699942111c6524567978e07122a6d42103890976752944f1a61095e00b81dc817b097412b80bc8a93398c2238e248a8b0dd406940d588de011c4614069812e3f7403480d48a7b065448b834d123d14d62d88c348a37021c06944f981ae035403394a085c326f4170895289e30fd449280d10022071c49e44e58d7a16520fec6750f05) (ReplayFast.packedGroup 6 0x3a6437986b9011e257c30088ff027e0db413889b883bf006c0ee802b016e25a4077893100f625841f3859b0d42073c3fa8e990de61ae42d49117227600fc0ef86b303de0824812836d05a108260f7802b0b6213442af41ef827e3fca0efc08b1a5e19ea0e7c08f1da2277c48c895f01160b0c1b2867b029a3e2c1978209056d01ee3e98f1f00f503be0159249201652844b0865f11fd02de015801b03ba16c405b8931249222444b080c707c203bc80f88eb12cd03be2d28fe1249200c407784fa816f00ac1f385b1039e407c4b38f2b016d073e15f802b034f409c2718878832f409c2d8813f06da523481881830c62115205bd3d711c2065c4af408f805616c41cf83a107a60fac1f683e912ba24c44b086bd0de625bc4038ea100f625a42d285050b1a12440ef407b805645c48b6914d11fe257c91889188037006c4b1807b12d200ac4b782dd07020f9c4fe84af126101ee00d8963011e257c03d89312386201c4068ea10e8e02dc47f8519032f42c448c40b78056005c1b9810d030224640c2806112de3b4434d8bf504b901ee35d801b12c600ac1f685b3266e01ec298946f037201b203dc02b12de002448c85a30786425c06394a10b660fb40c6808f12be0f1429f807b058600a480f8031075a0d2c1288eb312b901ee47f802b0b664cdc29f896119ba4aa41f080fd16ce2094378869b1706251a00dc96f07ea00ac00d896900f61ac4498407ba39e20343a388070e6a25bc00d83db0d7602dc1fa8829005601ec47f80d11232168c0e181b10002457a05bc96f0d46023c4b18355016d023e0158197011e23fc00b8919077625bc2d18c9701fa24c48b28960811f25bc0cb802b077a0d6c04791f90781065e351896e819303244b94151937a24b4054896e81bf25344a589172452256a02ac06100a902fe7018de5088e37a204fd23100e501b67e186731cd50176036805d013e2e8c02384430c1200a42b3409f86122da416d405d80da00a41e2805d01be2e8c086945925960c141d283a7013e344c1a28566813f00ac00885271746169405f81970b8a11cc2c68151034e156c24f800d013e1c947b441a78b5a054c607815482a300aca468150832f00ac7f0902502a6054636581ff022710346b240bf8056410c240902505c5017601585a500da00a41e2830306120b6c162852505f608bc240805d1fc2077436581ff1aca23140c08469002205ac0b28cde80db00ac8798f7700da0bb417782db1a62120426e406d82260ac4879802b01b201b48f48c0b160901b61e280bf02260ac401590f30052036403685ad021a3b3c07d81f9160901b60368ead0021044e84a82b3008101b62908d6080833f0c339806c80530f14015839d07d20b0c01485b10082063c01290f30226169428286731f86301c0db411385860fa41b283c505620ad40898151267205140a68b0503223e020c7c2c306ca0f144e9865882a3435c10b41138b0616142c38509075a09f42cb92c8808300ac01485b105860d941e2804102a20ac415a84c9031e435c10b848b0a0a1424031811325a5063e1f48365078a4ce42f285ff029a1564245862116f642d20a8c041005600a42d882c307d20d941e286731f86301c0a884c9004e08dc322824103a24ce42f282cb0cb20c142a9852f036d05463398fc3180e00a402082c3078a01b4159815118120a8a0a8c2c307d20d941e293390bca17fc0a68559034e122a036c0d91ccd010616183c50062186402086731f8607bc60385c30546435c11a85fa80831864018808b00820b0c1f48365078a0ac415a82bf00da05442378c03075a4b8413e827b2592014434d818f267222d403c418f84a219f47158cb5095224944de8979030e3b440cb83b10fe9054686b85c280db022c1ce804105860d941e290b505022c1460381cf172d00a61618365078a00a405f806c805300a41b2839d05b60d941e290b5028e0b0c11f803b27320e8c5829281031e07e42df808917dd01b61ce802917ea05441b283c5216a022c02082c300da11bc0f78281160a0afc02881cf96ea2fa45af84a9032a2492014c2c306ca0f14014861900da02fc0e781ef8ce63f0c02841cf80da186415a807924321e5c0318bee817f3ddca35406d8ff2170a014c02b01160e7402082c307d20d941e280bf00da15e42d285c7075a2f240e784c902a2090401441cf87d20d940cc848700ca044c0e782b70c421a720e7c039010e08d49cb411385620ad4310809280db00ac03682b509920ac41e2808b06ca0fa41618041017e0364089818d0b0e16042c58c1901ae3de431f8949019224ba089c39d056a132415882c307d20d941e283ad04fa096412d92c909f22e8c39281130b1a17e429490ee822717140cc88692182004a036c3c501160d941f482c300560e7402080bf0ce63f0c60383ad00da00a408992c5048208fc11893390bca1164245848d21e6149c2e281b78b6e0bd2089c1ef0c3e0a6415b406d85860f141f483ad06ca2e8c0a881130bae176430f801306620a642f7806d0426098c11a85b700e2122a0a8c4c9046e42342f2411385860f141f483ad073a0d94089833105320adc11a8f550915044e8208f510c6618c408681010a524ce42458487218205442e2841e817f0eac1d48025060a02fc33980f59f86302205fc28b0c1a0a12020c2c307d20d941e280bf0186)))) (q (q (q (ReplayFast.packedGroup 6 0x69c23d848513da051c01c80891f6215746028025074e0c141d483ab074252fca10872c811300ac044857f0aee17341d585850caa1bec15a80f48113051c01c857f0742161431080890aba4ce436581bda97e30120d3cb4f005616241d585850afe15dc2e688c900222e540b78b6317a90696015857f075616242c285770b9a23242bb8585034a27c45b985371361069601283a9075615fc2bb8585037a046c32a828b01e901b60ff806c833f3dcc8284197a35200aa0aac23b000101e62458078826b0abc51a8134829f23cc015413580560ac404f801106fe1bec1ab8dfa82272ccc853411182ea4eca077c2b301ad039e35d811281633a34854878d016203747f9801f027a095a065c60f17c1024e15f8f5a80e7032c073819f0df602dc09f83e903061f340cb8081010a021c0498c4f05920adc039811e81cf1be4065c0b7027e00ac065836d0656060a065c02b016e04fc19582df057502de05b84ff01cd02de0aa803101ce02dc09f91650b62171c0d380ef173a1f348c788e70072032c2c1850b0416053c0d284fb02221c6c03f9405039204d419481208393398489381c8834f055409f8183033f0db437d41118c9e0dbc013811082ab023c09f815500560e4489a82ad02fe060c193829b0d8a505c7b14155827e0d4401541359c4638e42238e6081cf039c203411181d6177432440e7827e039c0888183064e049e812802a822304fc26b802a81cf04fc0738b9d01df0dbc06940e7827e3af4073833506da13cc38040e7806204fc36285550a9e3d8c006800301d60664073817f01de12d426180fd9a6600aa077c70b087e0f8c29640eb8c9e009c7a040e78cba2d3205bc02b01ce065c05b40e78df6039a05bc02b006204fc35982fd016e4bf2073c02b23d2039c1b486b281cf412c09f83508197039c89a813f06d22e742b085d10df502de09f8369173a15841a882ff09d202dc11a9310816f2fbc37d40a786b619da03ec00100b30f0c8ff87fd0fbe1e7c3fa87a31d3219842d08187092646ec273851d0dde18748858fed236a1eec34284db014e111c2a0805901961ca4101400180fa24f405b898901d6268c0458925109e26f42d180ef132e1f4c403880d0e6a3a843a38ed1229a1a6c4db80fd1eda4cac00093a281fb02dc4c480eb1346022c492807d127a07040088373021a017429c40ef816e26240758029134503ae0778925076a03ac74940ef816e2624015923100220d7c4de80eb00fa24f41ec802b1dee2b540fe89b681d70fd405b898900fa24f401583f7038e48c400840b780fa24f401580b7134603ac0e184f081d702dca0189a2816f02dc00880eb124a26f403e8601127903ae05b801106b603ac167807d127a00ac88b913b01d200fc1f3936f03ba16c426889bd0d4603bc80187e50fea23d44b382b511aa254c51486b922fd03be03e893d016e0044075835b0e86265c4de83bd136e215c1a3836b12a503ae015807d127a02dc00881c1124a03ac4de83bd01de0ad44a983470c7e069c4db40ef805626f41de9117014a259c7e182e10ebe0c8a075c07d127a02dc00881dd024e03f205bc07d127a02dc4db8ba7124a03ac0ee8c97137903ae01580b7136e2e9c49289bd2452065c4cb40b7859e01f449e802b0a1e02dc4cb836d137a1acc1de91510fea3a640758925013e3f0c3398df317f903ae05b8997137a0ef41b691510ff61ec43fa8e9907d2143c167807d127a064c62381dd027e1f340c18bfd00721ae415c40b7a81626f203ec0eb132e49240ee80ef131201f4008802b016e268ca50812301fb11c44de40eb81de262403e801106820b0405b89a300122494075911f137903be05b89a3005600a44cb83c500fa00444de8009124a168c1e190972942019c09180c70b6606341f08383136e169407781dd204e141427186551d2e454c7e18491056216340128fee81df169429f80fd02aa1a6c28381010a6d01f601580b7134626f400489250b460f0c8b2900b132e0774077898906e6017403e80fd136e1a6c92b40ef805645944cb80b713460f8480581dd137a00249e48924816f26f408881dd01de262401585b3026a004405b899707e20ffa09ac11103ba03bc4c4802b22ca04d44cb411181de26249248997067a26f405b819f002103be01580ef002245944cb81cd03ba2e4c08841cd805603bc0089165132e0d249188ec91249067e5c9830c81df0fd401580ef124a216485884e5132d044614b897881df07341fa82eb137a168c1ed83b50056308c1fc85bd01d226dc34d8ea508b60772068c297005502de0158c0d04aa249461589b70b52077428280b70726067c88a40b78b520b9c392811127f2275200dd17d00550056015801b03ba01ec4b1801511fe034448c8a411d2600ac0e1893122ca2e4c05b401580f6258c1af801b03ba00540e389312492258435e80ef12d2506c4b740ef838e24c49248961039a246401585e7052e257200ac07b12c60f6c1af802b002a24c44b78ef715aa07f44b44015802a25ba05bc95d052e258200ac07b12c60f6c1af815b0056006c0ee83b71dee0ff44b48785111e24648588014811f47a4015407b92de006c0ee80b712d203bc498807b12c20f9c350859b039e1fd474c86f30d72077c48c808f0b9e004c0e0813f11fd023e48c896901de24c403d896107ce166c35081cf0fea) (ReplayFast.packedGroup 6 0x414a0d7c2ef01960cac0008e4b019606ba108c615038906be2518e5c8253035401982ef07ca032c19582f504da034c05b838d011a48641b7929300760604094855920ae39741df8d9d1bda371c108831482530bd40fe855b20be38ca06ac3e501a60184a0280650102018c92180b701aa04a471940d58c720e1c2c88de71a3637041fb81af04462982019c0d30066021401b803b007202dc06a8ced1b0a089c17c8de71e9e18e469f8c9f043e3eda17cc64f1be1035606980330072060401b8227010a02dc01d80d51e9e156482b82f907c60afc1fc8dcd062b086c51983151cc50fe625e8d5c87c70f8c1148d0119d20c544a643e39a0e33ac18a821b12990be61138c9d19ce373417c81951a6d0be66cf8da504460c5451940d59776034c01c8037044e021401d83e501aa38cc2b48cf71b2e065411489168067023423d848507c638cc1f28e1101a60f940ba8de7027e02340888cf705f23704111803316e2365c36a86d71c7638e430a8f50806700cc2fb87510f2610b428b86d51c7238ec7fa8e3685f3034c6f3832505f10f8e04683f907c50bfe17f86b287f311ec79c8e3687c711ec24283e31c650fde3de8d1a87c711ec1a9850907ca044406986af07c6379a088c1fd03de085c2828b9f17420d44088808c87cb07f41f28217173e430a1f2c3d901a6379c1bd83d9007a38cc1f28cf702ea0d4c17a84811d760f8a1f2c1fd07b20dec719803d01a603a496d810516d20f8e36b8e3887b300f403288488253158431281fd02510e36002800d0119091e2238e648477021c065849d047619841078e1b010e02dc136802d1332091c6f5838d056a0d244d2438d924e1274061838d12d10efe2518000876f17ac48a42f78c120bda027c04f19790ece0a381911e0905ee0fe817a875707f402980eb17f50ea6282835085f7014c0758a2082f707bc1d940cb824e051c065817b1666014c1d48127028e05ec1ec821701960eac5998053173619cc14382fb056208f217dc489141611340938147042e0bbc06b8ba501f200043f984e71ca105ee093821701960eac0cc817b02ea0bec8328127028e00042738ff6849b139c00040cb819618341df83b7049a049c0a3821707c631042b143e389820eda065c3b7049a06040938147042e032c1ec83c1090e027a1dfc3b7024e051c1df83d99666429c0438052877f049c10b86b3076e09340c0814701960efc24383c18ab207121dfc6b30fe6104a126c127028e085c06581fd05ea034c43785450a36093429587f30777394471184631cc10ede0c28407082208f21d8c56b12890ea609382170a3605dc17d8a7307560ea40cc43ab808e3dea1d4d0a706ee08f21d3c40705d611e45e643a585a22ecc14d43a3816e0de21d0cebb03890e4e0da83291c650e4672f8e4f08ba38da1c1c6310a99027e04f8e191c22117470e409f813e38bc2238e4a813f10e42318e328057027c01543818d0200aa1b7c6290055006600c802a80ab01540154233846600aa11cc239005508be117802a81f703ec0154361872200aa1abd48d00550ab6156802a86a7239c0154351a14200aa1a5c53500550d1e27c802a868b1ce4015407180e200aa1a0c35300550a3e147802a83c30784015412b825600aa19ec77300550cae84f802a864f123c01543218cf200aa186cab10055078e0f1802a86070efc015426d84da00aa17ec5bb00550bee279802a85ef0bdc01542f589ba00aa177c4fd00550bb6899802a85d744d401542e790ba00aa170c70500550b7e464802a85bb223401542d196ae00aa165cc1500550b26869802a858b3d5c01542c1975200aa0dcc1b900550ae65e9802a853722bc01542998a6200aa14bcea500550a1689d802a84fb5284015427ba96600aa131d25b0055097684b802a84b751bc0154259a46200aa12ad1150055090688b802a847b403c0154235a2ca00aa118c5df0055089e4ea802a842f409c01542138ba600aa105d013005508267f0802a840b1adc01542039ea600aa0fec5b1005507be2d2802a83bf13dc01541cf8b9a00aa0e6c5cb005507262e4802a837b171c01541a58b8a00aa0a3c5a700550226413802a80eb00ac2bb857f0b9a1bec01585770afe1734208802b00ea15fc1d585890b0a15dc2e688c90112069404f8011028e03641b08bde828f06941588146834b00ac04485770afe0eac2c485850b9a1a0446486731f862ed45ed8229044e305c2428b52811300ac2bf83ab0b1216142bb85cd119202240a382b5056619cc06c8fc318410226015857f0aee17342c483ab0b0a232403a8089028f00ac2bf85772455022604580011296256c1de8d3480eb00ac2bf83ab0b1216142bb85cd0d02232401286e507521b8c04486fb00ea12143448b8108f22d8c0c1818501ba0694264813f277603d446784ab023e2d3c5ea803f028e0a2c2ea41a58afe161498c855b169e2f540a384f51821051e1138ad280eb00ac2bf85770b9a0eac2c485850d021bec46481a5028e01d42088b8916a9051e01581a50afe15dc2e683ab0b12161434086fb08222d3c2408c0507420e9c11e94bf040a06f4197813f02ea051c30941bda6ee2f1c397810d200d069e48b807d12b50696015857f075616242c285770b9a1a0423d8b63030611640de40f5a77614ca044c02b0afe0eac2c485850aee173434088c9034a)) (q (ReplayFast.packedGroup 6 0x1842f882f9034a12c47c9823f25fd0be6149810d06c615141fc822101563f3417c823d056603641c84363821a06141b986fb06810d0e0f3834286830be408681ef05d607741a085450c8610f21a0c1ef05d6077417c8ecf1f9a10f217cc293021a0be41ba864e85f33b3c12583f8852704341a882f506822eec08681ef06a215ec0e786fb068204342a2818100c20efc17c83a91f9a07741b1829302b10d8e1f6829908250be608683a906823f342a281dd25b600ec20f86590d960d8c27a832905f1107e08681ef06a215ec1ccc6fb039d0d0608683a9030a05fc1ba864f0c79088627d81ef021a08f417a837328560d4401e8ece82bb077c1a040698d460ef40ae405f80be01a2074c0d901d2013c5ff86bb062e08844aa4075873201d2174c2e91ab9104e35d8362841f0924107440d8a0a0eac00e42ab81b20aac07b43ff8b3e16644e143fd9082248211dc1ef021a35d210ec21d0475091e71e82471c4d0fe60c2803d25b50d4e1a98d5087ef2f3c0e643e583fa157483a855e8337060c0cd818485ef033c244804705ed0f8e1368256847721c4621416782e239f208bc0e9032d040608d8fcb078a4c1a00fc0d902cd00760cc81df003a0ea400f850503de07f411d84b30202045c12081158df6023a080c29b00f210647b1401f85361aac28281ef0202043438b811503fa077c5db83ab00f2007c11d801d969a300c00e8be4803f125424b8423089e007a1dfc1ef020222aa1ddc2b11ff639c20cad3c71f220dcc0ca41d983b22a8c301438d857a20ec15d40ed938603b4496437b920a244c681890685a70a9407b416d925e070448b409782da0bf404b845f1c9905b60b682fd0c9a38c204bc16d05fa025c1bd82d3191d0dee17e816d06f631c463b845d190d0dee1bd842908be38fa1bdce5708c238c217ec16d0c5605b417e85928607251403e891485fb498473340ef81de014a0b6c16d084e0b7c2fd416d857e397418182fd057e05b460394811ede000ca19834b0962085a181c2bf05be38a217ec2bf02da0e3460382fd09f6138470d42fd960e07f41bd8303000a000c7b187e10bae10ec7c982fc82db305c5f6860902d90e3615f8c69190e43ec6474387a93e0e04318915d06f63d8c00183028703051c258868686f7199c38543638a9238ea1a9cd5d08ba355219cc37f06720df21a6ce55190a117c71e43258a0a0eaa16fc62700a50b6e6428e65003a389a088ce370222388211dc381039d027e04f8b3300a5027e11d8b9b013e055416d84fb033244b416f423b813e13ec11d409f85b613ec04f42db85b6104427d823c862b320c73184611c750b6e89289c705b50bfe17f8de685f31aec2a48e4085d330dc2308d5085bf0eec72986d11c950b060168e18849307f40f78bb6816f1a4405b8c67087231b211dc217160e0d8a113c2e9175903be077862501e61aec0ee86fb03c506be0da8e448223112463f40f38c9e0444311824904960ad4159818301e604e4135859301ae00543318bff1999065676794208223193c124824b030a18940239433058203ce0ee86bb01df18943118e6e816f1a4422f84651c2102ae01a844503fa051c08280510a0a2e841ab82c10062079a039c08303fa0414039900b0a36021c06b80d9056e00ac0d3863f1bfe335c1a680c9126d021604380850902044404181fd020a0ac43398fc3015609640d3863f1cb902ae35987f31cd102160418085006a11140fe82f50aba04fc0fe81cd05ea121c1098bc70ab5020e0438035088a07f424282f50aba156c09f931880a300d405b81af05f203cc16f8175044e0c5412582f901e60b7c01a80b7035e05d41138315010600c422282ff00a2027c27d81e70daa1522028c035088a06bc05b82f9201603cc16f8175044e0c5402880ef0b21014601a81af088a11bc17c80f305be05d467e80ab1956031c05b900b044e0c540ca805105662ffa028c035016e06bc17c80f305be05d41138315010604cc030807d006a11140a3870f024e005425f866300a106564968927123e1a8435e863b0fa502ae01a80b7035e0be407982df02ea089c18a83f502b60654055892d093a13ec11d4315888a193c2ba846f05fe0afc655853d19f903ce1bb80f285bf02dc01a844505be0bec06a42ff9be2111c6f14227826601840ba826d044e1c6c27d42f9a53211b40d780b7006a111423780d5043e0cfc15f8c011c3a0b7c0ba8cfd0a2614549488467088a164426c870d0fb61a2a16fcb8b06a5087e0fe81391f5d079e0fe83dd0aa60eca0d7c03d08823aec1bd80b7006a11145e384ef038904a610b808f0a0a13ec04cc4b105bd00d601a80330132021c03f907101ab0afc72f4099806a00cc04382bf1c6500d6125803387ca03540198129035e0afc17c8639090e17dc0fe81cd0af215dc06584070222034c7c28ff70ab21acc7a88181059e03e430a82ff1b3a087c01a8b6503ce1d443c9842b094a0264506840904790be617780cb065609320d7c12901aa00cc1f28e1901961a0c70f412987ca04a40d78e1c843f034c0c088a909d24c420d7c0d500660bd40fe81af20ae087c2ad41afa0ae07f406a803305ea0f9408880d30ab615746f08d91064a36840ba8dbf1c2a0c2410d8120825307f406a803307ca0bd408880d3025206bc23e855b0aba36840ba821f06121fcc71c421f8c16) (ReplayFast.packedGroup 6 0xac0c2818301ba01bc22c8f59008a056412d8382808b0fa41988395222101060028f5504ae00ac20881850306037403784590082051c0ef82090332043c0ac842f0bca047a020c0050822060c0378f590bc2178c22c818501ba103c2048f55005601040cc8075034a06f40228159031a09744b5858d0a1a02042f6910928a5011601585e508320712020c4110306093422c802b08e63e12015c005008a0db412b818507d200ac0208271028203bc0258027056a08dc198869300a219cc027404b80560104022836d030a03bc0a0800504ae0fa4138804b00a3077c0a7810f023d012e022836d00560104002819503ba044c25581d51f850116015800504ae03bc022810503be053c15c81710912043c208840f03ba18240c28183207e03740ac811f00960acc060404b8306019c0c280411796065407482b1106e1faa022c02b0082001402290ab01910116015800500820ad40364041800a011407581df0096072c15a80408097001431282b30c3e192a022c625000a101c07586cb0c3e1b1c6b7848907d2414c2f481851d720ad402388cd2002084c20782b31056186c1e38072805700ac00282568057189c002802b1d62060a015c2df08f200141bb851f05be11d423c8377032a0b241778627214e0cac1b980050302505c7ac4005808a00141d582fb00a615440794005808a00140f78081042e141423c847f01ea0224347829a800b011408a802b06e60ddc002829d0822102c2028321074e04dc1dd804b0d2e4bc415b4005808a00ac1bb8373000a014488c8411009707841b08407074e030c23f804a80a30114015837708220eea015c0450106078431c900b030a09340158103019500ae02280d30c4a0784042811301060654015804f9f8612aa015c04500a2034c31281e1010611fc0c2824d030604cc31c802b0562013c08f40d3808a0784042808300a211fc0c2824d030604cc09f86390c96176c06980df00560ac408f86c9009f013c79840df808a021432585db0106060c09f81e1022606547e186c90955034e022808303c206148058103049a18e4065c879060502160f08085056a19ca042c2b5008a009c0f080830306402c04285830772142434486af095606a415980d90cb609445ad8322810b01140288479011219140418183027e07843648f3b00e73f0c733405183c209340658051056a3f0c7264051808a020c0c1813f03c2061412682f505ee189c028826d034d014610c864b06de182c5c34045808a014401a844503fa07bc040850521020d5c0ba8b9080a30114028808500e501460288044811f0ddc0694045808a0dcc1bb836d0216037c864841105d60d8404785730d661fcc1198c4b034d037e090810d02fe011403c836d02160ddc1b983a522d23d3c08a8411081610141b08321055a47f41d680df0ce63f0c74040df84f2312c06f4121808a01e41b68373021a0e943f9410d808a01e41b981770ab20ea435984110d49042e0228109828e03e620882ea808b04540fe8185030604f40228081078a03e4085814703c20ecc1758551021201e41cd86648217042c0228081021a0614147807921e6516408492ca82170114040810d0896060c2ac855104b204fc09e818503fa0714180819b1e5208b40d34045808a060c0c280dd022a07f4359810b04820f8c01581031f3e06841dc81c482171acc06e811f008e0f0403c404582ba060c09e818501ba04540fe88a503c201140858342808b1acc08f8047008a01e475e824f045a048415f8e6083370acc7b5824e821b13ec2534109830a060c09e80f902120f1409f8115033604340f081e70741066e0c881fd00f206642a88559037a071417885b682bb060c09f8185021a01e42ac81c505e2154409e811503fa07bc0478bd90322066c204808e821b060c09f81851746011c0e2855302ba07bc086808f0d2e10240c183dd032204540fe819b881e16da0aec047178e110a08ac57700ea049a060c0d901820fb414c80c983fe39ba060c1dd01b2096406b80c907d20b0c06083b7199903061e280d701b202040608b6f16da0eb41288eb312663acc4bd91c1130103065ff8fa7100e3a848a680c08193077406c808104b204540ae819b01921b0455d419b859a061c49f89370b3a309436084d509b2081a0aec0d701b2333208ac91f122a0edc8fa40c192fa24fa027c1150282030406c837304b207fc0ae8bbb009e066a0aec127028e0934727404f8322060c09e8137201607f406c8075033e06f47b9858d022214240f0804f056a1a243398260809f138c06b82b7032a2e940278b4b17fe37cc35e88790cc22a2a0a0c46b099104de20381e321fe0ab208ac0c101f7036472f40c181b20dcc36a8df48103043411092b102ba060408a83731d9e030404080fb21860efc1d481dd026e0ac40d586cb028105f606c8e6e826f0dcc1e2924d118a04dc15b40fb844204541b980c11d9e0f14086815d03024ac40f78209024e03ec9269451118903ee110811506e64ac47678081021a0bd41a890b903de14dc356823b024e082411781f901f605740c082b1035603640be86cb118a18dc20480e30711045611092b1021a057408a81dd047e1aec12c82930df6096a149c24d1e7a3efa0c0c2d90a36060211fc1dd105a088408683690df603ec7674221868200c41108293021a0d8c2a2818107f2))) (q (q (ReplayFast.packedGroup 6 0x7e06781df00f212e40028219043a0af48d283cb036a086400280cf03be08b41d181dc801f003c0ef8025001e0194218842f04320f6401a81df003e00cc7818241020a07f47ac865101b5007e007806504320f6401a806f003e077c31a822d00da01ce208840680db003c01a81df00da3b14038406d806a051c13588430432003c01a806f00ca0f6431a801f00da05c4038c6fb061901be3138475214e082a032c00f006a080c0ef82ee806b019401a8f0280cb0864002806f00ca428a037c06f003e003c15c810500e21044116406f801e189c10c864b08ea077c3028106806b00d400781df050e041a01ac21907b2007c0078475028e077c05c80b3086212dc01a8f55188901b61138c32806b07f49c8844d03a226fa019c147084619a4a4d4025800a08f200fc00f0432007c0ef81470c4e11d43058423092a3a1c144833c803f003c2228219003e019423b803b16f600cc7ac85d7003a07da00fc00f03be08640cc8431086642fc8f880fc803b0a0413f820a801f086401a8c3f00da0014039801d001e114c228911301b6000c2eb81f70562007a00ec21923e20a04001826b1ec5003e03681fd01060b7c10c8035187e01cc0028025028e073c204801d001e01bc2678211217d01be39f806f07063d8a007c0051d7a11642a7863115421b2413e83e5065e4ce40078003106e04740ab910d1999020e0368219006a41c40018f3925ca0362039c03500da01cc0378005043230fc041845101b6175c873815e810704240364073828e03e4229406d843200d461f82df004a1bec16d403585be01b4222821900e600d4048407385be020a036cebd1f9a3112012c219209208641ec8ebd004a18b4844907100da000c0398085168e023c79c8440811f07f421b84cb0a0a074426140858c2e43a485f84ca80e741c4001908903fa08641ec8ebd00e609ec0fa8b4921d63a6c14b4073897643b4838806f211207f410c83d91d7a051c5a3822d070201cc02491a50796322c1bc402584320f6475e8025188901ce15e80498822073a012c07309620864012827b0c2e012486481f71772108c318808503fa0d2c514904e810b08641ec8085000a036c044c077065231ea042d113178212ec94a821907b23af415d838d0c820e7c1f98085034a02041138d66810b077425d9295096214b40bf815f044e0dea039c21900e6021430b8087a17e03f2042c21907b2020e75e8c4480ff051c093407384320f6475e8b51188901b6307865280cf122405b40538326030c7e18001002a02a43398c9a80a305e4015404f82ea00aa026c105000a0a52023c0050df500ae00286fb001b00ac0068171048900361b08005001a101c27181df1ace011c02691d4808f101c00681df000a0d840008045924201644d5400d801a3f34020402b800a00ac15d404183ba06d415f81dd0d7639240758e428057003403f808703ba036422981ae801b00d4175844517990016002800d008a07fc365802b0496021c020402b801a011c03d800503ba01140ff86cb04ae023c0158081009e18fc3c78999133e247c281859b03e63cc40c384d2809f245c4a683d712b500ae01582ab1cdd011e002804503fe1b2c158817c808b08d4002800d03ba095c0478045080e06741ce84e30d7600ac7988087057d0116006840f046a0fa400281dd04ae023c02282b3056200ac040841b05865084820939902ea0cca015c07b005642ec31f80471322198c148404786b20e2c13b4045846a00140ee8257018201144b889811266325c48d4045801a001412b81dd018208d406c80d7008a00ac0478df5199a0d642f94045801a092c04380d480830afc731402b925e256c48b8c9712950036015800d0082104416d8005008200342088d6f06da0ddc1b9802b219201147f2841902fe115c7ca831503b613d2022c041082200146b7802b0d490106006800504ae00ac0c2818301ba444c067807909f612c425d8fe5008e051c0208045023e0f1433292cb034a0b1a022c02b000a00340c1911300f2061429380cf09f601d406e804f034a0114096404f801a00ac025c2bf1cc90116006802b000a060c8898079030a3f9409d82e28083051c30b90e90102441c43e400d800a095c0158041019e01e40ef80450822103c0d281bd171206140c1804701ba003408f8435009607ec15a8850809700ac0208079008a10440c2800504ae060c06e8047019e077c20781a5037a2e24006811f0a4e102403a82e3095a064429681b70caa026c050869709560a2c7e1400d800a02048798443060a063c2ec82c712d6126c12e800d02b101160158041019e077c03c804501020dcc90990f317125162022c02b000a011411a825b0d661b2c3524045864e00ac02080cf03be01e40028257008a0db40ce9111171206140c180c30bfa0e5c0238131095a028c06b82b3054a08b493a8ff8808b0014365802b0082033c0ef804506ee2e240e24045805601040028257008a06140bf80cf03be1a9420c90f9025e069a022c02b051e1a92020c00504ae00ac0208407057211cc022837306ee012c0c0804f000a35ba027cf55009e3d64001941704c643ac0ed81a6809f013c20c826280971014205836d06e6101c03a8321000a00ac0bb806f08b23d642f193bd075a012c12e815901ca0d44027c6b50d49012e04e829f068d011602080051eaa) (ReplayFast.packedGroup 6 0x4c0a381cd09c6024a02bc01300aa04a4206404f804e051c37d82c4805f00bc4c9404780260412013c04f004e011c4c9402f81e20afc017404792ea24e4904880d0e8e1d740928047120d009e002802b03c2036415f8e5f064a0eac17d864f05be009c815831108820442027c04f00ae011e0098147008e073a02bca350562089a028c9450382244a027c04f00a2089c015801503c2015c8dd880b0fbe0afc23386850cc6244c0e0892c80af245449b83d712890146009814700a2077c09381c900561bea028c0130316051c0188051050a09040158039007e015c02d858d1f3e0bba030c3e7057e01844cf866308ce1282030c34f04cd016e28480070566256c4a6917112a9015e0098307042d01460098398809f004c08280050b5e24e2015c1ff005501360f7942a8093077c34f4041840203da01ec04f26b900e6002812a806f0964002805680670f9c1ed8938801f003c0198316806b065c12a803f023900ce1d7811680470ff40004013808200f40b88039052a001401181fd0076010401a80130afa15c40d28e4f0842093430f803700660dac15a85210cde0f7c266403383fa0a5401d817100720104009842102da414c13940238046004c738402380920a542088013007207f414a803b000a05c42908df5004600ca024c295050a010401a8013007207f401d817106d614846fa90c1006705bc63f4013808200e40fe8295007605c406c8f3b00261aec11c824d000e0acc0b64013852a09041e480d907d63ce4020800503fa16042bf89e7006a0acc0098fbd026a0a8415383ad0092101c8f3831f009a00cc80c404d83fa279c020829501ce00ea024c295000a07f40b881a508220cd42ab8023019d01060fe81dc807307f401c81dc807b07f435d81ec807307f435d8810806b0a540fe8171006900de0fe88f680270a541f4800503fa05c42c08013108a0b0c1e283650bca217c17990b4806b1aec015c02b007631740ee402b800a054c3658d2680474edc2df401b8d7a2662006c4931135000e00d8035001a000c0158011028e073c12381fd1f99006e001815b2072056c01a8407001a000c694801b00721b3c05f816503e1006e694801b02c20594672401b8b72351a006c003001a000c3f1801b028e073c0fe80408007008c1a6817300060d9c6424023806234a401a82db006e304c6428e6508c238f401e8e7709f612c425c84bb1d7a0bf46588dcf044a016c3ab87591eea0cdc0f280231b4e334c13d834b178100f664284611c7a304c0188386806f00d416d88c71fca0b6c0188c13190a39d473284611c7a13ec1c08670806b00dc17d81dd006a03ac73b403b800a036a01bc2df1c79000e7b7948100060b2ca1940358a8634a2012c91f00fa267a010c1fd0619007e4778d5c803b1a8c4ef91310b81003e35d89fd062e05848dc4007800e008400f40078432193c0078007003a008401280cf00f212e425d8f03006a12c40188329006e300c1a540378726077201ac079019e09ec10c91a50796046c4d8832919f90096010801d001e086401290db00f212e425d803504f60aec15e84eb026900d6010821905760af492e8134804b007400790db019d00860a3802503be08240038035004a007400781df00ce10cc010814f01b608645e581d30432036c0a984c91fe601cc0ab403583c2009686d8021803a003c03c80cf097212ec12081df012e12c40038147043200dc0fe803505624254012832900922a3401881290b2e244c01083090cc61fcc8bc89f6806f007400780cf03be001c06d81dd00ee165201ac01d001e033c0ef832901f5009600e800f019e077c0444021a1d23f94080401d8432001c00e800f065a00cc0b4401d803a001c10c8033028e082200ec00704324dec0038219012200cc00e8025004200d419e857d00e100d60a3903307ed008610c8007004a024401982b107d60bbc101832b006e4de4302831917e241bc1e4883704d6097a00ec00f003a001c10c80330122121c56d906f086200842608086803b0864003803300e60af410c80070066051c1048219000e00d400e803300fd00d695287ce803b001c10c93b70b7e00cc039800f003a0aa482e903706710076019807303ba0994048849d177200d4012801d06fa0dfc65d83ef059e07641c6906d037d00d601980730122121c56d843120de108c1c6863707de1b2a019c1df012100962418090800f003c003802503be00cc2438067003a4112019c02503be001c10c803316a203f2019c00704323f4a012c00704320094864808121d1009600780070432193c03c803b00a2013c96d4007804a001c10c81df0c9d001e00780070066033c25d80788067001c002800f028e086401b80ab00a2013c12b802b00c215d40ef848703f2041410484c50afe4e0465d82bb057a0a0c38780e3017a0eb415182a916ca35fc34184c70455008613780210069001e0268006804308a41118d7a803f0a540824007801e007c02780510156001424e821906520194031808d000e008401e856d05fe33f46cf82d703ae0aec15e80330c5e0a941328bb90b22025405687230e4e02ec3a881e90c0617d468c8423041a2312032c00f003e013c028821907f20bfc01a8229044635e42238d76806b367c10d8dc8803f007c06781df0432001415d82a7028e011c17581af03b900ce00282d30575)) (q (ReplayFast.packedGroup 6 0xc4c00a400b800e00340018005002203b400b8029001600941a786bd082237e200bc007000a1fcc18d400b800e24b44e1800b000600140088029004a1b2c5e3834f002e01742b28d3f0232014464f827d028605442ac82b5007a414c2454017800e1044006c0130006001c002801105ba00340148025069e005c00d801f1bf639d41b886a1263215bc4ad401f80260b7417680030045006e0098003000e0b740068029004a1af473b40178026000c00382dd05da003401480250d7a4ddc73b400d80260bb401080068017004c00d81ef001a07740188007000a000c00f8017005200ac12e827d07da4aa466e8b770016160c02640178006001c00280110002005c03e859f003a247200bc6bb000e000c0028011004e005c12e401f857e00340ee80070006001400880090116007c4c8894506b619d200fc003000e006c00680090072027c1e480ff0116090414282bf03ba1aec0028011000219842cf801d012e39ac49a85bf080603ac66a935a803700340ee8003000e0014008800107fe007c4e1807d003a006a00fc00d03ba0afc0018007000a0044000936b005a105c00f8025005200bc4d8811b05c9007e0018007000a0044004808b003d008e4e1807d124d00560148024801b004c00681cf0ae60eac025400d800e000c00280110002027c0068015012e09244e183ff057e01f4053801b924e022c4c5401580060004330801513850036001809f02aa0004287800d1f860afc00d84fb0581006e003800305ce3e5c021802e801b000c000802d000e001404b820f1c3d001e00389ab0026001c00d8985001a077400180010cc2167c9eb83bd0fea4ed49008e9912ea24e43e982450296264a00dc0070006000400d89a50b3226ac330805912420f3412a80a5083a1e6c3cf8e990ffa4b3437a401b800e000c00090b100890036003800d1355005e063800f80061e9c000400d800e000c00680110002167c00b801d12422614007801a802f000c03e400d800e000c000800d002e0112006c01303ba00cc00380030002124c11e84e30dea23ac403880b101a031c3ce8ea10e2a1d1c921800d127216ac2228189006e048c09e81b1007624842d0870d0a02156c35c80231e7a3f02011c0030002001c49085a112c6008c0a4403b800e000c0008231183900de00380330006000447580c7248624e40c486f5006e090c01d403387a647cc019403b8026000c0008493100e202c38687150a020314006403980260b72013c003000224b44c889450b420d6c3084021800a094a00ac4fb042d001e0018007049a4752003c00300021984009800707ea270c37d82ec800f0054003401985aa1a1200ac3f5002a00641da83db047a138c010834909be000c000831d248500861ed801500060004010853b03b900861ed8019030e005411a80030002467401080811dd22662010c015101e1e2c1ed8019076a06b401c83fa80330fd42368015046a247c1ea800300020344013891a802b000c000802107ea11b400a803b047a01d400c80cd0346247200cc3f508da005448a80030002420c5fe88071d424a14496401587ea00cc00a83b51e2d005601f803b051a0fd4236800300020cec1a4835d0072006449782c3055e2f5c00a8123027e09d40ee83d101020cfa01fc03b000600040e18a1d191a09d41ae8015055e256a01dc03b07ea11b40018001007e01641d8403f9e0e00ee1fa846d0006000448a8d2b1235006649b8973129a0064020403986920d5449a82351305001e0038945000600440e3835f11721002010d2390029001e003802100260fc40dd924902460f440ee402180060044000802107b6009e50d80f680430f6c0d9891f01a2246a003c0030022001c00a82e1068a00840ff8b2280430f3c12a80af032e00fc17080b50616036402f81d2800f000c91c80008007004c001810508ce0afc2a340038026000c00381470731001e00983e90042077401d86bb020a0afc0138215003e059c004933700d6048c01c899106b6001a01cc013020a0afc0a381cf0d7611c413489fd131606d40dc80eb1c65007e0ee86bb128a24d403486a3003e358a017c005136200143f986b302363412010c013028e073c9248005005e00e447c891311f6168c1e191bb100e3a8401080490b5d00be0099249000a051c0f081cd057e009c01780471be20bec192840f0162163a023c1e1249200141b5911b0122357463d816300ee348c0b68145029a2292017c4e306b621e449a402786ca18646ae8df102ca05bc0b58d2318f622d467e401ba1622692003c54b0f7216d2001c0070036264c1f086f510121c4c0018027008e00ba013c77503c204e410f82bf05f635a2001c0070036264c1f086f5101a1d1c49c838f2746077409186fb0005008647c890d229a244a001c0210005006e013802b000a078415f804f00aa359416886bd003624dc4828a3500c2005202ac0eb1e8635a2027c013024640ac02b86bd1aca03ac830804f00aa0ba202bd2eb126d013e0758bc720c211042374027800a063413e80090eea078402b82bf0036359407583b920c20d4c6b5809908dd006e00d86bd2106267c8e48904800f009c027827d02460024002805b133e247c4828063057e119c20a866300f60ad43278091129a001c03b8f3b1911018e009814703be049c10281dd0932266202dc013020a) (q (ReplayFast.packedGroup 3 0x7449a83852385004e0098007000609040c5820500ea07bc0bd85050b1a195c733400d8026001c001807d00021984005820509c60014008800d0052420c48f800f069e031c00c825d0c7e0edc15981a6801b001c001807d0002167c3308005002209a448e920106b61a8c00e830322ea51fa005c00700060014008800107fe002c330807d001a249c35086e70ff61c4c485802500521acc4d88016801b000c000800b0cc2001c1ff8241011602943f9830f0dcd002e00980070006001400889c30016002414283c9011600d44c889450fe60374070835b07ce105c8fb93c103b9002e0038003000a0044005869b0d66) (ReplayFast.packedGroup 2 0x7000600140058009125a0004181805112820ac40294001800e002c001800104ba031c517800f133e1aec0f54009800e002c00180010012022c4a283e71a56260409a8fc310e9002e0058003000e001400880010cc2167c00680090482022c052801303ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29169 : (runProg 6 (evenMask 217) (s29169,get4 s29169 0) p29169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h44 h56 h60 h63 h64 h72 h80 h88 h103 h108 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s29169 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,Z4968,Z954,Z954⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z6629 u44 44) u108 108),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2531 49),Z7720,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z176,Z4099,Z176,Z176⟩,⟨(R u88 Z1134 88),(R Z5233 u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1857,(R (R Z6866 u44 44) u108 108),Z1857,Z1857⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7847 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z495,(R (R Z4737 u8 8) u72 72),Z495,Z495⟩,⟨Z1353,Z5567,Z1353,Z1353⟩,⟨Z2083,(R (R Z7276 u44 44) u108 108),Z2083,Z2083⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4824 u8 8) u72 72) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z6272,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z7498,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3596⟩⟩,⟨⟨⟨Z35,(R (R Z3983 u8 8) u72 72),Z35,Z35⟩,⟨Z997,Z5058,Z997,Z997⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6676 u55 55),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R (R (R Z7750 u44 44) u55 55) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4211,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1178 88),Z5314,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1930,(R (R Z6994 u44 44) u108 108),Z1930,Z1930⟩,(R u60 Z2958 60)⟩,⟨⟨Z511,(R (R Z4757 u8 8) u72 72),Z511,Z511⟩,⟨Z1393,(R Z5645 u126 126),Z1393,Z1393⟩,⟨Z2161,Z7375,Z2161,Z2161⟩,Z3357⟩,⟨⟨Z715,(R (R Z4849 u8 8) u72 72),Z715,Z715⟩,⟨(R u93 Z1492 93),(R (R Z6346 u64 64) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z7548 u44 44) u55 55) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4005 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1028 88),(R Z5100 u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1762,Z6795,Z1762,Z1762⟩,⟨(R u56 Z2647 56),Z7785,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z296 u72 72),Z4442,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1255 29),Z5373,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,(R (R Z7130 u44 44) u108 108),Z1967,Z1967⟩,(R u63 Z3018 63)⟩,⟨⟨Z550,(R (R Z4778 u8 8) u72 72),Z550,Z550⟩,⟨Z1416,(R Z5800 u126 126),Z1416,Z1416⟩,⟨Z2203,(R Z7439 u80 80),Z2203,Z2203⟩,Z3462⟩,⟨⟨Z778,(R (R Z4884 u8 8) u72 72),Z778,Z778⟩,⟨(R u29 Z1509 29),Z6414,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2459 u47 47) u64 64),(R (R Z7598 u44 44) u108 108),(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4029 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),Z5196,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1822,Z6833,Z1822,Z1822⟩,⟨(R u56 Z2748 56),(R (R Z7820 u44 44) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4556,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z5464,Z1329,Z1329⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R Z7195 u44 44) u80 80) u108 108),(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z568,(R (R Z4801 u8 8) u72 72),Z568,Z568⟩,⟨(R u60 Z1433 60),Z6080,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2239 u108 108),(R (R (R (R Z7470 u44 44) u55 55) u80 80) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4928,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6524,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2511 113),Z7688,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z4991,Z970,Z970⟩,⟨(R u88 Z1641 88),(R (R Z6636 u44 44) u108 108),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2551 113),(R Z7728 u55 55),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z188 u72 72),Z4152,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1140,(R Z5245 u126 126),Z1140,Z1140⟩,⟨(R Z1866 u108 108),(R Z6870 u55 55),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩,⟨⟨Z499,(R (R Z4741 u8 8) u72 72),Z499,Z499⟩,⟨Z1357,(R Z5596 u126 126),Z1357,Z1357⟩,⟨(R u109 Z2121 109),(R Z7286 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3319⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4829 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),(R Z6298 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z7517,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3989 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,Z5063,Z1004,Z1004⟩,⟨Z1723,(R Z6712 u64 64),Z1723,Z1723⟩,⟨(R u113 Z2605 113),Z7754,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,(R Z4247 u126 126),Z267,Z267⟩,⟨(R u88 Z1183 88),Z5322,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1943,Z7010,Z1943,Z1943⟩,Z2965⟩,⟨⟨Z522,(R (R Z4762 u8 8) u72 72),Z522,Z522⟩,⟨Z1400,Z5666,Z1400,Z1400⟩,⟨Z2172,(R (R (R Z7382 u44 44) u64 64) u108 108),Z2172,Z2172⟩,Z3385⟩,⟨⟨(R Z721 u80 80),(R (R Z4854 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1497 93),Z6360,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z7552,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4010 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1033 88),Z5120,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1789,(R Z6802 u55 55),Z1789,Z1789⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7796 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u39 Z320 39),Z4471,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1292 93),(R Z5401 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,(R Z7148 u55 55),Z1972,Z1972⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z556,(R (R Z4785 u8 8) u72 72),Z556,Z556⟩,⟨(R u60 Z1420 60),Z5978,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7445 u80 80),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3471⟩,⟨⟨Z784,(R (R (R Z4896 u8 8) u72 72) u126 126),Z784,Z784⟩,⟨(R u93 Z1529 93),Z6426,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u108 108),(R (R Z7612 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4042 u8 8) u72 72) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,Z5209,Z1102,Z1102⟩,⟨Z1830,Z6843,Z1830,Z1830⟩,⟨Z2770,(R (R Z7824 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z459,Z4598,Z459,Z459⟩,⟨Z1335,Z5474,Z1335,Z1335⟩,⟨(R u39 Z2035 39),(R (R Z7220 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z576,(R (R Z4806 u8 8) u72 72),Z576,Z576⟩,⟨Z1442,Z6146,Z1442,Z1442⟩,⟨(R u45 Z2299 45),(R (R Z7475 u55 55) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3542⟩,⟨⟨Z908,(R Z4935 u126 126),Z908,Z908⟩,⟨(R u93 Z1580 93),Z6546,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R Z7704 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,Z5007,Z984,Z984⟩,⟨(R u88 Z1650 88),(R (R Z6648 u44 44) u108 108),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2555 113),(R (R Z7734 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z192 u72 72),Z4164,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1169 u24 24),Z5259,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1871,(R Z6879 u55 55),Z1871,Z1871⟩,(R u113 Z2927 113)⟩,⟨⟨Z503,(R (R Z4746 u8 8) u72 72),Z503,Z503⟩,⟨Z1362,(R Z5606 u126 126),Z1362,Z1362⟩,⟨Z2144,(R (R Z7346 u44 44) u108 108),Z2144,Z2144⟩,Z3331⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4836 u8 8) u72 72) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6316 u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2330 45),Z7522,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3994 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1016 88),Z5075,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1750,(R Z6778 u64 64),Z1750,Z1750⟩,⟨(R u113 Z2615 113),Z7771,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,Z4336,Z282,Z282⟩,⟨(R u88 Z1229 88),Z5341,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1951,(R (R (R Z7021 u44 44) u64 64) u108 108),Z1951,Z1951⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z541,(R (R Z4769 u8 8) u72 72),Z541,Z541⟩,⟨Z1408,(R Z5723 u126 126),Z1408,Z1408⟩,⟨Z2182,(R Z7397 u64 64),Z2182,Z2182⟩,Z3434⟩,⟨⟨(R Z747 u47 47),(R (R Z4862 u8 8) u72 72),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u29 Z1501 29),(R (R Z6376 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R (R Z7563 u55 55) u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4014 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1042,Z5138,Z1042,Z1042⟩,⟨(R Z1812 u103 103),Z6809,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7800 u44 44) u108 108),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4506 u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1309,Z5433,Z1309,Z1309⟩,⟨Z1976,(R (R Z7156 u44 44) u108 108),Z1976,Z1976⟩,(R u60 Z3054 60)⟩,⟨⟨Z560,(R (R Z4789 u8 8) u72 72),Z560,Z560⟩,⟨Z1424,Z6006,Z1424,Z1424⟩,⟨Z2230,(R (R (R Z7454 u44 44) u80 80) u108 108),Z2230,Z2230⟩,Z3495⟩,⟨⟨Z793,Z4909,Z793,Z793⟩,⟨(R Z1552 u126 126),(R Z6448 u64 64),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7618,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1117 u24 24),Z5215,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1839 u44 44),Z6851,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2783 u120 120),(R (R (R (R Z7829 u44 44) u55 55) u64 64) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z476,Z4650,Z476,Z476⟩,⟨Z1343,(R Z5501 u126 126),Z1343,Z1343⟩,⟨(R u56 Z2042 56),(R Z7247 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R Z588 u44 44),(R (R Z4813 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1450,(R (R Z6206 u44 44) u108 108),Z1450,Z1450⟩,⟨(R u109 Z2313 109),(R (R Z7487 u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3566⟩,⟨⟨Z926,Z4941,Z926,Z926⟩,⟨(R u93 Z1591 93),(R (R Z6576 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R (R Z7712 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3978 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,(R Z5027 u126 126),Z989,Z989⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6658 u55 55),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R Z7741 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z4195,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1173 u24 24) u55 55),Z5270,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨(R u109 Z1917 109),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2939 113)⟩,⟨⟨Z507,(R (R Z4753 u8 8) u72 72),Z507,Z507⟩,⟨Z1380,(R Z5615 u126 126),Z1380,Z1380⟩,⟨(R Z2157 u44 44),Z7356,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3339⟩,⟨⟨Z694,(R (R Z4842 u8 8) u72 72),Z694,Z694⟩,⟨(R u93 Z1488 93),(R Z6328 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z7533,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3999 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5082,Z1023,Z1023⟩,⟨Z1756,(R Z6787 u80 80),Z1756,Z1756⟩,⟨Z2628,(R (R Z7779 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z292,Z4426,Z292,Z292⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5356,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1962,(R (R Z7078 u55 55) u80 80),Z1962,Z1962⟩,Z2999⟩,⟨⟨Z545,(R (R Z4773 u8 8) u72 72),Z545,Z545⟩,⟨Z1412,(R Z5772 u126 126),Z1412,Z1412⟩,⟨(R Z2186 u108 108),(R Z7405 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3455⟩,⟨⟨(R Z772 u80 80),(R (R Z4870 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),(R Z6388 u55 55),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z7583,Z2435,Z2435⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4023 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z5143,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),Z6815,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2726 113),(R Z7811 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4527,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1322,Z5447,Z1322,Z1322⟩,⟨(R u39 Z1990 39),(R Z7166 u64 64),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z564,(R (R Z4794 u8 8) u72 72),Z564,Z564⟩,⟨(R u60 Z1428 60),(R Z6042 u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2235,(R Z7463 u80 80),Z2235,Z2235⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4923,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z6512,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R Z7628 u55 55),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3826⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4078,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1122 88),Z5225,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1850,(R Z6859 u55 55),Z1850,Z1850⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7836 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z488,(R (R Z4733 u8 8) u72 72),Z488,Z488⟩,⟨Z1347,Z5535,Z1347,Z1347⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7265 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127)⟩,⟨⟨Z599,(R (R Z4817 u8 8) u72 72),Z599,Z599⟩,⟨(R Z1461 u124 124),Z6224,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2317 109),Z7492,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3579⟩,⟨⟨Z933,Z4954,Z933,Z933⟩,⟨(R Z1627 u24 24),(R (R Z6602 u44 44) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2526 49),(R (R Z7716 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z959,Z4970,Z959,Z959⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z6630 u44 44) u108 108),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R Z7722 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z181,(R Z4114 u126 126),Z181,Z181⟩,⟨(R u88 Z1135 88),Z5236,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1860,(R (R Z6867 u44 44) u108 108),Z1860,Z1860⟩,⟨(R u56 Z2852 56),(R (R Z7851 u55 55) u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z496,(R (R Z4738 u8 8) u72 72),Z496,Z496⟩,⟨Z1354,(R Z5570 u126 126),Z1354,Z1354⟩,⟨(R u45 Z2084 45),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4826 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),(R Z6278 u55 55),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R Z7500 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3984 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,Z5059,Z998,Z998⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6694 u55 55),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7751 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z4226,Z244,Z244⟩,⟨(R u88 Z1179 88),Z5317,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1936,Z6995,Z1936,Z1936⟩,(R u60 Z2959 60)⟩,⟨⟨Z512,(R (R Z4758 u8 8) u72 72),Z512,Z512⟩,⟨Z1394,Z5654,Z1394,Z1394⟩,⟨(R Z2162 u44 44),(R (R Z7377 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3372⟩,⟨⟨(R Z718 u80 80),(R (R Z4850 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),Z6350,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),(R (R Z7549 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4006 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,Z5104,Z1029,Z1029⟩,⟨Z1763,Z6797,Z1763,Z1763⟩,⟨(R u60 Z2648 60),(R Z7786 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z297 u72 72),Z4446,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5380 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,(R Z7136 u64 64),Z1968,Z1968⟩,Z3041⟩,⟨⟨Z551,(R (R Z4779 u8 8) u72 72),Z551,Z551⟩,⟨(R u60 Z1417 60),(R Z5809 u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,(R (R Z7440 u55 55) u80 80),Z2209,Z2209⟩,Z3463⟩,⟨⟨Z780,(R (R (R Z4887 u8 8) u72 72) u126 126),Z780,Z780⟩,⟨(R u29 Z1510 29),Z6418,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z7599,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4030 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,Z5198,Z1091,Z1091⟩,⟨Z1824,(R Z6835 u55 55),Z1824,Z1824⟩,⟨(R u56 Z2749 56),(R (R Z7821 u44 44) u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4564,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5466,Z1330,Z1330⟩,⟨Z2030,(R Z7196 u80 80),Z2030,Z2030⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z570,(R (R Z4802 u8 8) u72 72),Z570,Z570⟩,⟨Z1434,Z6114,Z1434,Z1434⟩,⟨(R Z2240 u108 108),(R (R (R Z7471 u44 44) u80 80) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3534⟩,⟨⟨Z894,Z4930,Z894,Z894⟩,⟨(R u29 Z1567 29),(R Z6532 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R (R Z7690 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z4992,Z979,Z979⟩,⟨(R u88 Z1643 88),(R (R (R Z6638 u44 44) u55 55) u108 108),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2552 113),(R (R Z7729 u55 55) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4155,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1146,Z5249,Z1146,Z1146⟩,⟨(R Z1868 u108 108),Z6871,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64)⟩,⟨⟨Z500,(R (R Z4742 u8 8) u72 72),Z500,Z500⟩,⟨Z1358,Z5598,Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R Z7291 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3320⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4831 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),(R Z6306 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R Z7518 u55 55),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3990 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,Z5064,Z1005,Z1005⟩,⟨Z1735,(R (R Z6757 u44 44) u108 108),Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R Z7755 u55 55),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4290,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1184 88),(R Z5325 u126 126),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1945,(R (R Z7016 u44 44) u108 108),Z1945,Z1945⟩,Z2982⟩,⟨⟨Z531,(R (R Z4763 u8 8) u72 72),Z531,Z531⟩,⟨Z1402,(R Z5691 u126 126),Z1402,Z1402⟩,⟨Z2179,Z7383,Z2179,Z2179⟩,Z3417⟩,⟨⟨Z722,(R (R (R Z4857 u8 8) u72 72) u126 126),Z722,Z722⟩,⟨(R u93 Z1498 93),Z6366,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z7554,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3688⟩⟩,⟨⟨⟨Z87,(R (R Z4011 u8 8) u72 72),Z87,Z87⟩,⟨(R u88 Z1034 88),(R Z5125 u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1799,Z6803,Z1799,Z1799⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7797 u44 44) u108 108),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4486,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1293 93),Z5419,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,(R (R Z7152 u44 44) u108 108),Z1973,Z1973⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z557,(R (R Z4786 u8 8) u72 72),Z557,Z557⟩,⟨Z1421,Z5986,Z1421,Z1421⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R (R Z7446 u44 44) u80 80) u108 108),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3472⟩,⟨⟨Z787,Z4904,Z787,Z787⟩,⟨(R u93 Z1531 93),Z6432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7615 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4043 u8 8) u72 72) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1105,Z5211,Z1105,Z1105⟩,⟨Z1831,(R Z6847 u64 64),Z1831,Z1831⟩,⟨Z2779,(R (R Z7825 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z471,Z4599,Z471,Z471⟩,⟨Z1336,Z5476,Z1336,Z1336⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7221,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z577,(R (R Z4807 u8 8) u72 72),Z577,Z577⟩,⟨Z1444,Z6148,Z1444,Z1444⟩,⟨(R u45 Z2301 45),(R (R Z7478 u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3543⟩,⟨⟨Z920,Z4937,Z920,Z920⟩,⟨(R u93 Z1581 93),Z6548,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),(R (R Z7705 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3974 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z5014,Z985,Z985⟩,⟨(R Z1655 u80 80),(R (R (R Z6650 u44 44) u64 64) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2556 113),Z7736,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z193 u72 72),Z4167,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1170 u24 24) u55 55),Z5261,(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6880 u55 55) u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨Z504,(R (R (R Z4749 u8 8) u72 72) u126 126),Z504,Z504⟩,⟨Z1368,Z5608,Z1368,Z1368⟩,⟨Z2145,(R Z7349 u55 55),Z2145,Z2145⟩,Z3333⟩,⟨⟨Z671,(R (R Z4838 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1484 93),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R (R Z7524 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3995 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1020 88),Z5076,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1751,(R Z6779 u80 80),Z1751,Z1751⟩,⟨(R u113 Z2616 113),(R (R Z7776 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,Z4346,Z283,Z283⟩,⟨(R u88 Z1232 88),Z5342,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1954,Z7022,Z1954,Z1954⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z542,(R (R Z4770 u8 8) u72 72),Z542,Z542⟩,⟨Z1409,(R Z5736 u126 126),Z1409,Z1409⟩,⟨(R Z2183 u108 108),(R Z7398 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3451⟩,⟨⟨(R Z748 u47 47),(R (R Z4863 u8 8) u72 72),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u29 Z1502 29),Z6378,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),Z7580,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4015 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z5139,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),Z6810,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z7801 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4515,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1311,Z5434,Z1311,Z1311⟩,⟨(R u39 Z1978 39),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u60 Z3056 60)⟩,⟨⟨Z561,(R (R Z4790 u8 8) u72 72),Z561,Z561⟩,⟨Z1425,Z6012,Z1425,Z1425⟩,⟨Z2231,(R (R Z7460 u64 64) u80 80),Z2231,Z2231⟩,Z3496⟩,⟨⟨Z796,Z4910,Z796,Z796⟩,⟨Z1553,(R (R Z6506 u44 44) u108 108),Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7619 u55 55),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3765⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,⟨(R Z1118 u24 24),Z5217,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1845,(R Z6855 u64 64),Z1845,Z1845⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7830 u44 44) u108 108),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z478,Z4651,Z478,Z478⟩,⟨Z1344,Z5521,Z1344,Z1344⟩,⟨(R u56 Z2044 56),(R (R Z7250 u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z591 u44 44),(R (R Z4814 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1451,(R (R Z6208 u44 44) u108 108),Z1451,Z1451⟩,⟨(R u109 Z2314 109),(R (R Z7488 u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3570⟩,⟨⟨Z930,Z4943,Z930,Z930⟩,⟨(R u93 Z1593 93),Z6578,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3979 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z991,(R Z5040 u126 126),Z991,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6660 u55 55),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z7743,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4202,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1174 u55 55),(R Z5275 u126 126),(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨(R Z1920 u103 103),(R Z6941 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2946⟩,⟨⟨Z508,(R (R Z4754 u8 8) u72 72),Z508,Z508⟩,⟨Z1382,(R Z5623 u126 126),Z1382,Z1382⟩,⟨(R Z2158 u44 44),(R (R Z7363 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3341⟩,⟨⟨Z695,(R (R Z4843 u8 8) u72 72),Z695,Z695⟩,⟨(R u93 Z1489 93),(R (R Z6334 u55 55) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R Z7538 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4002 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R Z5086 u126 126),Z1025,Z1025⟩,⟨Z1759,(R Z6788 u80 80),Z1759,Z1759⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7780 u44 44) u108 108),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z293,Z4427,Z293,Z293⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z5357,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1963,(R (R Z7088 u44 44) u108 108),Z1963,Z1963⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z546,(R (R Z4774 u8 8) u72 72),Z546,Z546⟩,⟨Z1413,Z5774,Z1413,Z1413⟩,⟨Z2187,(R (R Z7410 u64 64) u80 80),Z2187,Z2187⟩,Z3456⟩,⟨⟨(R Z773 u80 80),(R (R Z4871 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1506 29),(R Z6400 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7586,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4024 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R Z5146 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R Z6817 u64 64),Z1818,Z1818⟩,⟨Z2731,(R Z7813 u55 55),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),Z4531,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,Z5454,Z1323,Z1323⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R Z7169 u55 55) u64 64),(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z565,(R (R (R Z4797 u8 8) u72 72) u126 126),Z565,Z565⟩,⟨(R u60 Z1429 60),(R (R Z6074 u44 44) u108 108),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2236 u108 108),(R (R Z7464 u55 55) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3510⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4924,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6516,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2508 113),(R (R Z7629 u55 55) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3827⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4086,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1125 88),Z5226,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1851,(R (R Z6863 u44 44) u108 108),Z1851,Z1851⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7841 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z489,(R (R Z4734 u8 8) u72 72),Z489,Z489⟩,⟨Z1348,Z5537,Z1348,Z1348⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7266,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127)⟩,⟨⟨Z605,(R (R Z4819 u8 8) u72 72),Z605,Z605⟩,⟨(R Z1462 u124 124),Z6242,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2318 109),(R (R Z7494 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3583⟩,⟨⟨Z934,Z4959,Z934,Z934⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6604 u44 44) u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,Z4979,Z960,Z960⟩,⟨(R u88 Z1637 88),(R (R Z6632 u44 44) u108 108),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2549 113),(R Z7723 u55 55),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,Z4138,Z182,Z182⟩,⟨(R u88 Z1136 88),Z5237,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1863,(R (R (R Z6868 u44 44) u64 64) u108 108),Z1863,Z1863⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),(R Z7852 u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z497,(R (R Z4739 u8 8) u72 72),Z497,Z497⟩,⟨Z1355,Z5587,Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z7280,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3317⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4827 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),(R Z6290 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R (R Z7515 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3986 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,Z5061,Z999,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6700 u55 55) u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7752 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z4230,Z247,Z247⟩,⟨(R u88 Z1180 88),Z5318,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1937,(R (R Z7002 u44 44) u108 108),Z1937,Z1937⟩,(R u60 Z2961 60)⟩,⟨⟨Z518,(R (R Z4759 u8 8) u72 72),Z518,Z518⟩,⟨Z1395,Z5656,Z1395,Z1395⟩,⟨Z2170,(R (R (R Z7379 u44 44) u55 55) u108 108),Z2170,Z2170⟩,Z3376⟩,⟨⟨(R Z719 u80 80),(R (R Z4852 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),Z6352,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),(R (R Z7550 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4007 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,Z5115,Z1031,Z1031⟩,⟨Z1765,(R (R Z6799 u44 44) u108 108),Z1765,Z1765⟩,⟨Z2664,(R (R Z7793 u55 55) u64 64),Z2664,Z2664⟩⟩,⟨⟨(R Z299 u72 72),(R Z4462 u126 126),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5388 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,(R (R Z7138 u44 44) u108 108),Z1969,Z1969⟩,Z3045⟩,⟨⟨Z554,(R (R (R Z4782 u8 8) u72 72) u126 126),Z554,Z554⟩,⟨Z1418,(R Z5845 u126 126),Z1418,Z1418⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z7441 u80 80),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3464⟩,⟨⟨Z781,(R (R Z4889 u8 8) u72 72),Z781,Z781⟩,⟨(R u93 Z1527 93),(R (R Z6422 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2469,(R Z7604 u64 64),Z2469,Z2469⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4031 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z5201,Z1095,Z1095⟩,⟨Z1825,(R Z6838 u64 64),Z1825,Z1825⟩,⟨(R u56 Z2750 56),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4584 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1332,Z5468,Z1332,Z1332⟩,⟨(R u39 Z2032 39),(R (R Z7201 u64 64) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z571,(R (R Z4803 u8 8) u72 72),Z571,Z571⟩,⟨Z1440,Z6118,Z1440,Z1440⟩,⟨Z2241,(R (R (R Z7472 u44 44) u80 80) u108 108),Z2241,Z2241⟩,Z3536⟩,⟨⟨Z906,Z4931,Z906,Z906⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6542 u44 44) u108 108),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2513 113),(R Z7696 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,Z4995,Z980,Z980⟩,⟨Z1645,(R (R (R Z6640 u44 44) u55 55) u108 108),Z1645,Z1645⟩,⟨(R u113 Z2553 113),(R Z7731 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z190 u72 72),Z4156,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1148,Z5252,Z1148,Z1148⟩,⟨(R Z1869 u108 108),(R Z6873 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z501,(R (R Z4744 u8 8) u72 72),Z501,Z501⟩,⟨Z1359,Z5599,Z1359,Z1359⟩,⟨Z2133,(R (R (R Z7300 u44 44) u80 80) u108 108),Z2133,Z2133⟩,Z3323⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4832 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1475 29),(R Z6310 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2328 109),Z7519,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3991 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,Z5068,Z1009,Z1009⟩,⟨Z1736,(R (R Z6772 u44 44) u108 108),Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R Z7767 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4327,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1200,(R Z5338 u126 126),Z1200,Z1200⟩,⟨Z1946,(R (R Z7017 u44 44) u108 108),Z1946,Z1946⟩,Z2992⟩,⟨⟨Z536,(R (R (R Z4766 u8 8) u72 72) u126 126),Z536,Z536⟩,⟨Z1406,(R Z5715 u126 126),Z1406,Z1406⟩,⟨Z2180,(R Z7391 u64 64),Z2180,Z2180⟩,Z3424⟩,⟨⟨Z724,(R (R Z4859 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1499 93),Z6368,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),(R Z7556 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3707⟩⟩,⟨⟨⟨Z88,(R (R Z4012 u8 8) u72 72),Z88,Z88⟩,⟨Z1035,Z5127,Z1035,Z1035⟩,⟨Z1800,(R Z6805 u64 64),Z1800,Z1800⟩,⟨(R Z2678 u124 124),(R (R Z7798 u44 44) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z340,Z4490,Z340,Z340⟩,⟨Z1304,(R Z5429 u126 126),Z1304,Z1304⟩,⟨Z1974,(R (R (R Z7154 u44 44) u55 55) u108 108),Z1974,Z1974⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z558,(R (R Z4787 u8 8) u72 72),Z558,Z558⟩,⟨(R u60 Z1422 60),(R (R Z6002 u44 44) u108 108),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2215 u47 47),(R Z7448 u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3488⟩,⟨⟨Z789,Z4907,Z789,Z789⟩,⟨(R u93 Z1532 93),(R Z6434 u55 55),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7616 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4044 u8 8) u72 72) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,Z5212,Z1114,Z1114⟩,⟨Z1834,(R (R Z6849 u44 44) u108 108),Z1834,Z1834⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (R Z7826 u44 44) u64 64) u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z472,(R Z4615 u126 126),Z472,Z472⟩,⟨Z1341,Z5489,Z1341,Z1341⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z7241 u44 44) u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z579,(R (R Z4808 u8 8) u72 72),Z579,Z579⟩,⟨Z1445,(R Z6154 u55 55),Z1445,Z1445⟩,⟨(R u45 Z2306 45),(R (R Z7482 u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3563⟩,⟨⟨Z923,Z4939,Z923,Z923⟩,⟨(R u93 Z1582 93),Z6552,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),Z7706,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3975 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,Z5015,Z986,Z986⟩,⟨Z1659,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1659,Z1659⟩,⟨(R u113 Z2557 113),Z7738,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4183 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1171 u24 24) u55 55),Z5263,(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨(R u109 Z1905 109),(R Z6882 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z505,(R (R Z4751 u8 8) u72 72),Z505,Z505⟩,⟨Z1369,Z5610,Z1369,Z1369⟩,⟨Z2154,Z7351,Z2154,Z2154⟩,Z3335⟩,⟨⟨Z682,(R (R Z4839 u8 8) u72 72),Z682,Z682⟩,⟨(R u93 Z1485 93),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),(R Z7530 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3996 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1021 88),Z5078,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1752,(R Z6780 u80 80),Z1752,Z1752⟩,⟨(R u113 Z2617 113),(R (R Z7777 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,(R Z4364 u126 126),Z290,Z290⟩,⟨(R u88 Z1238 88),Z5345,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1956,(R Z7023 u55 55),Z1956,Z1956⟩,(R Z2996 u124 124)⟩,⟨⟨Z543,(R (R Z4771 u8 8) u72 72),Z543,Z543⟩,⟨Z1410,Z5754,Z1410,Z1410⟩,⟨(R Z2184 u108 108),(R Z7400 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3452⟩,⟨⟨(R Z750 u47 47),(R (R (R Z4866 u8 8) u72 72) u126 126),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1503 29),Z6384,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),(R (R Z7581 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4016 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),Z5141,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1814 u103 103),(R (R Z6811 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2713 113),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4518,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1317,(R Z5441 u126 126),Z1317,Z1317⟩,⟨(R u39 Z1981 39),Z7158,(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R u60 Z3061 60)⟩,⟨⟨Z562,(R (R Z4792 u8 8) u72 72),Z562,Z562⟩,⟨(R u60 Z1426 60),(R Z6016 u55 55),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2232,(R (R (R Z7461 u44 44) u80 80) u108 108),Z2232,Z2232⟩,Z3498⟩,⟨⟨(R Z803 u8 8),Z4916,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u29 Z1554 29),(R (R Z6508 u44 44) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z7620,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3774⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,⟨(R Z1119 u24 24),(R Z5220 u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1847,(R (R Z6856 u44 44) u108 108),Z1847,Z1847⟩,⟨(R Z2785 u126 126),(R (R (R Z7831 u44 44) u64 64) u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z483,(R Z4666 u126 126),Z483,Z483⟩,⟨Z1345,(R Z5530 u126 126),Z1345,Z1345⟩,⟨(R u56 Z2047 56),Z7251,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z593,(R (R Z4815 u8 8) u72 72),Z593,Z593⟩,⟨Z1453,Z6210,Z1453,Z1453⟩,⟨(R u109 Z2315 109),Z7490,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩,⟨⟨Z931,Z4945,Z931,Z931⟩,⟨Z1606,Z6580,Z1606,Z1606⟩,⟨Z2522,(R (R (R Z7714 u44 44) u55 55) u108 108),Z2522,Z2522⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3980 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,(R Z5045 u126 126),Z992,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6672 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7748 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4206,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1175 88),(R Z5283 u126 126),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1924,(R (R Z6952 u44 44) u108 108),Z1924,Z1924⟩,(R u60 Z2947 60)⟩,⟨⟨Z509,(R (R Z4755 u8 8) u72 72),Z509,Z509⟩,⟨Z1383,Z5633,Z1383,Z1383⟩,⟨(R Z2159 u44 44),(R (R Z7370 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3351⟩,⟨⟨Z696,(R (R Z4844 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1490 93),(R (R Z6336 u55 55) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R (R Z7539 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4003 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1026 88),Z5091,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1760,(R (R Z6789 u55 55) u80 80),Z1760,Z1760⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z294 u72 72),Z4435,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R Z5361 u126 126),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1964,(R (R Z7121 u44 44) u108 108),Z1964,Z1964⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z547,(R (R Z4775 u8 8) u72 72),Z547,Z547⟩,⟨Z1414,(R Z5777 u126 126),Z1414,Z1414⟩,⟨(R Z2188 u108 108),(R Z7417 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3458⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4874 u8 8) u72 72) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1507 29),Z6406,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2457 u44 44) u47 47),(R Z7587 u64 64),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4027 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R Z5155 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z6831,Z1819,Z1819⟩,⟨Z2734,(R (R Z7818 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4553,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5457,Z1327,Z1327⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R Z7181 u44 44) u108 108),(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z566,(R (R Z4799 u8 8) u72 72),Z566,Z566⟩,⟨(R u60 Z1431 60),(R (R Z6076 u44 44) u108 108),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2237 u108 108),(R (R (R Z7468 u44 44) u80 80) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4926,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R Z6518 u55 55),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R Z7631 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3828⟩⟩,⟨⟨⟨Z165,Z4094,Z165,Z165⟩,⟨(R u88 Z1132 88),Z5228,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1854,(R (R Z6864 u44 44) u108 108),Z1854,Z1854⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7842 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z491,(R (R Z4735 u8 8) u72 72),Z491,Z491⟩,⟨Z1349,(R Z5549 u126 126),Z1349,Z1349⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z7272 u44 44) u108 108),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨(R Z612 u80 80),(R (R Z4820 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z6268 u44 44) u108 108),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2319 109),Z7495,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3589⟩,⟨⟨Z936,Z4960,Z936,Z936⟩,⟨(R Z1629 u64 64),Z6606,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2529 49),Z7718,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z4980,Z967,Z967⟩,⟨Z1639,(R (R Z6634 u44 44) u108 108),Z1639,Z1639⟩,⟨(R u113 Z2550 113),Z7724,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z187,Z4147,Z187,Z187⟩,⟨(R u88 Z1137 88),Z5240,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1865 u108 108),Z6869,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩,⟨⟨Z498,(R (R Z4740 u8 8) u72 72),Z498,Z498⟩,⟨Z1356,Z5588,Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z7281,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3318⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4828 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1471 29),(R Z6294 u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),Z7516,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3988 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,Z5062,Z1003,Z1003⟩,⟨Z1712,Z6701,Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z256,(R Z4246 u126 126),Z256,Z256⟩,⟨(R u88 Z1181 88),Z5320,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1940,(R (R Z7009 u44 44) u108 108),Z1940,Z1940⟩,(R u60 Z2962 60)⟩,⟨⟨Z519,(R (R Z4761 u8 8) u72 72),Z519,Z519⟩,⟨Z1396,(R Z5661 u126 126),Z1396,Z1396⟩,⟨Z2171,(R (R Z7381 u44 44) u108 108),Z2171,Z2171⟩,Z3378⟩,⟨⟨(R Z720 u80 80),(R (R Z4853 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1495 93),Z6358,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4008 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1032 88),Z5117,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u39 Z1770 39),Z6800,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2670,(R Z7795 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z300,Z4470,Z300,Z300⟩,⟨(R u93 Z1287 93),Z5398,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,(R Z7144 u64 64),Z1971,Z1971⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z555,(R (R Z4784 u8 8) u72 72),Z555,Z555⟩,⟨Z1419,Z5974,Z1419,Z1419⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z7443 u64 64) u80 80),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3465⟩,⟨⟨Z783,(R (R (R Z4892 u8 8) u72 72) u126 126),Z783,Z783⟩,⟨(R u93 Z1528 93),(R (R Z6424 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2475,Z7606,Z2475,Z2475⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4032 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1101,(R Z5206 u126 126),Z1101,Z1101⟩,⟨Z1828,(R (R Z6841 u44 44) u108 108),Z1828,Z1828⟩,⟨Z2754,(R (R (R Z7823 u44 44) u55 55) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z455,Z4596,Z455,Z455⟩,⟨Z1333,(R Z5471 u126 126),Z1333,Z1333⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z7208 u44 44) u108 108),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z573,(R (R Z4804 u8 8) u72 72),Z573,Z573⟩,⟨Z1441,(R (R Z6144 u44 44) u108 108),Z1441,Z1441⟩,⟨(R u45 Z2298 45),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3540⟩,⟨⟨Z907,Z4932,Z907,Z907⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6544 u44 44) u108 108),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2514 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z5003,Z983,Z983⟩,⟨(R u88 Z1647 88),(R (R Z6644 u44 44) u108 108),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2554 113),(R Z7732 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z191,Z4162,Z191,Z191⟩,⟨Z1160,(R Z5256 u126 126),Z1160,Z1160⟩,⟨(R Z1870 u108 108),(R Z6874 u55 55),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2921 113)⟩,⟨⟨Z502,(R (R Z4745 u8 8) u72 72),Z502,Z502⟩,⟨Z1360,Z5601,Z1360,Z1360⟩,⟨Z2136,(R (R Z7303 u55 55) u80 80),Z2136,Z2136⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4833 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),(R Z6312 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R Z7521 u64 64),Z2329,Z2329⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3992 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1015 u24 24),(R Z5071 u126 126),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1749,(R Z6775 u55 55),Z1749,Z1749⟩,⟨(R u113 Z2614 113),(R (R Z7769 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,Z4332,Z281,Z281⟩,⟨(R u88 Z1228 88),Z5340,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1948,(R (R Z7019 u44 44) u108 108),Z1948,Z1948⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z539,(R (R Z4768 u8 8) u72 72),Z539,Z539⟩,⟨Z1407,Z5718,Z1407,Z1407⟩,⟨Z2181,(R Z7396 u64 64),Z2181,Z2181⟩,Z3433⟩,⟨⟨Z729,(R (R Z4861 u8 8) u72 72),Z729,Z729⟩,⟨Z1500,(R (R Z6374 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z7558,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4013 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1039,Z5131,Z1039,Z1039⟩,⟨Z1811,Z6807,Z1811,Z1811⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (R Z7799 u44 44) u55 55) u108 108),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z343,Z4492,Z343,Z343⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨Z1975,(R (R Z7155 u44 44) u108 108),Z1975,Z1975⟩,(R Z3051 u127 127)⟩,⟨⟨Z559,(R (R Z4788 u8 8) u72 72),Z559,Z559⟩,⟨(R u60 Z1423 60),(R (R Z6004 u44 44) u108 108),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2229,(R (R Z7452 u64 64) u80 80),Z2229,Z2229⟩,Z3489⟩,⟨⟨Z790,Z4908,Z790,Z790⟩,⟨(R u93 Z1534 93),(R Z6436 u55 55),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2485 u80 80),(R (R (R Z7617 u44 44) u64 64) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1116 u24 24),Z5213,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1837,Z6850,Z1837,Z1837⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z7828 u44 44) u55 55) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z475,(R Z4616 u126 126),Z475,Z475⟩,⟨Z1342,(R Z5492 u126 126),Z1342,Z1342⟩,⟨Z2041,Z7245,Z2041,Z2041⟩,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z582,(R (R (R Z4811 u8 8) u72 72) u126 126),Z582,Z582⟩,⟨Z1447,(R Z6156 u55 55),Z1447,Z1447⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R Z7485 u55 55) u64 64) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3564⟩,⟨⟨Z924,Z4940,Z924,Z924⟩,⟨(R u93 Z1590 93),(R (R Z6574 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z7708 u55 55),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3976 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z988,(R Z5019 u126 126),Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6656,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7740 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4184 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1172 u24 24) u55 55),Z5268,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨(R u109 Z1906 109),(R Z6936 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z506,(R (R Z4752 u8 8) u72 72),Z506,Z506⟩,⟨Z1374,Z5611,Z1374,Z1374⟩,⟨Z2156,(R (R Z7355 u44 44) u108 108),Z2156,Z2156⟩,Z3337⟩,⟨⟨Z685,(R (R Z4840 u8 8) u72 72),Z685,Z685⟩,⟨(R u93 Z1486 93),(R Z6326 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),(R (R Z7532 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3998 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1022 88),Z5079,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1755,(R (R (R Z6786 u44 44) u80 80) u108 108),Z1755,Z1755⟩,⟨Z2626,(R (R (R Z7778 u44 44) u55 55) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z291,Z4422,Z291,Z291⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z5350 u126 126),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1957,(R Z7030 u64 64),Z1957,Z1957⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z544,(R (R Z4772 u8 8) u72 72),Z544,Z544⟩,⟨Z1411,(R Z5759 u126 126),Z1411,Z1411⟩,⟨(R Z2185 u108 108),(R (R (R Z7404 u44 44) u80 80) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3454⟩,⟨⟨(R Z771 u80 80),(R (R Z4869 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1504 29),(R Z6386 u55 55),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z7582,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4022 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z5142,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,Z6812,Z1815,Z1815⟩,⟨(R u113 Z2719 113),Z7803,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4519,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1321,Z5443,Z1321,Z1321⟩,⟨(R u39 Z1984 39),(R Z7159 u55 55),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u60 Z3067 60)⟩,⟨⟨Z563,(R (R Z4793 u8 8) u72 72),Z563,Z563⟩,⟨Z1427,(R Z6028 u64 64),Z1427,Z1427⟩,⟨Z2233,(R Z7462 u80 80),Z2233,Z2233⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4922,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z6510,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R Z7622 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3823⟩⟩,⟨⟨⟨Z161,Z4075,Z161,Z161⟩,⟨(R Z1121 u24 24),Z5224,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1848,Z6858,Z1848,Z1848⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z7832 u44 44) u64 64) u108 108),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z486,(R Z4686 u126 126),Z486,Z486⟩,⟨Z1346,Z5533,Z1346,Z1346⟩,⟨Z2067,(R (R Z7258 u44 44) u108 108),Z2067,Z2067⟩,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩,⟨⟨Z594,(R (R Z4816 u8 8) u72 72),Z594,Z594⟩,⟨Z1456,Z6222,Z1456,Z1456⟩,⟨(R u109 Z2316 109),Z7491,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3575⟩,⟨⟨Z932,Z4953,Z932,Z932⟩,⟨Z1612,(R Z6586 u55 55),Z1612,Z1612⟩,⟨(R u49 Z2525 49),(R (R Z7715 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z3982 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z993,Z5057,Z993,Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6673 u55 55),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z7749 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4210,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1177 88),(R Z5296 u126 126),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1927,(R (R Z6985 u44 44) u108 108),Z1927,Z1927⟩,(R u60 Z2950 60)⟩,⟨⟨Z510,(R (R Z4756 u8 8) u72 72),Z510,Z510⟩,⟨Z1389,(R Z5636 u126 126),Z1389,Z1389⟩,⟨(R Z2160 u44 44),(R Z7373 u55 55),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3352⟩,⟨⟨Z714,(R (R (R Z4847 u8 8) u72 72) u126 126),Z714,Z714⟩,⟨(R u93 Z1491 93),(R Z6338 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),(R (R Z7546 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4004 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1027 88),Z5097,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1761,Z6793,Z1761,Z1761⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7782,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z295 u72 72),Z4436,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1254,Z5364,Z1254,Z1254⟩,⟨Z1966,(R Z7124 u55 55),Z1966,Z1966⟩,(R u60 Z3009 60)⟩,⟨⟨Z548,(R (R Z4777 u8 8) u72 72),Z548,Z548⟩,⟨Z1415,(R Z5781 u126 126),Z1415,Z1415⟩,⟨Z2189,(R (R (R Z7437 u44 44) u80 80) u108 108),Z2189,Z2189⟩,Z3460⟩,⟨⟨Z776,(R (R Z4883 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1508 29),Z6408,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7588,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4028 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R Z5176 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,(R (R Z6832 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u56 Z2736 56),(R (R (R Z7819 u44 44) u55 55) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4555,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,Z5459,Z1328,Z1328⟩,⟨(R (R (R u39 Z2002 39) u47 47) u55 55),Z7186,(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z567,(R (R Z4800 u8 8) u72 72),Z567,Z567⟩,⟨(R u60 Z1432 60),Z6078,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2238 u108 108),(R (R (R Z7469 u44 44) u80 80) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4927,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),(R Z6520 u55 55),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z7632 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3829⟩⟩,⟨⟨⟨Z175,Z4098,Z175,Z175⟩,⟨(R u88 Z1133 88),Z5230,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1856,(R (R (R Z6865 u44 44) u55 55) u108 108),Z1856,Z1856⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7845 u55 55) u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z492,(R (R Z4736 u8 8) u72 72),Z492,Z492⟩,⟨Z1352,Z5554,Z1352,Z1352⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z7275 u44 44) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R (R (R Z3314 u120 120) u126 126) u127 127)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4821 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1465 u124 124),Z6270,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2320 109),Z7496,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3591⟩,⟨⟨Z941,(R Z4964 u126 126),Z941,Z941⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6614 u55 55),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7719 u55 55),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29169 ok29169)
