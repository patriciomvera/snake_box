import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864780749122306076) (lf 57349) (lf 57349)) (node (lf 1288081174635470862) (lf 123155772080156) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1026930679425286276) (lf 96767089967126) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040943791)) (node (node (lf 13490069641) (lf 12885450816) (lf 13490069641) (lf 13490069641)) (node (lf 8633859947400709554314) (lf 7822320301741961707564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040681671) (lf 108864805060676) (lf 16040681671) (lf 16040681671)) (lf 1720444884563640382)) (node (node (lf 26939175854089) (lf 8264916043329066860560) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (lf 680011) (lf 3408175)) (node (node (lf 7822230220957683957892) (lf 819738700165857304) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564843) (lf 108860778528776) (lf 1564843) (lf 1564843)) (lf 15906709733) (lf 3285391))) (node (node (node (lf 1597587) (lf 10603749406) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 98966650126366) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 1359910) (lf 57729796874311) (lf 57729796874311)) (lf 7852679253)) (node (node (lf 15944059559941) (lf 1008922877850550356) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318390243469) (lf 7084360467899201519662) (lf 97318390243469) (lf 97318390243469)) (lf 14027399313) (lf 3293443)) (node (node (lf 97316510998665) (lf 7822239221555506102288) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412501) (lf 7896161326730020814902) (lf 64324987412501) (lf 64324987412501)) (lf 8523604055) (lf 3473729)) (node (node (lf 87421443301511) (lf 9371909843336049639448) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559197) (lf 8707529812508821061644) (lf 12953559197) (lf 12953559197)) (lf 7986798663) (lf 3391869))) (node (node (node (lf 13221666949) (lf 878307492130979886) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 9371909846634584522782) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035209) (lf 129755526299716) (lf 128107132035209) (lf 128107132035209)) (lf 69826975162455)) (node (node (lf 702640716170477700) (lf 17047249022) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189316623) (lf 105564793733166) (lf 26941189316623) (lf 26941189316623)) (lf 1531287650685304900) (lf 3277077)) (node (node (lf 14161207443) (lf 117657408552976) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (lf 193520556818512) (lf 3391829)) (node (node (lf 7896026202252887867526) (lf 6641611578635998052380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575599) (lf 129751768203276) (lf 12953575599) (lf 12953575599)) (lf 15638257865) (lf 783705504496336912))) (node (node (node (lf 13356032135) (lf 12080930868) (lf 13356032135) (lf 13356032135)) (node (lf 15637815433) (lf 9371756731943835041836) (lf 15637815433) (lf 15637815433)) (node (lf 42336231399437) (lf 135255768875116) (lf 42336231399437) (lf 42336231399437)) (lf 140204310323383)) (node (node (lf 9731956871) (lf 6346391609265000529936) (lf 9731956871) (lf 9731956871)) (node (lf 1450033) (lf 139649654702126) (lf 1450033) (lf 1450033)) (lf 12618104422856248672278) (lf 3522847)) (node (node (lf 117108525670547) (lf 6420241640352802766872) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 1144037459110920268) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1892515) (lf 3473761)) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 90169885884436) (lf 581699) (lf 581699)) (lf 7315742797) (lf 810737553325326360)))) (node (node (node (node (lf 1138821) (lf 10940022812) (lf 1138821) (lf 1138821)) (node (lf 122056462221454) (lf 94568603549726) (lf 122056462221454) (lf 122056462221454)) (node (lf 56630687899719) (lf 114359276273686) (lf 56630687899719) (lf 56630687899719)) (lf 17114718383)) (node (node (lf 1006739467) (lf 963880284506996808) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 963864884029259820) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978771065159878) (lf 129755526299716) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 17114783983)) (node (node (lf 44531361882121) (lf 783705505100316688) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282405043) (lf 7379562420672666271798) (lf 12282405043) (lf 12282405043)) (lf 1810635) (lf 3309875)) (node (node (lf 30238650343447) (lf 7822284261949826400280) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575925) (lf 129751499767816) (lf 4362575925) (lf 4362575925)) (lf 16443613413) (lf 3195253))) (node (node (node (lf 1409392645) (lf 810742501865848876) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 100066161770526) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 108863462883376) (lf 44535120437257) (lf 44535120437257)) (lf 7852433461)) (node (node (lf 42333143932933) (lf 1144030864524427348) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460010125) (lf 7084369475098456277038) (lf 103915460010125) (lf 103915460010125)) (lf 1728595) (lf 3449251)) (node (node (lf 792713258540826760) (lf 7822284257551779889168) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987297813) (lf 123157516910646) (lf 64324987297813) (lf 64324987297813)) (lf 1843423) (lf 3162439)) (node (node (lf 118207768879239) (lf 711654508132024348) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564735) (lf 96766418878476) (lf 1564735) (lf 1564735)) (lf 15638257863) (lf 3506557))) (node (node (node (lf 2617368583) (lf 11678277678) (lf 2617368583) (lf 2617368583)) (node (lf 15503646887) (lf 6715398563727063498796) (lf 15503646887) (lf 15503646887)) (node (lf 1044949476249747592) (lf 127556637229126) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13798700558169410289718)) (node (node (lf 774704907479523460) (lf 6715299469142098378768) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61026049810447) (lf 109962840309806) (lf 61026049810447) (lf 61026049810447)) (lf 134704470319253) (lf 3424537)) (node (node (lf 29139004465171) (lf 6346382606463792283672) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691307031) (lf 9371954901322555981888) (lf 3691307031) (lf 3691307031)) (lf 123709958095056) (lf 3424599)) (node (node (lf 13745439023113) (lf 8264925057125391384604) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 114358739402766) (lf 12819292319) (lf 12819292319)) (lf 1908937) (lf 819734301515366416))) (node (node (node (lf 84122371432583) (lf 1144013269854871604) (lf 84122371432583) (lf 84122371432583)) (node (lf 127554490237064) (lf 7822239236948668891180) (lf 127554490237064) (lf 127554490237064)) (node (lf 59928820162573) (lf 127554355527716) (lf 59928820162573) (lf 59928820162573)) (lf 2023669)) (node (node (lf 96217938911371) (lf 7084261372214724771856) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416605713) (lf 864790089602433076) (lf 35737416605713) (lf 35737416605713)) (lf 118211661586583) (lf 3309861)) (node (node (lf 117108525703317) (lf 774702703892070424) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362526745) (lf 139652204838996) (lf 4362526745) (lf 4362526745)) (lf 1990851) (lf 3162467)) (node (node (lf 156134677913612) (lf 7896071240443822080028) (lf 156134677913612) (lf 156134677913612)) (node (lf 1630403) (lf 1212436) (lf 1630403) (lf 1630403)) (lf 7315497005) (lf 83567984271384)))) (node (node (node (node (lf 1138823) (lf 774706001822973982) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 7379481342685233922078) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 108862657576996) (lf 13490512007) (lf 13490512007)) (lf 7986896979)) (node (node (lf 11476770955) (lf 116561319460940) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 116559775957036) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978771065127054) (lf 127556637229126) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2089185)) (node (node (lf 10035389073414974177288) (lf 9371729694952907980816) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16308953267) (lf 8265006136212335362102) (lf 16308953267) (lf 16308953267)) (lf 122060556353738) (lf 3359035)) (node (node (lf 47830836371475) (lf 7822320290746845429784) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074925) (lf 107761266884616) (lf 4094074925) (lf 4094074925)) (lf 16443547813) (lf 3252619))) (node (node (node (lf 9463472261) (lf 1008913530458210348) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 109961766567966) (lf 15369281669) (lf 15369281669)) (node (lf 99135754491495030974873608) (lf 129754184122416) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16443547861)) (node (node (lf 86321394720907) (lf 14362894422) (lf 86321394720907) (lf 86321394720907)) (node (lf 6936768500368374268044) (lf 8264961095818015064110) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16309199059) (lf 3244301)) (node (node (lf 936845489248256136) (lf 900799095412162576) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702859460757) (lf 7896107289032050409536) (lf 134702859460757) (lf 134702859460757)) (lf 14967038111) (lf 3424585)) (node (node (lf 118209782145171) (lf 6420241642551826022428) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523358271) (lf 127552744914956) (lf 8523358271) (lf 8523358271)) (lf 16040911015) (lf 3408255))) (node (node (node (lf 10134560903) (lf 819754099167117364) (lf 10134560903) (lf 10134560903)) (node (lf 11208532105) (lf 95669054717996) (lf 11208532105) (lf 11208532105)) (node (lf 5167996939) (lf 129756331606096) (lf 5167996939) (lf 5167996939)) (lf 16577880247)) (node (node (lf 25840603766799) (lf 5829873768000938803216) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 8265096203806836424750) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 990909030104334484) (lf 3473693)) (node (node (lf 29139004465157) (lf 9371648634557661675544) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 117661166649416) (lf 65424633159703) (lf 65424633159703)) (lf 1892581) (lf 3440987)) (node (node (lf 1261021641035644936) (lf 7379508363183486566428) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17114325151) (lf 90169483231246) (lf 17114325151) (lf 17114325151)) (lf 7449960523) (lf 1008913528579162128))) (node (node (node (lf 13490004103) (lf 12214362166) (lf 13490004103) (lf 13490004103)) (node (lf 3154485291) (lf 9371765739143089799212) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531337228) (lf 127554489745446) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16510779624)) (node (node (lf 10671480967) (lf 9371657637358869921808) (lf 10671480967) (lf 10671480967)) (node (lf 12953460911) (lf 9371810779537410097204) (lf 12953460911) (lf 12953460911)) (lf 1108007568553951430) (lf 3260711)) (node (node (lf 99516339626117) (lf 8264925054926368129048) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 139653010145376) (lf 516147) (lf 516147)) (lf 7315726437) (lf 3309923)) (node (node (lf 120956816359564) (lf 900805692481929244) (lf 120956816359564) (lf 120956816359564)) (node (lf 46734412161093) (lf 8707655917696434176020) (lf 46734412161093) (lf 46734412161093)) (lf 15906717868) (lf 10200834072)))) (node (node (node (node (lf 1204363) (lf 864780749256523806) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 95668115193886) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 134151425392676) (lf 1646665) (lf 1646665)) (lf 16577880243)) (node (node (lf 909820592747806859) (lf 1335372) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 90673421238057828838834188) (lf 123156845821996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388905489) (lf 134154378182736) (lf 44535388905489) (lf 44535388905489)) (lf 17047486656)) (node (node (lf 79724190736521) (lf 98965710602256) (lf 79724190736521) (lf 79724190736521)) (node (lf 3557187605) (lf 954863182198439990) (lf 3557187605) (lf 3557187605)) (lf 1826911) (lf 3522875)) (node (node (lf 84023517546404981246148614) (lf 1143997876692156440) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499757) (lf 129751499767816) (lf 499757) (lf 499757)) (lf 7047274567) (lf 3449251))) (node (node (node (lf 10000375941) (lf 13087637548) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 116558836432926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 108864805060676) (lf 110514274869385) (lf 110514274869385)) (lf 1103514964915290292)) (node (node (lf 95117487743109) (lf 15033172035) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 864786791067549742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8929188018558074372242) (lf 3408145)) (node (node (lf 10134659219) (lf 1143993478645645328) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574676) (lf 1008911876090331200) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1843297) (lf 3391821)) (node (node (lf 118209782145159) (lf 774704902915325980) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228243487) (lf 9002803818478277361676) (lf 4228243487) (lf 4228243487)) (lf 1908841) (lf 734170311808974864))) (node (node (node (lf 11208351879) (lf 963869287243235380) (lf 11208351879) (lf 11208351879)) (node (lf 15637733513) (lf 810742496027377708) (lf 15637733513) (lf 15637733513)) (node (lf 15772246155) (lf 1998964) (lf 15772246155) (lf 15772246155)) (lf 16577781975)) (node (node (lf 87420906365067) (lf 7379400270195359711248) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781442908838841073806) (lf 117659421818926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1761367) (lf 3408159)) (node (node (lf 86321931657363) (lf 711652309108768792) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 1144030862041055308) (lf 135801968320663) (lf 135801968320663)) (lf 1876131) (lf 3318163)) (node (node (lf 10268885140) (lf 819740899189112860) (lf 10268885140) (lf 10268885140)) (node (lf 12953575601) (lf 108861181181966) (lf 12953575601) (lf 12953575601)) (lf 16040943819) (lf 13087408144))) (node (node (node (lf 110511187370117) (lf 954868685058244672) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772000427) (lf 8265006130714777223212) (lf 15772000427) (lf 15772000427)) (node (lf 14966988999) (lf 8707800048277673082928) (lf 14966988999) (lf 14966988999)) (lf 25502253116)) (node (node (lf 1187857) (lf 7084324422609508073488) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1008905279020564532) (lf 11879686289) (lf 11879686289)) (lf 1108007568553853078) (lf 3391789)) (node (node (lf 6641530511650192507012) (lf 7379508360984463310872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564861) (lf 82472499068936) (lf 1564861) (lf 1564861)) (lf 7852630117) (lf 3178861)) (node (node (lf 1302559) (lf 116558702215196) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 1228822) (lf 117111478853765) (lf 117111478853765)) (lf 69826438291503) (lf 1144003925751349272))))) (node (node (node (node (node (lf 286739) (lf 89620667269148) (lf 286739) (lf 286739)) (node (lf 10551960982613777367054) (lf 139648446742556) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670170696942895236) (lf 8707655918795945803798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17114718439)) (node (node (lf 13490135177) (lf 13087801408) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 7896107278036934131756) (lf 1417261) (lf 1417261)) (node (lf 13624729743) (lf 9076689904751377694788) (lf 13624729743) (lf 13624729743)) (lf 1720444884563509310)) (node (node (lf 44531361898505) (lf 94567664025616) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 9371909858729212428340) (lf 3691421747) (lf 3691421747)) (lf 190221820510282) (lf 3457327)) (node (node (lf 7822230220957885309060) (lf 8264961083723387158552) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466539) (lf 114358336749576) (lf 1466539) (lf 1466539)) (lf 16443580645) (lf 3309935))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 9371756724247253647390) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 129753513033766) (lf 44535120453641) (lf 44535120453641)) (lf 7852679221)) (node (node (lf 24740957921293) (lf 14227767331) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511117) (lf 810743595539005486) (lf 103915728511117) (lf 103915728511117)) (lf 15101206673) (lf 3326211)) (node (node (lf 114908697043081) (lf 100065222246416) (lf 114908697043081) (lf 114908697043081)) (node (lf 3557072917) (lf 116560447045686) (lf 3557072917) (lf 3557072917)) (lf 6376054815) (lf 3506497)) (node (node (lf 100615985504407) (lf 123155503644696) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058221) (lf 82472767504396) (lf 12685058221) (lf 12685058221)) (lf 7986798631) (lf 3416479))) (node (node (node (lf 13221798021) (lf 954858789453594670) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 123155906297886) (lf 12282355879) (lf 12282355879)) (node (lf 1044949476249747652) (lf 134153572876356) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 69826975162423)) (node (node (lf 774698310208405636) (lf 5756068777307456864272) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060967) (lf 9371810776238875213870) (lf 61026184060967) (lf 61026184060967)) (lf 1531270608053633044) (lf 3211543)) (node (node (lf 14161436819) (lf 123154966773776) (lf 14161436819) (lf 14161436819)) (node (lf 3691405351) (lf 9371900858127027437632) (lf 3691405351) (lf 3691405351)) (lf 23623114832) (lf 3424597)) (node (node (lf 7896026205551489900678) (lf 6715398554930970476572) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575583) (lf 82472901722126) (lf 12953575583) (lf 12953575583)) (lf 1908967) (lf 810737552788455440))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 7084369473998944649260) (lf 96768164659336) (lf 96768164659336)) (node (lf 59928551710733) (lf 9002803831672416895012) (lf 59928551710733) (lf 59928551710733)) (lf 140204310192311)) (node (node (lf 96217938927759) (lf 6420178585559972954128) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622125) (lf 100067638165556) (lf 35737416622125) (lf 35737416622125)) (lf 12618104422856248573974) (lf 3178789)) (node (node (lf 117110136283283) (lf 6641602569237720039448) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 17046683724) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1990891) (lf 3490145)) (node (node (lf 1279055281468375052) (lf 9371765730346996776988) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 614467) (lf 91269397528596) (lf 614467) (lf 614467)) (lf 7315742765) (lf 819744752580083736)))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (node (lf 122058542669974) (lf 9371720695450234617886) (lf 122058542669974) (lf 122058542669974)) (node (lf 12027736550504451858498) (lf 91270471270436) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1144045712696983726)) (node (node (lf 5033271307) (lf 13422362691) (lf 5033271307) (lf 5033271307)) (node (lf 26941055082509) (lf 11543347244) (lf 26941055082509) (lf 26941055082509)) (node (lf 999913480043151502) (lf 134153572876356) (lf 999913480043151502) (lf 999913480043151502)) (lf 17114783967)) (node (node (lf 44533509398541) (lf 7822203192758487072784) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148170899) (lf 864791189114060854) (lf 12148170899) (lf 12148170899)) (lf 1827027) (lf 3424567)) (node (node (lf 47830836387863) (lf 8265006119719660945432) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 134149546344456) (lf 4362575917) (lf 4362575917)) (lf 15906676933) (lf 3277173))) (node (node (node (lf 2483134469) (lf 819749701120606252) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 864777994974527518) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 114361021104176) (lf 57729259970569) (lf 57729259970569)) (lf 13724904574675183108148)) (node (node (lf 42334217674757) (lf 1144030862041055299) (lf 42334217674757) (lf 42334217674757)) (node (lf 130304812884133) (lf 819750794793762862) (lf 130304812884133) (lf 130304812884133)) (lf 5839167571) (lf 3514795)) (node (node (lf 936828446616682632) (lf 8265006115321614434320) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 99517816152213) (lf 139650191573046) (lf 99517816152213) (lf 99517816152213)) (lf 15101321375) (lf 3293511)) (node (node (lf 118209782161559) (lf 8264852999531353325596) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592311) (lf 108861046964236) (lf 4362592311) (lf 4362592311)) (lf 15638257831) (lf 3539325))) (node (node (node (lf 4764852231) (lf 11677491246) (lf 4764852231) (lf 4764852231)) (node (lf 100617059360903) (lf 783720898263105580) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044949476249731208) (lf 134153707094086) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 13798732086115580952630)) (node (node (lf 1171471) (lf 7822104113566684741648) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 954858784151928878) (lf 61026049777679) (lf 61026049777679)) (lf 121510330671253) (lf 3375389)) (node (node (lf 29139004497941) (lf 7084252369413516525592) (lf 29139004497941) (lf 29139004497941)) (node (lf 7986405415) (lf 139650862661696) (lf 7986405415) (lf 7986405415)) (lf 942183) (lf 3490135)) (node (node (lf 1677910037) (lf 95667980976156) (lf 1677910037) (lf 1677910037)) (node (lf 17114325175) (lf 1163278) (lf 17114325175) (lf 17114325175)) (lf 1925227) (lf 864780748316999696))) (node (node (node (lf 9731907719) (lf 864791194952532022) (lf 9731907719) (lf 9731907719)) (node (lf 127555161342088) (lf 7896026213243641315372) (lf 127555161342088) (lf 127555161342088)) (node (lf 59928551661581) (lf 7305793449980110340134) (lf 59928551661581) (lf 59928551661581)) (lf 16577896681)) (node (node (lf 10671480971) (lf 711647911062257680) (lf 10671480971) (lf 10671480971)) (node (lf 11879702701) (lf 7822284277342989189172) (lf 11879702701) (lf 11879702701)) (lf 135804116164759) (lf 3326245)) (node (node (lf 99516071190661) (lf 94568200896536) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362510361) (lf 123159664394326) (lf 4362510361) (lf 4362510361)) (lf 1990819) (lf 3195235)) (node (node (lf 103914386137229) (lf 8265006121918684200988) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 127553281785876) (lf 1663171) (lf 1663171)) (lf 13429720636300764741676) (lf 89620398833688)))) (node (node (node (node (lf 1204359) (lf 783715955963707422) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 783713201681711134) (lf 319523) (lf 319523)) (node (lf 15503909063) (lf 114360215797796) (lf 15503909063) (lf 15503909063)) (lf 7986896947)) (node (node (lf 13624254603) (lf 117660831105100) (lf 13624254603) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 9371900847131911159852) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071978770662473870) (lf 129755660517446) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2089153)) (node (node (lf 10035389090457605750796) (lf 7084360451406527102992) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16308920467) (lf 105565330604086) (lf 16308920467) (lf 16308920467)) (lf 15101305045) (lf 3391803)) (node (node (lf 30238650327047) (lf 109961363914776) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094074909) (lf 108860778528776) (lf 4094074909) (lf 4094074909)) (lf 15369543845) (lf 3277175))) (node (node (node (lf 10000343173) (lf 11543085091) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 954849988058906654) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532526851584983048) (lf 130853695766576) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 16443547829)) (node (node (lf 95117487743115) (lf 1144031961552699459) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 100067235512366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295916691) (lf 3244303)) (node (node (lf 936845489248239752) (lf 109960827043856) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702322458773) (lf 109964048269376) (lf 134702322458773) (lf 134702322458773)) (lf 2089183) (lf 3457353)) (node (node (lf 100615985488007) (lf 6641602571436743295004) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309039) (lf 129751768203276) (lf 4228309039) (lf 4228309039)) (lf 16577781959) (lf 3441023))) (node (node (node (lf 11208302727) (lf 864790095440904244) (lf 11208302727) (lf 11208302727)) (node (lf 15637733541) (lf 9371729710346070769708) (lf 15637733541) (lf 15637733541)) (node (lf 12175328511995280900106) (lf 1900648) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 17114783975)) (node (node (lf 25840603750411) (lf 6346382602065745772560) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384971431) (lf 116559910174766) (lf 131403384971431) (lf 131403384971431)) (lf 1098999269653364884) (lf 3490077)) (node (node (lf 46731190509573) (lf 6346391613663047041048) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730988573316399126) (lf 123158724870216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1925349) (lf 3473755)) (node (node (lf 84122774184073) (lf 810733699934355484) (lf 84122774184073) (lf 84122774184073)) (node (lf 9371810785588483047582) (lf 91268994875406) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16040960235) (lf 9663963152))) (node (node (node (lf 84122371432581) (lf 13087719478) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884478223274941366282) (lf 864785691555921964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027415751) (lf 135251071254566) (lf 14027415751) (lf 14027415751)) (lf 25502318700)) (node (node (lf 11745222791) (lf 6420241635954756255760) (lf 11745222791) (lf 11745222791)) (node (lf 11879702673) (lf 7822320306140008218676) (lf 11879702673) (lf 11879702673)) (lf 999917328870719638) (lf 3326247)) (node (node (lf 117108525670533) (lf 95667712540696) (lf 117108525670533) (lf 117108525670533)) (node (lf 516139) (lf 76974940848136) (lf 516139) (lf 516139)) (lf 7852597349) (lf 3342691)) (node (node (lf 120958896808084) (lf 7822320292945868685340) (lf 120958896808084) (lf 120958896808084)) (node (lf 55531042086981) (lf 107762072190996) (lf 55531042086981) (lf 55531042086981)) (lf 15906668716) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 900806791725080606) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 9371729702649489375262) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 96768163708966) (lf 44535120453701) (lf 44535120453701)) (lf 16309182643)) (node (node (lf 1155085) (lf 622659) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 9371954890327439704108) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395921) (lf 135253889826896) (lf 53331750395921) (lf 53331750395921)) (lf 3187075)) (node (node (lf 97316511015053) (lf 9371756716550672252944) (lf 97316511015053) (lf 97316511015053)) (node (lf 7852171315) (lf 1008906378532192310) (lf 7852171315) (lf 7852171315)) (lf 6510338135) (lf 3350935)) (node (node (lf 87421443301523) (lf 116558433779736) (lf 87421443301523) (lf 87421443301523)) (node (lf 499741) (lf 9003074032256896827400) (lf 499741) (lf 499741)) (lf 7047274535) (lf 3187075))) (node (node (node (lf 11074117765) (lf 810743601377476654) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 9371900839435329765406) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 114362363281476) (lf 114912455614601) (lf 114912455614601)) (lf 2023543)) (node (node (lf 95118293082253) (lf 15033983072) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 7822284274044454305838) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1744981) (lf 3457297)) (node (node (lf 12013707411) (lf 8265096187314162008080) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 12885524544) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 193520556818512) (lf 3457357)) (node (node (lf 6715326495144419672198) (lf 7895981168451274506268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523341871) (lf 107761535320076) (lf 8523341871) (lf 8523341871)) (lf 197919140266084) (lf 711647910458277904))) (node (node (node (lf 13355835527) (lf 1008905283517022260) (lf 13355835527) (lf 13355835527)) (node (lf 11879620745) (lf 7822230229749414133804) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 2015350) (lf 44535388921925) (lf 44535388921925)) (lf 16577781943)) (node (node (lf 96216999387275) (lf 7822122127965194256400) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 9371909855430677545006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 65426781003799) (lf 3440927)) (node (node (lf 99516071190675) (lf 8264852997332330070040) (lf 99516071190675) (lf 99516071190675)) (node (lf 855784546461073558) (lf 14362001484) (lf 855784546461073558) (lf 855784546461073558)) (lf 1925351) (lf 3375457)) (node (node (lf 84122707067016) (lf 7822239228152575868956) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559217) (lf 114358739402766) (lf 12953559217) (lf 12953559217)) (lf 16040943787) (lf 1144003925214478352))) (node (node (node (lf 13490004101) (lf 1008911880586788928) (lf 13490004101) (lf 13490004101)) (node (lf 11745452171) (lf 105564659515436) (lf 11745452171) (lf 11745452171)) (node (lf 16040730823) (lf 9076734929752535203888) (lf 16040730823) (lf 16040730823)) (lf 208914994790460)) (node (node (lf 9346855575561) (lf 7379472327789397770256) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766673) (lf 12080218164) (lf 106114751766673) (lf 106114751766673)) (lf 9076798001593970114710) (lf 3457325)) (node (node (lf 7822122132367603810436) (lf 810731500911099928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548467) (lf 90169080578056) (lf 1548467) (lf 1548467)) (lf 7852564549) (lf 3244397)) (node (node (lf 1288063580368977934) (lf 8265105201110486532124) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125907571875973) (lf 90170020102166) (lf 125907571875973) (lf 125907571875973)) (lf 1648378493627318318) (lf 783715955829489692))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008895937198424092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 7084324430306089467934) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026937276495052932) (lf 107762206408726) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140203773452463)) (node (node (lf 7379382255801213173892) (lf 1144019869408149568) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 109962706092076) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966907023) (lf 114362363281476) (lf 14966907023) (lf 14966907023)) (lf 1720444884026638398)) (node (node (lf 44533509398543) (lf 9371720687753653223440) (lf 44533509398543) (lf 44533509398543)) (node (lf 3691405331) (lf 123157382692916) (lf 3691405331) (lf 3691405331)) (lf 1827037) (lf 3506479)) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (node (lf 104466222563498) (lf 1114120) (lf 104466222563498) (lf 104466222563498)) (lf 15638241477) (lf 3342703))) (node (node (node (lf 1089541) (lf 1144003926154002462) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 7896026205547059920926) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 130853024677926) (lf 57729259986953) (lf 57729259986953)) (lf 7852564565)) (node (node (lf 42333143965709) (lf 14227767363) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812916909) (lf 8264952088618760306734) (lf 130304812916909) (lf 130304812916909)) (lf 123709085524113) (lf 3350935)) (node (node (lf 114910844559501) (lf 9371765723749927010320) (lf 114910844559501) (lf 114910844559501)) (node (lf 7852171301) (lf 8265105215404137693238) (lf 7852171301) (lf 7852171301)) (lf 8523603999) (lf 3522881)) (node (node (lf 118208171548823) (lf 139648178307096) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 90169349013516) (lf 12685058205) (lf 12685058205)) (lf 6912794663) (lf 3441021))) (node (node (node (lf 4764803079) (lf 963865983540641827) (lf 4764803079) (lf 4764803079)) (node (lf 11745419399) (lf 9371954882630858309662) (lf 11745419399) (lf 11745419399)) (node (lf 936859236700815496) (lf 114362497499206) (lf 936859236700815496) (lf 936859236700815496)) (lf 69826975031351)) (node (node (lf 774704907479523466) (lf 6346364587667236257808) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 61026184060943) (lf 900815588086579246) (lf 61026184060943) (lf 61026184060943)) (lf 1531287650685304852) (lf 3326231)) (node (node (lf 945853788350218387) (lf 9371954874934276915216) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3691405335) (lf 117660629778496) (lf 3691405335) (lf 3691405335)) (lf 15101321425) (lf 3359063)) (node (node (lf 7896026205551422750854) (lf 7084333436405832597532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114341567) (lf 91268994875406) (lf 17114341567) (lf 17114341567)) (lf 15638241481) (lf 810727102260609040))) (node (node (node (lf 40133852274697) (lf 13087703092) (lf 40133852274697) (lf 40133852274697)) (node (lf 127555161342116) (lf 7379517379178834346028) (lf 127555161342116) (lf 127555161342116)) (node (lf 59928820162629) (lf 7305793448880598712356) (lf 59928820162629) (lf 59928820162629)) (lf 135805189939383)) (node (node (lf 10671497359) (lf 6641539514444890226704) (lf 10671497359) (lf 10671497359)) (node (lf 26941189365777) (lf 9371765743541136310324) (lf 26941189365777) (lf 26941189365777)) (lf 103367511432038389123694614) (lf 3195173)) (node (node (lf 86321931657349) (lf 6715389545532692463640) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362526773) (lf 117661971955796) (lf 4362526773) (lf 4362526773)) (lf 1925315) (lf 3514795)) (node (node (lf 156132597465100) (lf 864776895462899740) (lf 156132597465100) (lf 156132597465100)) (node (lf 680003) (lf 96766955749396) (lf 680003) (lf 680003)) (lf 7315693645) (lf 864780748853870616)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (node (lf 122058542669966) (lf 6641611579735509680158) (lf 122058542669966) (lf 122058542669966)) (node (lf 12027736542807803314182) (lf 96768029491236) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7986913395)) (node (node (lf 5033287691) (lf 13423370312) (lf 5033287691) (lf 5033287691)) (node (lf 59926672416805) (lf 1144008871808434220) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071971074081079438) (lf 135253084520516) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 17114783935)) (node (node (lf 44533509398537) (lf 8264925050528321617936) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308936883) (lf 7822284278442500816950) (lf 16308936883) (lf 16308936883)) (lf 1827019) (lf 3178809)) (node (node (lf 47832447000599) (lf 105563317338136) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575901) (lf 8707601867903835865096) (lf 4362575901) (lf 4362575901)) (lf 15906676901) (lf 3162487))) (node (node (node (lf 2483200005) (lf 864785697394393132) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 8265006123018195828766) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 1441840) (lf 57729796874249) (lf 57729796874249)) (lf 16443662549)) (node (node (lf 42334217805837) (lf 14362001443) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 7822239238048180518958) (lf 130303739076749) (lf 130303739076749)) (lf 102158438002440724053245970) (lf 3547567)) (node (node (lf 7674638247921714299016) (lf 105562780467216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702322573461) (lf 900825483691229248) (lf 134702322573461) (lf 134702322573461)) (lf 1827031) (lf 3342663)) (node (node (lf 100615985488019) (lf 86871887822876) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592303) (lf 114358605185036) (lf 4362592303) (lf 4362592303)) (lf 16577847527) (lf 3359103))) (node (node (node (lf 4765048839) (lf 13087653934) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 7822203208151649861676) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1704016) (lf 1663051) (lf 1663051)) (lf 17114783987)) (node (node (lf 17043571204107) (lf 83572547584016) (lf 17043571204107) (lf 17043571204107)) (node (lf 91276186993368266130636814) (lf 963865983540887598) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 134704470204565) (lf 3391773)) (node (node (lf 46731190542357) (lf 7379400274593406222360) (lf 46731190542357) (lf 46731190542357)) (node (lf 7986405399) (lf 13422395464) (lf 7986405399) (lf 7986405399)) (lf 942147) (lf 3359067)) (node (node (lf 1677910025) (lf 9371729701549977747484) (lf 1677910025) (lf 1677910025)) (node (lf 12819226783) (lf 129751902421006) (lf 12819226783) (lf 12819226783)) (lf 7449976939) (lf 963859940119330832))) (node (node (node (lf 10268778631) (lf 1008906383028650038) (lf 10268778631) (lf 10268778631)) (node (lf 127555161325704) (lf 8264961094718503436332) (lf 127555161325704) (lf 127555161325704)) (node (lf 12248998395249496195084) (lf 107763280150566) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2023657)) (node (node (lf 11745222795) (lf 7822131135164449013776) (lf 11745222795) (lf 11745222795)) (node (lf 106114751783085) (lf 7896071253637961613364) (lf 106114751783085) (lf 106114751783085)) (lf 135804653068487) (lf 3162407)) (node (node (lf 117108257235077) (lf 9371720692151699734552) (lf 117108257235077) (lf 117108257235077)) (node (lf 171527438237720) (lf 9371954913417183887446) (lf 171527438237720) (lf 171527438237720)) (lf 8929278100447367282850) (lf 3228003)) (node (node (lf 121506572181645) (lf 105563585773596) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 134150351650836) (lf 1728707) (lf 1728707)) (lf 15906717924) (lf 954852741401444376)))) (node (node (node (node (lf 1335431) (lf 810737553727979550) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 7895990176750040891422) (lf 352291) (lf 352291)) (node (lf 14430036103) (lf 1343524) (lf 14430036103) (lf 14430036103)) (lf 16443662547)) (node (node (lf 11476787339) (lf 123156241842252) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 117659287601196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 127557308317776) (lf 1712209) (lf 1712209)) (lf 17114603713)) (node (node (lf 10035389090457605750792) (lf 810727102864588816) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929043885775664726162) (lf 9371810780636921724982) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15101304989) (lf 3473723)) (node (node (lf 47830836371463) (lf 963853888912982040) (lf 47830836371463) (lf 47830836371463)) (node (lf 499765) (lf 114358336749576) (lf 499765) (lf 499765)) (lf 9003074085041038983332) (lf 3309943))) (node (node (node (lf 11074084997) (lf 11544059948) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 963857187447865374) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 134152230699056) (lf 114912455614661) (lf 114912455614661)) (lf 16443416757)) (node (node (lf 95118293049483) (lf 15033172003) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 9371765740242601426990) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16309215443) (lf 3293455)) (node (node (lf 1543675923) (lf 1008885487811264528) (lf 1543675923) (lf 1543675923)) (node (lf 846776247694688404) (lf 954868679756578880) (lf 846776247694688404) (lf 846776247694688404)) (lf 1826975) (lf 3244363)) (node (node (lf 118208171532423) (lf 6715389547731715719196) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309023) (lf 134149814779916) (lf 4228309023) (lf 4228309023)) (lf 16577781927) (lf 3506559))) (node (node (node (lf 13355786375) (lf 98966985867316) (lf 13355786375) (lf 13355786375)) (node (lf 11879637129) (lf 7084360466799689891884) (lf 11879637129) (lf 11879637129)) (node (lf 1925323) (lf 1933420) (lf 1925323) (lf 1925323)) (lf 17114783959)) (node (node (lf 25840603750407) (lf 6641530507245635469328) (lf 25840603750407) (lf 25840603750407)) (node (lf 7010555477762724118670) (lf 9371900848231422787630) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1098995421161226388) (lf 3522845)) (node (node (lf 46732801187861) (lf 6420178589958019465240) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 139651399532616) (lf 100617327796375) (lf 100617327796375)) (lf 1990885) (lf 3490139)) (node (node (lf 84122707067016) (lf 7822230220953321111580) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 8707655914397899292686) (lf 1581121) (lf 1581121)) (lf 15906726091) (lf 10939924496))) (node (node (node (lf 9731907717) (lf 1144014369366499382) (lf 9731907717) (lf 9731907717)) (node (lf 11745468587) (lf 7822284272944942678060) (lf 11745468587) (lf 11745468587)) (node (lf 16040730827) (lf 107763951239216) (lf 16040730827) (lf 16040730827)) (lf 208914994790460)) (node (node (lf 11745353871) (lf 6641602564839673528336) (lf 11745353871) (lf 11745353871)) (node (lf 106114751783057) (lf 109963242962996) (lf 106114751783057) (lf 106114751783057)) (lf 1108007568553951382) (lf 3309867)) (node (node (lf 117110136348821) (lf 9371729699350954491928) (lf 117110136348821) (lf 117110136348821)) (node (lf 417835) (lf 78074452492296) (lf 417835) (lf 417835)) (lf 7047258181) (lf 3178857)) (node (node (lf 120958896808076) (lf 109961632350236) (lf 120958896808076) (lf 120958896808076)) (node (lf 46734412128261) (lf 114359142055956) (lf 46734412128261) (lf 46734412128261)) (lf 1957999) (lf 10201096216)))) (node (node (node (node (lf 1597579) (lf 954852741804097566) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 810734799445983262) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 108862791794726) (lf 57729259987013) (lf 57729259987013)) (lf 1108019665060905138)) (node (node (lf 15944059559947) (lf 1597516) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318390292621) (lf 139649520484396) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 135255500439656) (lf 53331750363153) (lf 53331750363153)) (lf 3227907)) (node (node (lf 114908697059469) (lf 7084369458605781860368) (lf 114908697059469) (lf 114908697059469)) (node (lf 29140480991253) (lf 12214435894) (lf 29140480991253) (lf 29140480991253)) (lf 8523620447) (lf 3375425)) (node (node (lf 100615582834835) (lf 8265105198911463276568) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559221) (lf 78074720927756) (lf 12953559221) (lf 12953559221)) (lf 7986864231) (lf 3219847))) (node (node (node (lf 13221601413) (lf 819750800632234030) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109418018) (lf 8265105202209998159902) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128106595147913) (lf 1605700) (lf 128106595147913) (lf 128106595147913)) (lf 69826975260759)) (node (node (lf 95118293049477) (lf 17046986878) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 7896071250339426730030) (lf 1433647) (lf 1433647)) (lf 46734814781461) (lf 3490065)) (node (node (lf 14161191059) (lf 116557896908816) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 1144019866924712000) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 193520556818512) (lf 3490125)) (node (node (lf 7895918115861830975622) (lf 94568469331996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341855) (lf 9002893890470824935436) (lf 8523341855) (lf 8523341855)) (lf 1621353597059760200) (lf 774708755769425936))) (node (node (node (lf 11208417415) (lf 1008913530995081268) (lf 11208417415) (lf 11208417415)) (node (lf 15637815461) (lf 8264952087519248678956) (lf 15637815461) (lf 15637815461)) (node (lf 44535388921869) (lf 129757942218856) (lf 44535388921869) (lf 44535388921869)) (lf 16577650871)) (node (node (lf 9731956875) (lf 85771570872336) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959783715618958) (lf 123156980039726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 65426780905495) (lf 3473695)) (node (node (lf 117108257235091) (lf 86871619387416) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 1144031961552699468) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1990887) (lf 3408225)) (node (node (lf 10268885128) (lf 7896026204447548293148) (lf 10268885128) (lf 10268885128)) (node (lf 106115624304816) (lf 134149948997646) (lf 106115624304816) (lf 106115624304816)) (lf 1071986469458493610) (lf 734172511369134104))) (node (node (node (lf 10268844169) (lf 12885426211) (lf 10268844169) (lf 10268844169)) (node (lf 15772016811) (lf 9371810775139363586092) (lf 15772016811) (lf 15772016811)) (node (lf 14027382927) (lf 127555160834096) (lf 14027382927) (lf 14027382927)) (lf 2089087)) (node (node (lf 26939175854093) (lf 774698305845559312) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460881) (lf 1144013269854945332) (lf 12953460881) (lf 12953460881)) (lf 778323) (lf 3506477)) (node (node (lf 7822230220957885309074) (lf 98966247473176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548459) (lf 96766150443016) (lf 1548459) (lf 1548459)) (lf 7852564517) (lf 3211631)) (node (node (lf 1288081172555022350) (lf 117658213859356) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1026937276696404162) (lf 7674593214670058078230) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 17114718443) (lf 810737553593761820))))) (node (node (node (node (node (lf 1106053) (lf 10469269532) (lf 1106053) (lf 1106053)) (node (lf 104464276177038) (lf 774706002426953758) (lf 104464276177038) (lf 104464276177038)) (node (lf 1630279) (lf 108861718052886) (lf 1630279) (lf 1630279)) (lf 16040911023)) (node (node (lf 1138699) (lf 1144019866924638272) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 954857684640301100) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040648847) (lf 127556503011396) (lf 16040648847) (lf 16040648847)) (lf 14093884494345342271550)) (node (node (lf 26939175837705) (lf 6715398548333900709904) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031301390908245950482) (lf 139650057355316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1810643) (lf 3195187)) (node (node (lf 17044108140563) (lf 864774696439644184) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548349) (lf 127552476479496) (lf 1548349) (lf 1548349)) (lf 15638241445) (lf 3482023))) (node (node (node (lf 2483101701) (lf 783720904101576748) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 8264961087021922041886) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 134151559610406) (lf 57729796874309) (lf 57729796874309)) (lf 7852564533)) (node (node (lf 42334217707533) (lf 14228676692) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 98967723868206) (lf 130304007577741) (lf 130304007577741)) (lf 123159329702032) (lf 3416479)) (node (node (lf 114910844559497) (lf 864770298393133072) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852171285) (lf 117659958689846) (lf 7852171285) (lf 7852171285)) (lf 15101321431) (lf 3547567)) (node (node (lf 100615582834823) (lf 6346391615862070296604) (lf 100615582834823) (lf 100615582834823)) (node (lf 12684992669) (lf 91268860657676) (lf 12684992669) (lf 12684992669)) (lf 16040927463) (lf 3473789))) (node (node (node (lf 1543626759) (lf 1008901984982138926) (lf 1543626759) (lf 1543626759)) (node (lf 12282290311) (lf 139648580960286) (lf 12282290311) (lf 12282290311)) (node (lf 1044945627757707400) (lf 1622086) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13798732086116386258998)) (node (node (lf 774704907278172292) (lf 6641512492847125954576) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 25841409253391) (lf 8265042160611307880494) (lf 25841409253391) (lf 25841409253391)) (lf 117112149942421) (lf 3408153)) (node (node (lf 1220629) (lf 139647641436176) (lf 1220629) (lf 1220629)) (node (lf 7986405427) (lf 123158187999296) (lf 7986405427) (lf 7986405427)) (lf 15101305041) (lf 3408215)) (node (node (lf 1253401) (lf 7895990175650529263644) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 96766553096206) (lf 12819292335) (lf 12819292335)) (lf 1908965) (lf 819744752043212816))) (node (node (node (lf 9740205138888510980100) (lf 1144013272338382900) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044931881714614408) (lf 819749695282135084) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388872717) (lf 107763145932836) (lf 44535388872717) (lf 44535388872717)) (lf 9372058511608756486326)) (node (node (lf 11745239183) (lf 6715326490739862650896) (lf 11745239183) (lf 11745239183)) (node (lf 35737416622097) (lf 7379562419573154644020) (lf 35737416622097) (lf 35737416622097)) (lf 135804116164807) (lf 3227941)) (node (node (lf 99516339658901) (lf 7084324427007554584600) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421721) (lf 123159530176596) (lf 3691421721) (lf 3691421721)) (lf 1925283) (lf 3539297)) (node (node (lf 156134677913620) (lf 7822284264148849655836) (lf 156134677913620) (lf 156134677913620)) (node (lf 1614019) (lf 108861583835156) (lf 1614019) (lf 1614019)) (lf 7315693613) (lf 900827138058944536)))) (node (node (node (node (lf 1597573) (lf 1144000075715338268) (lf 1597573) (lf 1597573)) (node (lf 999903581552427150) (lf 6715398556030482104350) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 14430052551) (lf 107763145932836) (lf 14430052551) (lf 14430052551)) (lf 7852679219)) (node (node (lf 9597722763) (lf 116559171977292) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 7896161321232462676012) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071978771065159822) (lf 114362497499206) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1148553160883421374)) (node (node (lf 10035244958226898321416) (lf 95667175669776) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12282388627) (lf 7896071254737473241142) (lf 12282388627) (lf 12282388627)) (lf 1728715) (lf 3211577)) (node (node (lf 30238650327059) (lf 900803493458673688) (lf 30238650327059) (lf 30238650327059)) (node (lf 532541) (lf 8707610875103090622472) (lf 532541) (lf 532541)) (lf 16443547845) (lf 3211639))) (node (node (node (lf 4630814725) (lf 1008900885470511148) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 105563719991326) (lf 15369412773) (lf 15369412773)) (node (lf 12101424440460528091144) (lf 127555160834096) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16443662517)) (node (node (lf 81000834017446539126980612) (lf 14362001475) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 7896026214343152943150) (lf 130304812884109) (lf 130304812884109)) (lf 14430150867) (lf 3211529)) (node (node (lf 936845489248256140) (lf 9371810759746200797200) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103915996881045) (lf 7822320312737077985344) (lf 103915996881045) (lf 103915996881045)) (lf 17114587351) (lf 3408201)) (node (node (lf 118208171532435) (lf 9371657643955939688476) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592287) (lf 1146892) (lf 4362592287) (lf 4362592287)) (lf 16040911047) (lf 3383707))) (node (node (node (lf 9597689991) (lf 1144009973803499566) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 8264925065921484406828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7181279307) (lf 127557308317776) (lf 7181279307) (lf 7181279307)) (lf 16577880279)) (node (node (lf 17043571204103) (lf 9371630615761105649680) (lf 17043571204103) (lf 17043571204103)) (node (lf 91277957943850287122169870) (lf 11677564974) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1098999269653364932) (lf 3440925)) (node (node (lf 46732801155093) (lf 85772107743256) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258007) (lf 116561655005256) (lf 65424633258007) (lf 65424633258007)) (lf 106994141370981130044981282) (lf 3391835)) (node (node (lf 1677893641) (lf 7084360458003596869660) (lf 1677893641) (lf 1677893641)) (node (lf 17114325167) (lf 134149948997646) (lf 17114325167) (lf 17114325167)) (lf 7315742763) (lf 1008895936393117712))) (node (node (node (lf 110511187370119) (lf 12215148598) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 114360350015526) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2007273)) (node (node (lf 96217938911367) (lf 86871082516496) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524526737) (lf 105565196386356) (lf 97318524526737) (lf 97318524526737)) (lf 135804116066455) (lf 3211559)) (node (node (lf 117110136316053) (lf 6715398552731947221016) (lf 117110136316053) (lf 117110136316053)) (node (lf 499755) (lf 139652339056726) (lf 499755) (lf 499755)) (lf 1876069) (lf 3260771)) (node (node (lf 103364630315148) (lf 9371810766343270563868) (lf 103364630315148) (lf 103364630315148)) (node (lf 1613893) (lf 91269397528596) (lf 1613893) (lf 1613893)) (lf 130307833233580) (lf 1008913529116033048)))) (node (node (node (node (lf 1597575) (lf 819744752982736926) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 8264925058224903012382) (lf 417827) (lf 417827)) (node (lf 8486466154191170060422) (lf 129753378816036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443662515)) (node (node (lf 13624270987) (lf 622627) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 9371909854331165917228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395977) (lf 129756331606096) (lf 53331750395977) (lf 53331750395977)) (lf 1843393)) (node (node (lf 10035389090457605734408) (lf 7822230214356251344912) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (lf 14832803997) (lf 3506491)) (node (node (lf 47832447049751) (lf 10201169944) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 127552476479496) (lf 4094009373) (lf 4094009373)) (lf 7986815079) (lf 3342711))) (node (node (node (lf 13221568645) (lf 11543273516) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 10603823134) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147973) (lf 135251742343216) (lf 128106595147973) (lf 128106595147973)) (lf 134705544077493)) (node (node (lf 86321394720901) (lf 15033720928) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486540) (lf 7379562416274619760686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14430134419) (lf 3326223)) (node (node (lf 3422740499) (lf 9664299024) (lf 3422740499) (lf 3422740499)) (node (lf 1098981675319574692) (lf 963875879145537600) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 17114587295) (lf 3293515)) (node (node (lf 118209782210711) (lf 7084324429206577840156) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 9002749775282748817420) (lf 8523341879) (lf 8523341879)) (lf 15503777959) (lf 3539327))) (node (node (node (lf 10134610055) (lf 954862087988478004) (lf 10134610055) (lf 10134610055)) (node (lf 15637815463) (lf 7379508371979579588652) (lf 15637815463) (lf 15637815463)) (node (lf 1663115) (lf 1949806) (lf 1663115) (lf 1663115)) (lf 17114783927)) (node (node (lf 9961448974183116652550) (lf 6715317483540607893520) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 8265105211006091182126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1098999269653250196) (lf 3359007)) (node (node (lf 83418980840614172431630340) (lf 6641539518842936737816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418967) (lf 14227767372) (lf 135801968418967) (lf 135801968418967)) (lf 1876163) (lf 3539291)) (node (node (lf 84122707067016) (lf 98966515908636) (lf 84122707067016) (lf 84122707067016)) (node (lf 1441187619047702576) (lf 107761669537806) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15906726059) (lf 9664225296))) (node (node (node (lf 10268778629) (lf 105564055633984) (lf 10268778629) (lf 10268778629)) (node (lf 11611234443) (lf 7896071249239915102252) (lf 11611234443) (lf 11611234443)) (node (lf 14027415695) (lf 108863462883376) (lf 14027415695) (lf 14027415695)) (lf 25502318652)) (node (node (lf 6420178585566483398790) (lf 6715389541134645952528) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953460909) (lf 954862082686812212) (lf 12953460909) (lf 12953460909)) (lf 1108003719927611542) (lf 3375405)) (node (node (lf 117110136283269) (lf 7084360455804573614104) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371881738282) (lf 81372987424776) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7047258149) (lf 3211625)) (node (node (lf 990895282651824268) (lf 10469605404) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125908377215173) (lf 127553281785876) (lf 125908377215173) (lf 125908377215173)) (lf 69826438324271) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 7896017198347805163550) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 114360350015526) (lf 40136939708425) (lf 40136939708425)) (lf 2007157)) (node (node (lf 42333143932939) (lf 139651063988300) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915728511141) (lf 6715425586424339398702) (lf 103915728511141) (lf 103915728511141)) (lf 15101206729) (lf 3260675)) (node (node (lf 114910844559503) (lf 819734302119346192) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987412517) (lf 1144014369366573110) (lf 64324987412517) (lf 64324987412517)) (lf 6510338079) (lf 3408193)) (node (node (lf 118207768879251) (lf 117657945423896) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559213) (lf 81373255860236) (lf 12953559213) (lf 12953559213)) (lf 7449927751) (lf 3375485))) (node (node (node (lf 11074183301) (lf 864786796906020910) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 117658348077086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 127556503011396) (lf 128106595131529) (lf 128106595131529)) (lf 69826975260727)) (node (node (lf 6346382602072256233604) (lf 17046683715) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189349391) (lf 8265006131814288850990) (lf 26941189349391) (lf 26941189349391)) (lf 64327135043605) (lf 3522833)) (node (node (lf 12013723795) (lf 9371900831738748370960) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319459988) (lf 7896161332227578953792) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 23623114846) (lf 3195219)) (node (node (lf 7896026205551489900690) (lf 9371720694350722990108) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953575607) (lf 114358605185036) (lf 12953575607) (lf 12953575607)) (lf 1621353597059760200) (lf 783715955024183312))) (node (node (node (lf 13355901063) (lf 12080021539) (lf 13355901063) (lf 13355901063)) (node (lf 15637717129) (lf 98967589650476) (lf 15637717129) (lf 15637717129)) (node (lf 59928551710789) (lf 134156257230956) (lf 59928551710789) (lf 59928551710789)) (lf 140204310421687)) (node (node (lf 87420906365063) (lf 9371648630159615164432) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 9371954891426951331886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12617996332616565440534) (lf 3490079)) (node (node (lf 99516339626131) (lf 9371657641756916432920) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161174) (lf 15033172044) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1892547) (lf 3440993)) (node (node (lf 10268868744) (lf 8264961085922410414108) (lf 10268868744) (lf 10268868744)) (node (lf 565315) (lf 135249460641806) (lf 565315) (lf 565315)) (lf 1941613) (lf 774708756306296856))) (node (node (node (lf 110511187435657) (lf 12886237248) (lf 110511187435657) (lf 110511187435657)) (node (lf 15771984011) (lf 900814488574951468) (lf 15771984011) (lf 15771984011)) (node (lf 16040730767) (lf 135251742343216) (lf 16040730767) (lf 16040730767)) (lf 1720444884563640414)) (node (node (lf 44531361898509) (lf 7822194185559232315408) (lf 44531361898509) (lf 44531361898509)) (node (lf 864788446912544912) (lf 116560312827956) (lf 864788446912544912) (lf 864788446912544912)) (lf 778315) (lf 3359023)) (node (node (lf 7822230218758660702340) (lf 7084369463003828371480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564851) (lf 107761266884616) (lf 1564851) (lf 1564851)) (lf 6778560549) (lf 3244399)) (node (node (lf 1288081174635470870) (lf 9371909845535072895004) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 954873085387358340) (lf 91269531746326) (lf 954873085387358340) (lf 954873085387358340)) (lf 140203773485231) (lf 819744752848519196))))))
set_option maxRecDepth 524288 in
private def p29568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffa20bc3e9082d0c5610f831489730fb425c4ded873619da200c3e708010ff61f383fc89db14cc2764d698b6635a267fc06119fd34861f38d208eeb0e0c1c0835c881716641f08775081537ae25784f09bd3066c0114de7865a0e1215dc4570a210ad615a837d05753796284848e9bc714146f0c509091533661e38cd88da71b4c1bb87650e2d1bce38d86f2993f174c64f4ddf8a5e34da6eec50f09f5376e29684f48b7715cc2dd47418f461d026ecc21b04d1132e09e8510898f132c2634241842609026bec05d04360d646be4dd781da008a6eac59b1b79374e2e985ec89db182469b44e789da139a6e8c6f30a9e1c6c3b94485890a14426b4c3e900be13bc20b477d8b9a1dae2fd854f0efa1e743b54d3f8f261e043788d688f2f010420046c58762124628e8d3e800716742e686490f1e1e5c3ce871b0ed61b142a7800303311236246850d0921373e1a586ed1ad11dfe3c8877e8e231ebc38883769b7b084c6de4dcd8066021226bc65d06c1135626a850709ad372e32e84f69b93145c0f84dc78a1e14342784dc58916370e28784f09b830f9c01e84009ad3084c6b4479b8b9a17aa273c4e70a211936326856c8f1b1e6c3c64d698b4635a2325c6bd0db1191e13e83848a97192c2a586469b7f084c2d282409b7b0b0411f4dbb8082076a151c3d10a6e082a14ec2a3053a0e126dcc5630c151dd62df87290ee913e62e4844889ef13dc28584f89b6f12bc27a440387ce100a1b1c5b300aa105a1b0c36106fe0d8a6dac03102323602386c2110e191ace3c886b29b67002c00381ba9b63001c0de4daf8946356a19fc6550cae06fa0bbc22d02ee0cee19f837b067536b63418dab997207fa6d4c52d081e13c26d3c5131b4b149c2a44da3834a14c427a41cf82d2145c26941c3839e2fa20dfc1c3002606fa5bdcb7717160ca45bd4da1875e147c6a44d9f97d2072c5fc45f3827205e22f8c5130a91154e2f985530be136760538d9b9a9e17a414b8d998f4e1bee3c386fa812f1244244809701ed365e2c98238898f131c2884d9586f2364e295820c9b2303ac011424f87920f341274d8f878e0d6a6c6c1390379362e2a885530c15362609c817e9b0f05d419c4d85811e03da6c1c52d0a21360604780c28f430ddc3d0879e9aeb05846ba4d7f843635f62da824e8db70f0436d4d798a0a35e26bdc5290a9235e62848488880b0f9c28984049aef1edc38cc3770e4e1c62385c7b30f321c2a6bac51703e535ce15982bb04ee0302680c3cd1a0135c629585489adf023c0604789896218723bbc7770f3a1e226b6c21d04ee008a6b5c6890c1535a61a582409acf00542b64d658b4a10361f0840c8f171e043c54d6386120e12372c21b0b6215b2357c04f1ab1019e03386e50f3a1aba3b4c7690ee9130626087a50e871e643a14d618c1203dc24547a18f5e1c42353c7a10d4e357e3ae853e9abb165c1f0840a8e531e6c39442238422088a373c05101091ac635886e69ab714a42a446158c2a1442386c3230aee00b411246ed86da1bb43cd870c9ab309d404a80f69aaf355c08580fd1791355e5ce81051759032609c817a818b031400480c89aab126c0894ccb8792332a6a4cd490a7d354e1da818903fd35461d68d2a9a9f0e642f486789a9b0e3c28d8d4b8a8235261eb8d478ec61d9439146db84ea0bb416d418389c21aa436d417d82fa002c0c14d4580820ffa6a1c47d09e5350604980c29a7f150469ec6851a771eb43ad4d3985da33a2364c7990d9134de1e7868e9a6b16141fe4d3386be13d418484af030134c618883849a5f0c241ae4d2d808205fa695c38f07ad34a6375870e9a4f11f45e24d2587ce1012691c58b080913a669185be88f311cc23c84e90a21348e37587769a43164c02184008dd71e7437246a58d4a1baa3a5c0a5014e26f236bc74b0dad347e11480228d5b1b842a086ad0ecd343668686d69a3b17d416d4d1b8eb6150268cc24f0b6216d43474d178436093a68ac1390375344e28a8cae9a2309d417582da9a1f0e9c6534d0d8f5e1d6a685c17302c2008a684c15d02da008a683c27505b5329e28b8ca69a0b05940114d03873e0bdc1ee4d018a6a03d41064cff843616dc12746b18f221ac2360c7810d811dee3c8877a8e8b1ebc3a24cfd8d7a1d7237cc7a30df133ee65f875c8e971ebc3cf47498eca1d2a354c6a90e9133e61d081f499ef17242254cf5834a0772679c2f107b933c613a82d699df32ac3d44ced8136177c6714ceb8f5a1e7a674c39f07b9339e1c182de99cb087410f838499c709d415b46cd8e3e1af63d186cc8d571aac35e4ce1844e0e8c1584cdf87d60fb42884cdd8956138266dc1470c3e134a66cc30919af09d41d1838499ab32fc38f4cd3874a059c0f94cd18746089c15c4ccf83ea07c41d2817e999b05bc0ef4ccb8346082a201c58f0805332637187698f361bb2392c6ad0e491a6e34d87690a9d331e03681a703b91c0e3c387028dff1ebc37f4cc58272008a661c4af09a533061168268997f1e8c3d04cbd8e3a32ee3d786d699731ed436fc7650dbd1eb63d787ac996f026c15b4cb5873a0f72659c3a3056532c63d687af0e3932be1d381f4995b0eb41c682e307ae028c39181e919571aac3694ca982261ae636687a30d71329e0b481f2994b0e340f34ca38a3e0ebc0ff4ca18106077a64fc4550911) (ReplayFast.packedGroup 6 0x3bfa372c5d30dc93c3610c821b04c93c2e03d80229e1312840994f07864a0d2c4284f058a3e3b9a781c0ad03d117662ec85109e0306bc0da80229dff0ccc76a4efd84f60b6a77dc3c90a6206dc1054ef98792068c1034ef78a6206941044ef58a6206941054ef3879206cc1034ef19dc23bbe67e853e9ddb3b84775ccfd0a811afe2a181130d7e1d9a774c50f0a1a13d2773c2011dcb343429f4ee38f5a32ec1de8eb7040217d406584929bbb14b46ee84929dc30e5c05181e89dbf091c1b04edd819604ba76dc2f30261131625584c49db3059c19d4ecb87160b8c7654ed78ac618e276ac59104711406122826288b7140422d84c285bb14b420a849285b30b741c082d89da714b40cf84f49da305a46e44eb1874a3ac2767c65509d93b3672e8d4e9d9709c414b4ec984860d8275cc6631d713b1e0b484d09d8b090c761c77505ad3b060d481dc9d7f14546694cb199621a0a75ec27105ca1d4a679c3c119e53aee6b485b706b93a9e75387a49d7306ac1af4eb7877a14943424eb588ae0262759c3c105ea0f72758c16703dd39ae0a38e6a9d530f047544eaf872e38fc31486d50f5619ea6dcc55d1b713ab628a8dae9a3b032c68e431d863a078a37ec6fd1d5732ac0f14ea985ea32d233dc5e90cf5341603e81dd0252077c09c805701b63412753c74309893a4e22b8e929d4b092c6c74ea387621a0a750c3bf07b93a7e07382d49d3b0e54314867689c31d242704e9b844e0c2c19a4e9581723a5274cc27505de039c30483cf05b53a5e11383349d2b02cc0114e9381ba0262748c2f91d1f089c1314e8d80fa077a745c07d19993a2618483389d0f1c543d44e858c7606141b04e83848e0d6a740ccd50cf11c2e38586829cff145468981f3007202d40ac80229cfb163c2004e79874e39e273dc4b3028939e628a8e389cef01b40ee4e758736177c33c4e7382ce0ce2738c227066d39be25784f29cdb104c2b64e6b8c3e0ce2734c16f0671399e2898dae9ccb01640114e6389723312718c5551c6139861ee8e5f8702338272ec7a91cb71cf429d4e598a56332a71ec3cd1c79395e1de86831cab32e41004e538296079a728c3830565393e2fa8ab301961b6a726c4af099d392e1c082b29c9305d40f94e478e921a1a722c3c105b5390e32286829c830c0c3884e3b9c7611b271fc391015a05540f14e3d81c6364a71dc73b0da11d263a487b48e371c6c3d4446f8f4e1cec2374e39817607d271bc2b11c6b09e42f64e3380821e1a718c5630bd938be1df8cb49c5b061431d835e9c57282405689ac9c53090c16a4e278a2a07d26aac0a701a20b941008d550f331aec36e443d887a1e62662c039030207b428847558b0a1d522d2c057198908fe2d2823e8e0f14c410542cf859e1c0c38345bf8b3616fa37bc7110dee0a5a712c3d90709388e298820c8c2f185c18a4e21807a0ffa2c9c59300863492242c13d097110d621a8dc08807010420144378b0a10da241c4830909387e192857d04493876184835e9a5334a41b64437886e100270dc02b0516088a70cc309078e0d7a70bc50509e938561d18ce29c27067c0a24e11878232d26c1c4af1b05376e2578dda9c1f142c2a447298e521b8a706c0350569382e1cf83dd1aef0e0415b45779aee1a02274c70d0aee13a2704c52d09e1381e29a820a8aeb166c2ba46f38b4a013416186f29c0b16c468b4e03804606b407b4e0187920d7a6ffc53f0e261d726fec30906691e2618887889bf709f42b64df98b02374a266c4cd1a4937de2ad85ec8123176c04882809beb116c38b4df387960e122dec51309a115d62ba85bc9acb14e434c47298e5235926f8c5370419058e0b181449bc30f24107469d8d3a035a6eac0370b0a10026cec3c3040d34661e482068f5f0c2c0a246b39246065c4a0469d8d661a723d1c50d0a911e76295820888071334201479980aa1d623cbc537041d1e4e29a82088f2301443b145758ed215d22dec0491ba915d62ba85bc8e5b16bc20b404b80961cb2379c6f31ac91e1e2c584008f03142c287848a8ee70f1c1ae47718162008a3b7c515074a07d23b6c51503e11cb66b285a505821bce39686f3047d1d966ad85291bc91b0629a83d10419001636080048ec706f40e083c90a6a08322dbc5b7082d1d662d484168eaf356c2948de08eab0f9c3cb475387323672393c21b1a3108961088224847f084c11f423d842608f2370c7270dc11b5639386d48d7f1c9c35f47158eca1c5239ec7650ec51c6e3b2873c8d471c6c35146b78e361ada384c7590e111a863ac86a08e571d6439546b58eb21ad239dc7870e751cce3c387328d771e1c35d47318f321cc2389c7a30e251bd63d186f48e731e8c39c47178f5e1c5a3a8c7810f25114e3c88452895b1e74256469f8f3a1a7a2a7c7730a9d1d3e3b8854e8e9b1dbc2a7473f8eda153a281c7570a051cde3a885028e6b1d4c28147178e9a140a38ac7550a051c4e3a78502895b1cfc25644538e6a114a384c73708a50dde38b83768e0f1c541bb46f58e260dda183c709060d1a7e383830684e71bd413940058d3e001234ec69d00091a8635080048d471a8c0024def8a2a35c26dfc04d1b7d0d8e1f48362849f086c1274d978432365a6b2c04d1ac935161f38d449a730f0469c4d2387ce348a69ac3e71a690a0610e82808473086411c43ff87ce)) (q (ReplayFast.packedGroup 6 0x37c41688a4301a22b72168cfbb1faa0e3c1eb871f197e0b4433b861f044e3b62168cadd1f763f541c783d70e3e1af46f8871d197614cc50b85f505a23dec0a381e71356277c1a481fa942f3eec7ea838f07ae1c7c65f871d197619dc30f900b0d1e19547e88ad71f3a285a805cfbb071e0f5c38f83a306fe39ac5004fd18e3e1af438e8cbb071e19544fd8fd103cd37c61e883a319ca3dec0ad816b1be222ec6c850099fba079a7bdcfbb1faa0e3c1eb871f197e0e3c32d8f0a85a30eb41688f7b1aa1401e11a86330675401630f8e709b2303c46c85003844e177c30f8e50a0030cec79986758c3e177c33a49fb93563fb44fd4fff895e073a7fec3010e213fee1dc82009ff332fc33c4dd781e6375a7fbc30b19ad3fd61cd8feb03cd3fce2e28ff18c6619c2513c0ef144d3fbe119816b0675088611083349fdb03441dc8f9c9fd733bc6f64fe99d961bec3684fe79b0a001c6c04fe58a6e332a7f1c15f02e2008a7eec6cd07ad3f6e65e83d6933b32f4100468b875a0ebc50b4689933a2c145b886890d151a360e0820a8d173f7432b868d0d1619543368fda9fc335f40ee4fdb9faa0e3c7dd83d70e3a32ec7ed8f871f9e020c11382691fbf1c9c02c8df09fbb3ea47ea8add14860eb46a880d10e3a32ec0fd8201030a148c7b78b6a9fb72b745218b2916d603447d94fd585ce2b72344cb71133a1a247ea4fd981363caa7ebc27907093f561c78add05ce354438f8cbf0cb63f4e2e486709fa3051c785c227067526765b88b051e163e1a4adc99d032e256a592c38306fa0cda513c0e90045260e4c18b250316289a418c30d0c3920be41788310ad93f3e594836913453eb645b88bb0ad93e1e7d68b5f1f322a62785c609079e3e1c7e785570ab2162411a85811f9a0e8c19b83091e153f3e3048f87079e17b42b285671f9a13b433686571e173f0c2ef8275071e335c18586790f561c941eb82e119e20b6c113826d048a33840478f0a9f9b0f3c07a8d109bbf19546ef4f8785d63e1a7e5c4550bb93cc61d18f309f930c2c0114fc78746335c672830d0ad919861cc8ee119de19e232fc6610cbd1aae35587229f8b143c2444fc183e63f040fa4dfb99ca37ec1c24fc3875e0eac5134a4f85ce0ba45274fbb875a3eea7e0c03901853efe0fa81f3007236027dec2e91f31355e6ab8ba9185603fc5e34fbb87562ac27dcc1091751341e1e78d069f6f0c341c24fb581a208027d9c19703f53ec67c1833c9f5f0e1467282790ad90a0600c81c0812b02541404fad85d22a627d5c23305693dc61d182e105ce2b741138f709f5314dc1e8868e9f4f18ac3c5874c9f4b18142b64fa385ce354232fc65f0ad93d9628b8f649eff17a47bf4fa18cae13b27cfcded1993051c30f84d4848333241204f9d8a4608027cdc3af04013e661c78d4f0ea61eac1b9872507ad3e5e1e483849f2b1bec7654f93830a0762724c3a51c913e460cb8f8f8a4607fa7c6c16f09a93e2e117826c9f130c24121835c9f0f089c13a8cb29f0b15b4328824d06b93e0e1c182b89f030c24738465b8c3e19da328c6510cb615b27bfc0a7052d3df60a3830106713dee37f871c9c030c247004f798df60a5a7bbc3a503e53dd6113826c9ee714b42474f7184ea0aca7b7c40f09ed35561dc8d548aeb109c2ba4d878c6a361a7b6c51b19b91ac617386b0881b01142064eb987963ae2769c4b71da53b1e2578ec69caf149472b4e73874a39ca729c3931ca539c61d18e709b7b01246de44ad87ca12b2183c217060d1a7e10b869e84e70854139445387c6114a384c3e30e113c0e1cb8f029ebf14947af4e43876e390a6b5c5ad1ad508fe026823e8cf70e6433d4e39874e38e2724c5171c913dae1e18d929bab0e84653432d8a6a3d4a09dc32d027513362c784cc887f10fc6ea45b780c216da6cbc0431b2d3d9e1de8cbb0f5a3d9a7b4c3c31de93d9e2928f5f03fe18ec0c284f49ecb07cc0fa808f1a153d8e0b981f69b0f0c246c34f618a4a1e7c3d58cbb0f5a1c941008eb7058a35427afc3bd0d0539ae1cd86bd197e079c7358dec9ebb05347adc39b03cd3d661218d8e9c8714847214f578a4a32ec3d68f5583fe0d343414f53879a03d41074f518a3a14fa7a7c3a71cfd3d3605d8eb09e9706246514f4987920c240d18f478cae0d7a7a2c51b0a7d34660db8d189e870c241d18e968307060c0ff4f41874a329a002c0890052001279fc523031607fa79ec0e502553cee29a8f3981ca083279bc53f1a7734ec3414e29878e38a279ac1a307920d6a799c38306f63cc611382b29ccb0b5c16d808f1cc939461d18e509e5f0e8c1138e519ca239c2796c0591afd3cae1cd81e88ca702940f4464d8ca61932794cac916660b9c499479787a21e5a30bc3ab05c609c41bb83430599093e127820a827704ec30b44cd80821332793c0510272074c0e04a7f93e2028c53f4f25838a0762791c02f0afe088a6b3c0171acd3c8679088c7029a2352790c155029e230a78fc58d1ba535ae2e98d6a9e3b091416a4cfb99f619e278dc41108893c660d581d8922b23d40568914881b107c206406780ce088a78bc52504013c561cd867882af1bec3904005800a055a230c4610e2d3c4e32a84f091f706ac78948d99262236405688fa9e2719741af4f11921e24b4358c2e3120502be35880ae9e1f16042f74eff807e) (ReplayFast.packedGroup 6 0xbc41de85250cb607fc0658185218b431471450c78c3e330a862c3831eb13b5603b8ed4a1730e6c85c50c3861e3d62860c0351da91a8e0a481510d450d561aa82d4a17f32ec3d68e2d0706347285ec27519da1ec436c8d1c8b0f161c15a50bb8356376a85cc6bd197e079c85bc3271bd90ca61948deca16b0e4c0aa81e699db0e6c35e8cbf19d934761de8d1c9f230ed47c84ced9e5633b433c50b38c763a8a858c6bd03cd42be318856ca15b006c00680c0a15700ec01c8334a153040c5be429587160a527d2c5ff1f49402e84e900b0185429e249840f094d42961c58296a147175424950a1867200fc19b509d8022001c0614fcf876e3d5c3654f178a4a0ef40ff498b877a3d5a32dc3bd1e2d0b4632d8d010cb60b447d08b7105a2196c1e382431316290a168d09d05a23f3c5a3509f9b661b9a38dc4710e36353a84ec65b21370e7467942d185a2426c32d82f11969426e32d83c105a142662f48b5ea12f161c2c1833aa12b103c80dc52d203528f60c681891479424e2fa80cb05b108de0b882370675424602e82d8a11f09ec75a508d843a086c16b508b88aa360a72aceb7077a149472a4d999b320a62844c3090c6618bc7c246078c02181c2b6426f8f5a09bc843c5f51d6d09be1da8cbb0f5a3c5c84080cb0e2209bc16d5085836606b4011508380ba0b527fec3b51ff942061db85251ebe0d3c0ff507f807200ec19d415782ae417282fc4b70a213f0e1d281711f8541761c583d68ea708ec1ad465b8cb62b7482e905f04e21d4c5af507d8c3e051c2624e6d891e123422a8e6ca0470f24811507b8a42191472184ab031a13820bac6350a2e05d2716c525077a32ec3d68e2ca0f30cd42c88338a0ef154c61850758c7613ea839c3c906b941c61d28171067600ec0f7506f80be07024b8c3c912e13e5e1848f96949f293c8378abe8307148c0c1417582ea330a3ccc26504da014c68b410f8f32043a837c2e705ca29e2836c23b06b941ae1d883d6a0d3015c0dd506799aa0f5a168c2d1168d41961e1820ca0c70e6433d8d991efd332e29a8ccaa0c332ac3da505f8cb62a6282ec2e515313fae7f58ee0a0a31b2c1dd8cbb13bd412e29b8cdea05b09d417582b29d4b1ae408b4dad83421e4a5a4c0cb02252c461c68a2d829a079a4f5c1a71d4908ce1d182332049262e29283bd06120d7482586738c7606146d6465ba05a41441e0865b078e2c441e68a2d079e2d241c0837f0746089c1758e71066a0acc30f85df13d6262c80f86d9197e19ca286c50d20b702d404c50578736194a828c65b20a22d1a4f5c16720ae3fac4f550599b221e4a82bc14702ce3d6c4f550558c3e0cda828d02d077e0e041bf83a305ee41441138e7105661624337826d00a637dc68b5053896a193c3178830a0a30bdc816837f044e39c43378264830712ac0c1504f8c120b7a6d5c3bd0a4a36ac75b4ac7877a2b1a826c48709ed412e184835aa093082c02b820ca08f0e8c0b880bd03dd41163cf87ad1c85410e60d8bc7059630ca820c5050a12124a81fc6d903fd356602881ba868735646c282b6858f0d0c163503d881e14b4244503b87060ac2816c65b205a40ea810c227074600cc0189020a0770e8c1ee8b46a07300c40424fc58a5a3f1281bc7b11c8540d600480f6a06712e428845778a460ef472181971b550cae1958384858f0ecc1a582c70aed40c60a381daa00b14d41059005041940be1d1823302e20cd2816c65b05ee2d1a815c3090cae0d72814c5c904d1409e80b805103811a1e31d8686958f09d416a8cf1019617d45638f16846b08d4728500b8016070274bc3c319693a0e0298d7e9c0b014c7024cb980660cea563ccb91d6d25c60d98e828cb70f5432d47a58c7617d43404689879e402a32dc65b05a233647e7465b9be20e8c16883170d12089c81383091ce20cd40a38fd5071e196c3d287ab0d921c947d183d712e22b7c56383a900ca195c74b81d0a04f0b447e74cd1964a334266bc3cd19ad409605e82b0a04719740db835ea04333841c18334a03f14946a9501d88d219e280dc78109e5406680b81c09fbf14dc1e88fdea02f0c2c09c8334a02b0e3c33b50138cc61a3a808c1a503b1403e29685b6a01b18d40b7833a9f070e8c7c18334a01718142ff8fc6a00b066c6c84fcb8c6608bc19d427d84fa3f2a7e2cfc509e53b2e22a85fd0bb9055e0ab8ecaa003103c2224fd19fba194a7e6c0a317513f0e11683349f770e0415c4fb5871a194a7c3c04f00ae075a168c2d11f0d3e76207848c9c5b3d7c71681fe9ee31af41748e738e3e0f5a70ac21f1f910b461688df18cfa1a624e4c3b11391347675b8d1d1e2d0cb60d2832c85a32dc4168827507460f3c7fb8e1519ca37c41708f711176089c6708ed9017a162473285ff0bd937c670a816705a20f3c66b8cd9071e37c46808fc307ae1c7c65f8e729c2b0b4413a838f1c2a0b847b88a0119c2177c04d86791ef733bc7954e1585a238547d083ab16513a5e0c2835e9c2b0e3c1eb871f05a237c45008cbf0d7a3cac33c809b0bbe3852739c227200137c617582d09bd318247e642d185a21a6256bc1671d2d285e1d182350c660cda4fdd0050ced277e2928fb493933d5c3cf49ab834237a2168cf8705a23f547a483091d721a2c1d1838f07ae1c7438f8cbb197e39ac4d5865b1ce526ae4fd89c885a3))) (q (q (ReplayFast.packedGroup 6 0x1002376c6ed1b7d470e027808499630ec42908cb11c29396e72d8ea2a383144c26751bf952217a45ab51bd8a4e39ba8ddd1bb1266125c49b51bb893a126c5a64d3b8a3a34ea8dcc189076a456a8dbc51319853ec61d182271f6146d6004800700f244d28d9cf5b0c97192c0ff51b19ca6192c79f51af893e356a8d6c2f7073e3a828d5cd470a853a9e74e86291d4d423e1c981e6a11b0ef41014fb387763cda6c3c3b51f651c161d28d868c0303b4847427d8c0209f230bc7050c2d39968468e649dc714947714e0380ae380a75dc05f1d75160e1db8aa8846b160c11a4f61875a3d8269ec51d1a7a14fa83fc3b1075a0eac55a40c7a0fe031a8d4cb91084e2e5a8d3c3990ced46961cb81e89b9706ac6e551a3871e368267dccfb0a7d46866a88a1a9ff30e3c7fc49c582b627128cfc51d0a3e146c520519d8b1e34928cdc0d12291466628e851f11e1465e1d78f3e996f39ac7958383196d4656162865aa28b353c47c4ffb81a23fea892c52d09e534362859144978f017c20b4b759a1a15025b9c51f0d961af465d875d040204142a0410da24a2dcc5ba8107173904065e3810116ea04345e4519384fe1772021c04307fd464628e8d4aa31f154420b518d872e079a72dce5b0f6934ee69d854094a70b9c1748a52a3170dfc1bc8336a313059c0ef4dc39b86124a8c3c38b1a95451e00c800b018504f609e817a896708648a341638966058a8c2c42b1909460e7f181f2a3031ab432d517f871a07a28a3c21d056538561c7906a9c270e947f18e15228d271625b8e12936f27144db82e71361271617482e5138945f6781917b8daa1eac6a74bad9a420ff46a2858f067523f647e89268e172eb41ff4353876e1c2c1a9517993de2cf4052892ea2ef0ec48334fb9871e3522021c0431f713cde28e8f36975b0e940b8803d03dd2df65d68b7c86730e9470a8339066e08647f151759afa13c28b9c18522b537661dc915a8b6b08646ec424f8b6a35f41275161843245828b8c0a5134d45be28f86ad03f9209e200800d0ad91efe41387bf05c61ef2413c2e905ce209a0b1c30b02c545b67fc86d89c270c2c709516b875e0f5a8b4c037080142ae85580c082032f1c08081051705459e31b833681ef002400380f6a2cb126c59651638a663ea41e88d6904153ebe1d18fae8aeb30b46268c2118a62f2c2ba8c3ca2c3086c131515f991e32542128b948b33314c2cc8c46a2bb162c1fe4b73820203f45b950a9832e456a081c0ff02062dca686cd0d03fd2f1e5e390a91855456e28f8ee503fd26a605380a3135137ce1848df2a2b305ac0ad8d909f730e8c01e80411f612eb67dc8bad020e2e0a7dcc10b021a2dca5becc2b1f722df247ec90905c623f28abc0a5136d45561d28fc999ca3f241c24c25858a0b04612515386fe1a3a8a8c61f20cf0e3c8339014a29f32fc6a7514d8a3e0ebc8a5c5411a1a08028a4c3b91e09451e0fb80230a0e0512773c51f075e3b9a8a2c50f092510be032849d085d0a060088280a287089c80b4d1d8f5a32ec13a82ef078e34728a0c5171c7144fe17c807d025211fc099498380fa170c4c1513d81ca3bda857c0e51df118b631690aea2773c0c366905c9db701f476d513987923cea522c3b1075e291289bc0e50d8144d668481dea1f30e6c35e8cbf1e5619e404d90f89e7314d41e18f389d3f090c74f513399d619e2898c5891daf3b5c2f6510586064412897c1a704960d82896c16903ed260e124826a92b7256c4c14ec78a2e3b1a895c51703e9359e87f8d670ad940d60279035010944a612187751c5141a602e8d16947b448c834495b947a256a812c2292049449e05e835782ca07ba09fc357027d44965d48b7d01f62f1a891c019002603da6b3cd67003a03da890c48708fe110a88fc239007e077a09fc13f0c314476116807704c5186630c8314a23703cc16c5119833a430a734c6351cd1445e0d4804f03b942f61cf83c105da42f288ac1850c76032c2fa8ee920d93d8e28b83a7017a3d8a889c3c31c0d277e1dd89dea17f0f1c85f5111807e0ac2887c52d1ecd37461c4838b14b9084e1098dd1047944361b28ab0a2170e3c33c51098c9e12d42785107a13a40e26d6cd911b5a008a262c14f0989441613883910de9429e2a8858d0f3141b629690a71ee519ce1e38243077a14947ac867306b91c0e36c86dd0dea1c0c180906d0599185630a8638a133426454c51038bea43aa194c32903cd440611582649e3f3c7c15850ff8036005407b4753879614cc32f85fd0d1d0dd61ba83010ea60b3287ec6551b6d43ee32b868ea1f3177c15a50f78766390287ac3b306061b4a32fc5330ada197c301868ea1e7198c6db50f18c3612dc18a50ef86220d72876c2eb04860f1c5634de58a0a3792875c2eb04860f1c678443b88760212189c313070943a600c800b0181439e00c80c0a1cb32ec3d68d1ca1bf0f0486f50e3894e122a870c5f50cfd437e17583dc9fa30e347e850c783ce37b40a390c6a1bb42d46778e9ca1b708a403b826ca1b342e43d850d788fe081a86ac0310181434e2a8860aa1a30f0c1ee4ce985ee0f0c67450cf861e0d7a866ccbb0f5a196c75b80cb2199430613290c104d52db62918b6ca19b17d416f50138796404a865c03f04d143262e4826a9d870f1c12182f121921b7c3da8f5f1d6e18ec2fa8ec2a193) (ReplayFast.packedGroup 6 0x3c6eb4d67801e3642513c00f144d1a2600786889a3f003c7e34d0b801e37ea684c00f1ec934160078e648c9b003c32646e5801e1b9267dc00f1e9d33c60078f848ca3003c3284cbd801e3c02612c00f1a112fd60078d0a9783003c74a4bbf801e34125ddc00f1cfd296e0078e028b77003c6b6456d801e15b2011c00f0045165e2cb85ba93ab147467d48c189563a9a45dc03707fd22c652d89d5015a2bda446ca5f10bb17a457d484da29e1c7a41cc1232071208e019805103a602123fbc3af071a07a435e8b731ce507960a681e48fb33e8c65e89de8f0b003c15b82b3011e347a3b8c38306fa0cd2346c00f016e1dc22b4c00f0b1a1b922b2c00b1b61157e2af846b177e11945dd446b88d211ac642455f992e2f042338c888aaf0b8485f44dd89ba311a1f6c2e920b90fa634f871083db0b8416d40218cba3b2200ecee71b420b1469e400f911a007429c800f0d31005e0658c24801f217445d800f003a2302007d04b10460ef442e88bb0a3e003c41c801705f61fdc1f4854109221d6c65d87ad040207fc7af80cb030a18ec36d884d058a377445884dd1851003e41c80170fee0fa424a8d791c72003a00bc02110ba22ec00b81ed11821a34426402190720e7c3fb85650aae00842b483c105da09d42f6838521d63ccc18a401790ba22ec00e801710ba1f6445d40179182217445d851d0abe20e42a0875b0f5a005c69c884c802f217445d851d078620e41cf83e90042005c1f683bb0d0618ec29a820b0f0a3a8427881c08f0b0bdc41c455f90ba20e43fb878519e215942af855707d215a48258d6717ea1232825cce91071410e1df8e1c8f0b20e41cf8cf31072157c00b878499e30f041768cf0984b30948214f8181760ac2711c51d1c4535860a381e6907320e42b285570bde315268dc3bd1e7d2fd68f384a68d1b0eec411868d1e09229e8728d1a913b0e8475048918956053c753488d90ba22ea444d1df1ca508e611c826c910744cc75b4873875a0f5a3b4c07f026116fe2df8769047921960a3809b03c921061cb828f03d120361d08cf28fef17d40f685650abe182c680880d0fee1ed439e885d1ea222ea406c1ed11811fde75b88228fb31f6424d889c8fcf0e841ee468d97ea1f6200ec693003900be07186c0803b2244441801d209622c428d802f0a7e0e3c007875d0a2e32fc45386770cf23a7430f88391f022192017c01d07a214dc4468021002e1a3200ec88d0d2600743fb888306d221ca00ec823111a224400e8841005e20343f3818b1111210628f86931f423b944204cdf8eb614fa420c51f194607fc1dc884083db14cc0f68cde803b1a4c00e8d611105007624a801c9ac3223441187f70fb2147c8f9914d11623b3c5fa4489871a47321f5c38f2399007629983e9002e0fac00e8d61091147d639d8760a3e71ab48cb51f18a7a47be67e8e529f1b18d47c651ed848609928f5c62917d947a61ce8e88a3c70f4477a41d580fa07527a3c30907963d1a5c3c41f170d335666a8e9ca3c301fc0ef46cd8d9a079a8efccfd0a85476606581fc911b479c44651ad8eba434e65f8e9ca057126c6a54fad879640aa7cfc07f2311388e24d854099df14747514bf5904603444264839913a17a441c488d805e2232033c06718ed2dd61e18e228f0b46b468b46b78f0a1adc06b404d8a0a07ca017c04d005e314a1f3cb7518a501361f3804d16eb107461e4027804e387a448c52f112122861a586ec897b30f4623841f1709117e28f83b516e907b6282885d0aca157c2ab83e90ad20f9c1f6800f0a2e17b47d6889d114e30f462a846508d6117c2a18baf0eb607b45f484bd097e1c5c62c851b0cd213c4458480d87d20f9c25080810889003e007880c90bb003c7cf85151019168628a8d5a8483151c288400f90ba003c017804d083a314a026c3e9188d00be1f48c4710ba107c336866f170a316462d85a104be096460a8c21005e01341a582411c3d21761f38c3c8fdf05345f447d199de3d6a28cc215042e1bd2007c88d23be146442e90d3114243743e891d9114207841f48021001e0f9c222807f0fde05ec0a68bf4a3b31464869885d114243743e884a11119434e8ef8f9f0a8e31327cfc52919bd2176869851910b93c4e1ce889f861239aa449c2f9044e0ad2448c3e907da3c4a28cc891113e14643ae86bd197e3cac2358f148a33477c2a0851d0a3614641f483ed116213c432a88c09123477c44885410a32224a448c89f07ce1d748ec8f9f1121227e8ef888d23c2478c250885d23d22272449c3e907da150428d851d11263c4c44f51e98fb2415c05286d10d7a1cec3ae846d09fe150271dc0a51c75479e1f483e723cb17240418446a3c347842a2854719bd478e8ef91e187ce30ea8efc88d092a0f9c1f485c9088521762b2855f0aae15a47d647d18fa20b4442e51dd8736476e35e8cbf203a3caa7cfc6bd197e3e7c7ad4cef99de3c528ecc6bd197e3d6c25f8deca1a70f9c1f6851321a613448e0c61f028e3fd2869c3e707da47027bdc5df013631fe7bd8f1480cf31fc26e8c00808b011401380669cfb0e847b24d8189a239f426942a18ba6434c2f6403b80760a8408d8d80a3af196427851d58b1e46da8e9c5e9126d47461d081eea39f11cc6c1435587060d528e6c3af0a3e352a8e5c72323931cf429f51c78a560f0c10551c5801a)) (q (ReplayFast.packedGroup 6 0x2c8c31481731652055c00b8b1306262acc1d682db1246419c17081290266032c072849522b115a600b836b16250c4e00b8b1302e62ca46808a29075e055c300886f0626002c009856915c645cc709456985b6248c17980e7002e2c4c2b4807d1f911afe39e8f508ad3055c094431385b6248c17981570c02039c43783131656182416c82450ad10c4e16d892305e6055c30080e710de0c4c2b4c02300ea04a2189c2db12460bcc00b8b1302e62ca46808a29075e039c0ab806b048a04b416c84950bea124216dc157002e2c4c43786db05c20b9c1748ab314de0e9c16d86bf14510b6e13a82b10452180407a83cd05b615a41898f1c8db7005c589817316521b6c5148b1d1f32126c53790850762479a842c1731652005c589838f23560f5a36dc017162605cc594838f0db62c7282cc18b22b53b1e0728792899f0f34071820682af133c5149059002e2c4c0ab82e705c6248c05d8a6e82af2c7400b8b13075a026c7638923017629bc2f48156a03717d42464ec7963a005c58983ad099e28a404d81731652126c76386c10196044c35d87211a553b1e0b98b290936005c58983ad16563b1c28e918714dd133e04d81731652005c589851f099e406c49182e701a23fec36e86bb23f6044a80dc4cf002e2c4c05d8a6f163a0b8c802c3af0d4f17a474044cf82e62ca428f8b1d099e248c05d8a6f0d4e353a267c01716260e3c0b98b290936133c8e682e914dd3f261b589848db7126c8e646bf963a133e0b98b2909362acc28f801716260ebc1f58541229a0b843ad80cb1a0e1eb459586850bea1b6a0b9c017162621bc28a8ead12461a4459586bf130a46bc58b8b1d099e0e9c6898ec7016a02f40f98ab3177628a48028b2702e62c8c1ff8e4f87e230f25ddc3cd21091afe7568923002e2c4c5dd83a70d7d2eee6538b230d222cac7278a290a4a3ab4491801716263afc57183b110de18a474e90670f3e0ba465d8a6f03fe2eec0c28e769c9f1a445958ead1246005c5898def1c9e0de41e68e2721122aca727c52b1d5a248c437904919f629bc89990588d7f29bc1748f99163904ae80d848d030a17d46d540179c9e1afc514869316560ef48fb8923163a3f2400b8dd5164621bc8ff8495092e2c5c03f91e103ba46240ac818515c63a743cf8cbb0f5a080c75b80cb0bea1234095805f0d1947fe00b8dd516461afc5148fc923fe3ac45718e5d9cba3a728ffd1f712462c7435f8a291f9202ec7668a6e9c9f1a5c5944017930a1afc51491ff0a0e141428a8b29163a147c29f875b0eba32ec3d68cbf1a9e29bc3498b2b1a720ef47278f371a7a196c559915b1e7e248c31d85f5030a2c9c17d84fb19fe005a8ffc697165247dc4918e39163a29bc3498b2b073217a44ea51f78d2e2ca48fb91fb89362c728fbc6bf14521a5c594851f0a821d6c65d8ffb101a2aca35fd1f710de3dac59491fb0eba32fc8ff8b2307863a7457187e705c214d41069049019603ac7328b1d23a2126c04d86be9ed70e8428a8e271ed607ca8ffc3c3074221bc8fec5351a1308348248d08a3f72c7479c89230936150a8fcc51b1abd47de79c8922a3e712dc0d784f4a38f006400983389ed7471c7d28f6a9d030e3c74083d6a3cf0eb45958de915653dc61c680a31ee246928efc51d236b1a9c74e5183881e44928acd14d145115a613a82d519c615a415840ed84ea02d40768eb48d6f1adc2fd46db95661b6c589827505b60f34514838f07aa126c8a691cd0196034417082e9156629bc68391551655341e3048d06a2ab14e46f851358d7a32fc863502b828e1af47ad41738a2e05ca763c2e716560ec41c78ec7165214748154ec796561f6451483a70a2a344c0f9809b017a02d47638dee8d57126435550898136125484451339d7a2c72844c7d914520b9c1dd886f1c2a1c7c39086bd0d763cac08989e101963bdc3c98b27034235345948cfb099d3b1e24f8b17092a21bc84283c316260b9c355898502b236b2355c0651c2a1aac08b44cf94de2c7407c85151d7a353c559879f0f5634043d6872514523adc2fa843716260e841e08fc11f7e0bc477e443785d2385221ac0e71db505ce1ea84af086e26140b48fff1d8e19a43188da3145205cc34c85a50eda10d46d24173895e14bc348817309ea2ca43cf81851976328a21bc17506d62b8a0b9c4af0a5e195427890150c3e330c267867102e610da78ec0231ada3c72842c52b1b26003c10550599a022aca727c65b13be393c75b504b837e2fe2802c1f9038e13640df8fe383162fe25e1d0351785336e35e8cbf1eb6336c33b4fc98a3e2ca4292869116553f1e1d88f368307062c0c1478d8c0617f42b646e39c3e1834371878d0c9101e603c806f00453ebe3c08da89f4b023c01c800e9c8f0834361c37903e91a7e2ad83090aba154467845af8ba616bc2b644e58762148472384e4833304dc1a2869f0d860662002cf5b000a3caa6f5c4ab0a36137a2d2c5271bd5003e00785a49cfb003c73e4f85801e46d2413c00f104d3d9600791828673003c19c4f4f801e3eba709c00f1c253c0600791589d2b003c89a4e7f801e3f22736c00f22a939960078fe28c5b003c3164e03801e42126d6c00f1b5926ae00789aa8cbf003c32f4753801e1d4a6fdc00f20b1377600790888c0f003c3034dd7801e3e926d8c00f1cd9364600790049adb) (ReplayFast.packedGroup 6 0x14fc3dfccfd1e550a4605187be851f052c3f5428d851a0a441478c62851b2edc1468bb88fd72f941468be08fcb038c16a47df99ca45841d0839d0ace086c006821d0432006c78687df0cde3c3c05f81191862305c6118c5f05aa2f3419282c110751f7e2b38f0f04322ecc60b828b0cde20a41928c5e8fbb087410f839f07091f0e2b38559043a086485685ed05711ee63fd80c10f721f2c73387e510a61564006801f0ad618e40bf87df10f11ee63dc80c10fd51ee63dc87dd06d621823dcc0c10ff6399c3e1836b0f7106f610d8015003e087c0de907303811fae28a8daf0fa91f7e0a791ea8b6b14548d740c1818214ac07c87ed0a921ff42da87ed0ace15842ac856b104e1fac8e787de8b6b1fec07c800d002a1ff404280c10a561fb42a484950ace15842ac801f0ad6006c41387eb102a07043ce820b01960de41d4881d1f8216d240ec5670ab217b410e821909660ae4170809b02261aec3908d2b10fd205607c87ed01821fac2b087fd0ad6159c2ac88270ff6003400a8085003e0f240138ce5074e16d60bc85b509a91ff68d787ed8a2614543f647eb8ff6003400f801b02fe1fb466781f3074e030a3efce4d0cd21692060c559001a030420291af018215648e240c190fe1fec34887f30fbe03e43f585270d221fec2b38561001a005400f801b0182030c28a83a703e605fc6d28e4d095e19a427a8d150ee6182c87f8bec8fd70dac40a47df8ff61ff468987eb0fbe029c5d747df8fbe20a41b5882c8fd721dc3f5836b10a916d633785b48ffb03e43fd800d002a007c0bc87ed0a2613548d7866f010a16d23f6c01f0ff600340bc87dd0fda21e41b588568fdb1ff45f447dd8ff61f743f647e186461f823fdcbe3179e087c78387fb10c242e438f8fa306ca1a4440f88bd10de19cc42447fb97c63c1c613881d0ff6218240ec38f101236fc34882e1174e0f5a3fdcc270e3e32fc74e87fb05d639b23fdcc27103a1fec6878842903b3c1c6138be3179e20246878691103a1f644544f0797c63964437836510c139b64048dbf8ace15641d38d8f8bda12ca613cbcf17c635a46138f0d043608640138c1b181a19bc3368c351e0e30da6b4c2e91069309e5f18697179e03e417f86911a022e9c605c2e1071e0f5c38f8cbf10cd2fb623c8dc28ee7086c10f877297c71a5c43f4bcf8faa2f3c03e87d4979f077c6d7800d003e144c28a8180978b01f48b047cd80fa07721adc3af0436087c3e183650f8e223c3e6852303fe06141ad8361079618ec7af87da97633e4c78b4867906a353c44c45cf8b9e09ca42cc3ab075a20f240ac1c7003e00540de821b043e1f0c429881510b2219c3ec85771076363c4284ba7875e0ec441247e1864a3fd23eec7e121ba1f723fec14d029e1ff25d2c1851e2d223e0d584d68ddb10e427845bf8a5e43f22cdc59b06ce0d943f2459b8fc20da44294441801a007c10f8219066e0cd431a817a804f03e42b385590436003400a821f0432006c1a084410dda187c013888f06b62f1419b833906760e7405f81d3174a2e9c042857d083217bc5d98835051a2ea413082ff17620af42cd85be978b2f14430488f978a009c03186ed0c3e110410c83bf07960f241e3918b10a6219c40a888f107620a4174810f13bd2f16376844101f2003410c801b01861efa5d5c21b043e19741ae47bf864a2e92013c6ed01f2086410d826304d2087c1a085c90f7e0bfc1e38f5906ba35a46108c47043236fc37786eb182a009c5c247bf8436087c1df866d06b91bb607c821b04322f3c1df83c71cda3f6c22087bf179e03e41bc8559001a00542b5801b010a1bb40ec8bed175e02fc0b386388ddb3f6c07c800d002a02140e3834108822f3c1e483c706f2158410f821903a606ac19a8417178a2f8c5cf8bab174a0c8c3764be3801a006c0614bc581f243fc10d821918162f146138be29fb703e45e783bf078e172417f8f0c97db003400a801b010a329c5f64e6d85fe098a613c323111d2f3e3df844101f2003400d8bcf17db02fc5d74bcf843e110407c8559001a087400a856b003639b41c286390a2e2f3c06181f0979f07ac5d747bf888203e4006821d002a087c10c801b176a306405f8fdb067240a461a87bf070a07ac5f6832310520ba442947bf8436309c1e483c721fe1efc5e750298036003400a80f908822ed405f83391fb60bfc10c8c19043a087c1e3838503d62fb41918860911f2054068883a8f7f1efc160883e9007020c8144441906a223c220821d043e200c1c2428ba10a305c1458c30a10b0a441478c0c9007028c05388030fd60e941d0885506d621da220c09b01f2086c006801504320efc1e483c721fe0bfc1318f0d1aae1104042488f911e028c404488fa10a026c7688eb1014e2154314888ea1130de41ad508581363ac42ac856b1da218e42b3821918320a442f78c5e9fb70efc1d08ce49f9301dc11482629f33029c05289be9f1b015c02f8de29e3b474c48146db8022001c06045699f1a34848064313875a0b8c89d42db875e0b9c7ed8ffa82e70f346c94157875e0e343d887b50f6e1af436f872503d2196c07e83d6802f005c589817316520b6c49181570ad22b8c36d8a290a3e14fc3b387250eba32fc1898ab3221635442ef82e3112629ba36dc17305b6248c00b91370d3115a616d892302ae15a44c2807d1da2)))) (q (q (q (ReplayFast.packedGroup 6 0x36422b3c00d1ad915860068d668ab3003451344b3801a1932146c00d177d0a2e0068650843f003465e421d801a309210dc00d17e908660068bc083e300345dc40bf801a33ea057c00d14b500be006856c80470034011402d8ae618ac3bb8596804f07bc0f88379003f1414105401b8712213a00ac5df1d01003600680151b7e006c00f887e803700546df828c801b005400684b305190036404887f001a0e3400a821900360f5c38f90f9002a007a00dc015015e0a0c00f400d84360054013800d075620540168d690f8d003600a828d043a003400d882d100221ac1da83b710322214017821f0fc602fc7e6421d90b22092013c015051a009c413821c843f005414685670ab2003410c801b005e1ef43f180bf0bde0a2c5d4421d802a08741d88ba710561f943ed421d802a1f2c44283bd077620643f2883e84370ea400a8809050615842ac856b043e08640578c0d1e9e1f8443041bd815a3fa47814015802a0bf400a82f9002a06f43e7821b043a21fa3e7cead0d31087600a821d0ff2302a10ec5670ac2340489b86990c161fca0dec015043a03943ea87cf037a201636086988fab0be400a421d802a0be400a88050f9e06f434c821b04391f3e00a82e10faa0bcc3e74805802a0b8429c86990436226443f87f9101244ec41a421b81ce086a3fcc3ad075e204a3eac82d100202b443b47cf907e20b443b82710732366a10ec5670ac215642b5887b105e225442383131009086e10d821d079e413a3e1c51f05b50ca63d68cbb0a4a33c40ff40c1874637ca00ac7d505c20ca445b87c310fe06f443f800d002a006c0608691117a0ce430f917686530ca443f87c38f860e843fc47c3913220248be8835073e1f0a194c7d505c20ca41ea8539103a0fac40f8d0105fe1f3c429481d903a1f52194c3d50a72159c2b0855907520eac1d6886f1092009c68f87cf06511fee0c290748f9f0e9c34c87fb0f9e339268accbb0f5a3c5c678ce851ebd33be115902c98bf18b462f4cc3895e14b420991d698c7091488d4c5f8a2e2fd46614c3781de03a40118e0321851a7602380890d390136026820a85b311f416c471b8bd21c6a361c209040e14143614c338016001c0e0483d907a394a613c38d1a91305e2978c169847197485d435586fe0d5260bc1ab21e521e61e3887897db147c6aa4be38a6247ca5e7c00b238d2f362898e4c978b149484649e1802e27821bac39b218d0b1e16582c686e30dc41ba4bbf878e33c25dcc2f3177d2ede140900a97570f1c6ee499d8a5a36c2021d15d008522a61d28f6490f30bcc74f465f8796197a436c581214d216e1cc8f7e8e17392438542358b0208d23eec3af07d9088e1bc8f3a815f088c3ee839f05c202ba259c21d04320e7c158809b0966177c63f88088fbb1f74111887f10b6212417387d490b70b8410c821d10b602bc1d1886c8fbf029463f47dd8fbe21fc3ee82228fbf1f7c1114867879e0e123efc86710121f7c436c86106ca06f445b832910dd219e1708dbe90b70e9c7c0422385c20a3411148578cb60b1475b4223803e20b2057c5670ab2363a015c02b015e088a42ac417091903fe1c683af0a3e12241eb80ff13391f761e087dc90a722647e8880890a30e34804484f87624642421c3930ca520ee2078fae90570ec41d6884e904b21ac1d9883e8f9f0f643e783cb0d311f3e17083d905f21f3c43f881f0faa20741f547cf90f621b43e782d106ca216a40ec49b11311fe610e821f1c490d6e31386230a9d0ca6430836b10562184404821b06520d6c447883b0ff10d6e1e58baa8653086c10f83290cae2072194c82b101221841c68ba7233e436442187f9104a0ca41eb90b905c21b643ae82010a822f14082835a86530e3410c871f0d7a32fc1948c1490872184404882b10774364677863b043642e41b086d9030a328c40f482b90c2202441583c9104e20ec31d836b0ff24364677483d8d7a47e241dc21b043e0d72413c657104d20ae10d821f1e691ff630f87fc8fff0e341eb87ff20cd20a61c686d9197643e438e82e107ad1f7e1d187de837b1a440de47ff8c3e1c7c815833a837b22f40de88088fe703943dcc4a30ec906f61ea87b904321f7c1d187f30c3e0cec0a38f5b0d7a1c7c0de8e148fe70f543dc87df074606f48bb47df843e08643b9c33723820cd22cdc1472161110632e8da8837b0b8400f402d801a006c05f87ff0f8e3f34415401f851a007c5e287e31859007e4148441003e0a342cd401f851a007c00681790ace158410d821906823c34337866d0ee60d8441387df0c1606f45f28c3309b2303461a8c37005a167437144419052086c2208f0d06f219b4697886f06d21fca414c00d002a006c4148f0d0cde0ce2414c86106d61fca40ac3ab075a20543f2883c904f086c10f881d87960d7240bc65b21263ada40ac3af0756205a3fec147236d1f9610d821d079a1f923fdc3d119c91f8e43f8d690fa9166e2cd885110d60dac3f147df909220d4171887e851b087c10c828d06f21f7c19b866f1e191fb628f8ffa8fbf20d43ef88608f4309c43d047df851a0efc437828d078221241818399075209c4388879f10cd0a463698e3e851f14fc67e91a4851b20d41ee91610fbe0e741d0800d003e0864786866f10c22024146807d02f20a3c3f9428d9012003410c801b017e1f54148828c8fd7) (ReplayFast.packedGroup 6 0x250451f8b45071e1f0c56c4ba7871e1f0a07fc7f701fe2bce07e810b229926ae5b58693135628fc4068a2714b72dbc85e89fc944f2a544f9c9fd22fa2d6a4e8cced0eb926ae4a08693147e2dbc4d5875b1976277c56c49ab9c462d6a4ceca9513232b6475e8b5a8e070ef44ef80d104e2395c31d8702917f0f340b9820b0336156241fc5151c4e07cc01c83c9107e023c6c9401fa08e334c75881670a0e02d432f801f06fe05143a947738746089c1848772917b089c87c48b9909e17d40f648b785c63542457c3bd19761eb4840871091530c247358870914b1ed406586df0cb5226e18486728efb1b2c3cf88411e291a8e0168525077a0e241eb871d0f5a1a14341859d20ce3a0431186270ef90d6e016839307ae1c7c35e90671d023cac7ad85cd01121a8c1ad488b85da384235acf7b20590c367e7917e84670e9c113902d04ea08cc670816706760cd41bf830b061a162456386e51a09035e06b86b504e522061bc8e2c90e31b643d88f5f1e2e18ec0c2904286af1a341ab48698d961d6c3cf8f2b203a15023fec7fd005d218e04d81470c3e177c7d8484b8c6a47a2327c6590c9e00ba418c27b0eed2086257910e9037197482148118c3e3a22405c7890f191ff625a88308feb0eb445e47e582b2181a107c531043e083a3ebc4970a810ca6194871c8f9346ec2a047c59dd23dca3e0c4152249041628f838f075e15041eb810504011eee0a38ca08447088c6534503811e075c7c380310045137e0b389c51d621a340d4806903ad0f8e34186850c7617d426f402d805a140c28e83e28e6f06145e244818cc6404c24084fa8867411c2b0402d917e00b43498880805b00b43dd88b90e6e10cc41047bb913600b445c87370936150c3ae8767197e1c947d18821109637a445b47af82ce076239dc4b7035e057c3d747378a3e0f8a361c19d034e1a3206fc6c301b3037c06c80228e6b0f0c2b54731879a1564103432984860ca21f2c0df1de50f8e1f283e31bfd086e10d8dc88dc30e841e187e48a9b14d40728de08a0722e4016c697005a2202236c6c1090e458a219d1370fad0f8665f86bd1eb61ff46f643df8a4e36da0e4c21f0f3900b644d869110c612ec0e4881b005a206c43188bf0a260f847688d0f01360f7c236881108661c6a236c3df07ca0f8c29287350e7611b4219c4951ab50f860e4880b1cce0ec41f283e30f76149437087150e26140c0c287b50f521c8c36c86d51d6e3d7c6f68e150cb63ed4652863b069a0b143e483270f8238643e2402d8a9a0f7c1f283e107c6222c45f88210fea0ec4292838f0dc21c5439b87b50f521cc40e6836b1ebe19dc0168432906f3bdc0d284af1a85206e2958863039217c4438888b10d2202c680884b1d7a20dc687881b0fe9218e43188a48ff30e9c68980b503e602f43fc487189461f5a431c1c907be21c44318bad187921c61ef83e51d3a130631484c0903703e41ef83e100ca2e1461e8871188d1eee40d87bb10d31264434489987fe0ff4003918e90e300dc02a808489cb05643a941c98392139489b88988393072441044e58392208445f88991d8e06140729139094a22a41f283e10fe61d5c2fa840f10e222bc32284e49133127c44c49798a2a0e9c68988ab900207ca44cc7d7113222ac4bc88a907620724410889b1ee202947e88c7f114a20dc17082e70bbe437442588631e66335a4bcc691117d22ce18490229157144c0e48d711041221e1848eb890eb1af482b486987be0f8c71d8fb48dc30f941f185030dc207fa407c12b0196080472b86df0c761ed4843849f09bf103c6e3903c83931a5c26f86910392149429188b30b6a203c207888710d222ac0a683691fea21d430f865d1fa521a645985a506d2197443a41c989be1a4444c83e507c60e6c38b87130d961e7c36c8f5b1ca619dc6a9861f0392072c78b81ff075e221a0e4c14703923c5c43491e910e907261ef83e1039230f462384391709253632a8da8917b0b9c7e848b79a9e20da454c697110122668d785151015137e26f83e1115e103c623412b881e04aa26fc7f50a460f941f083e30e6e1aa426f8185112b020c0ee4885861241e41458e1c85af0f1c12182d7070619ca43fccbb0f5a215a43dce2310ef33f4421400d9986145c006486f998614b428b84af09e2003620a8d8308aa115c006486b878e3b1227ece9d1d4e1ea427e91c890c30d345fc485980b61d62429c1590d19212601c90e702f5211e1758e28907f14ac3bb820a906b170c1138cb3046a394413c862f005d20be1df82f11eb23b2412183830c76438416b482d8a3a147c51d482b86e60a2414388279fba07a2412c2e71a95207e011817902fe02d4895481d86fe339a40cc819103a25340aa8990903b052c0a789f2903327444bc814d15e520562e990a28247048c018804f1ade02fc41c400d801a317a409c00d186d202600691fc900300347d24079801a01e22d7c00d0b5d1e36006878c8ff300345dd469f801a1a7a3f2c00d1a111f8e0068f6a8f0b00343c2468d801a1a32007c00d001d1f860068e7c8fb700347c247d5801a22a23e7c00d1c251f2e0068f008f8f003474a47bd801a3992316c00d0c591dde0068e028ea700346d6465f801a26aa328c00d0cbd193600687528c0f00346fd45ef801a2eaa2cbc00d0c0d15ce0068dd68adb00344ce456b801a)) (q (ReplayFast.packedGroup 6 0x44922e2cd2d0066111a2e0c5c10b8a00ba701c4130cb213da27ec14f09f937ee05e821e9bc33a745a04ddd893a45926ebc509013136fe13a82eb1b3536c66e3844721c536b613c82b89b370e9c8124d919a1a44926c7c1ab1c311406175822700da14026b3c40f23c904163cf87a90f5632ec39e872502092ee632e81ab1d9120961c48824801b12bc006912495d306a45dc46ab816a1aaa452c12b114a0f8a456c3a70a0e12dc65781f3017a05fa21dc055087510be1f8842e8c0f2cd474e8ae8886714c439d84330c0e22b41c090490b7534d64c68d0986ce005a683c2e71431335e0d48e76997b105427b4bb9833e008a5b9c19f02b2076256bd04715ad2d262dd838495e7008c03c8ec095af059c4e28eb1144f02d401181a903b1267615882b50b0238d24c8c73b208e181c2b081b5043e16ec5dd48ad9776087a219c73b0865016e6b68ef7034a13dc5f18da300b6141c011808f195d1f960d287e520211a961d38ad68a9f1a942a746ad8a3e1ab43f64885869a117a087c7ed01a2043a413c24321dd1fde1f8853d23ea11c23cec38d104d1aae05e80228c87050425c4245844e0c247cb877112e240bc13b815f004508ce3ce89410466091434b899d152909161198697048915660ab8f5e848b1564119879d0d56250468082bd168a22b451f824513fa1a445b790ed02ae2c9c7af8eb7139218fc321910b202a17342bc877e848b0b8468780bf048a01b413581dd0b9234d402f84bd16a115664a088850f3908ce5b5823312821e742ac87f7144e0b841e087e71321289e4a0879d0ab234043fbcad905ca2a522accb6b0ab208cc3ce89410fee26464fe8a3f1a12147c1de8b731e56042c07e91808fef0e7c17090d08ab32dac355823319e21cd469c8941144e28fc28f85410eb632ec7fd8ad884671e744c8823312822d145b589fd147e2bcc3fb423383c226443ce82e10d562504442899d152a2d1451f855916de08cc8768b01159b0d944f0455981da07846838fa109da03cc4f086690cda436c1b283391601143682b8cfd1c4501361e68275074e35b402687310ab2197c286820c809b066c0ac804c933b0ba45a2499192821e74680888595b20b9c5a2484f872607a23e1c78d17711e763e186970f861e743488b45057a34045b788ad16b6339c51f48458a2a35b41d380bf03e60044272479d8f3a32f45a2479d909e1f0c3558941133a25045a289910e421aec3ce8a3f16de1f644228ce715991e7628a8caf013602fc6b881a1092a2d243ce484f8d221f0e5b587c3110a359c4a047c39a022dac4428941071e1f0c442894119ae22144a08d8f071e289c4274d8f910a1aac6c78cbd997a27f26c7c3d10ad635b61d391269ad31a743cd47c395b21f0c51f4d67871e289c8e68a3e9aab0f0c2b5816519f701dc0ef4ceb85ee1f9a65bcceb1d39051605a85070ea6197c0a2488599f62d144428b6a94b71c243a749f38d421d3a442c80d128222145138d010d26467c2a0875d0d7a27cc4fe488587820e7c17690d10fce1a4c52d8a3e84e71a8413946d78fda1b5c74e429f8d7a32da0d1c3a30612068c1e48ef91fae1f2c442429b85360a7c1c24d438cda171c3c68fa89a5714147df4d1fa0a2415a67dc94116d62d1456c8b5b19f628fc3f68cbb0eb6388c684c69316dd33ee4a08b6b09362b6475e8a9519f627f4052905718be1af4065875d0d82388c5b74cfb87861aac2b58cf182ca02f48e846ab8d56267a673c525075e0e3c740906707ae17942f0871d0f5a3a8c75b8c378b3a18343bf478b814a317a355cc370d561e2a3fcc5cd0b3a18342f2877f8bf61dfc39f478b99ae25023a6c5790c5718ac3c5874c8d5730dc3fc88b90d561a445b78a3f06d243b45934a4187620ebc52047f99a021aaa3bdc5150ff11a763bd873e805b00b434e4005805a0012109c02d0425000e01680028e7f00b439f474f805a1d3a2a7c02d0a9d1d36016874c8d3700b434d46a1805a1a82672c2770eed1aae61b894111721aac66bcb5b1f7a2a52355c6ab197b25045ad87f515b132ce1b489e08d57250434889fd0a2a0e9c0fa809b235e2d6c56c8b6f16a20b9c35546b98d72044242dc2e504e2216a654c14d2365317e6548f2a986f2d1434b88b8984b0bdc44e4c0b9c4235143b64bc1874a20fa45cc8b916d526ae1d3880893233e8c70a8ada917325045138991117225047de8b5a917326444d58bc101ea0f341c78c0b152a2dbc13a88b90d89302e6f48a94909f2b645b782e7109d2fd61b58b009783250456c91ab1f4526464c88b449777115c82d4bb98cd23ea2581d0b90eb907067fb8cd9038126465b589911a0226aa4f9cee120ae2a224c8c6931356267c1e18941132227cc1cf8bbb144e2f044ff8b0323de2ee25e0c51d0a821d7435e8b011ca627f24f9c94113220f0c54a89f307422eee5b78a270a3a1504580875d197e3a744048b648c270eec882431f805a1eb417283bb04e21c4434286830526085c30985f9063e3e9a4c8c991144f126c5ad49918786289c3f3899105ee2a52513c9fd144e2ee43ae86bd197e218e7958f5b1bda218c78a4bb98a8214745b74bab822e0b1408849ab96d626ac5d58bbb1772267c7d08bbf86d22c9a5ddc9ab0d312ee64d58b448ed700b41cc875b0eba1eb465f8eb71ebe469c33c860d0b3a15e42f1876a9757) (ReplayFast.packedGroup 6 0x1a82379cc2d1842311c3798c568b0f16042c3452f8a5e404a67ec2270ee2338267dc52d2026198c8264b49895e2e045a4808497d709dc04c4b81806e00cc2684b4980a201547374a3d9afa13ca332c52d12ea1234245878109f6120433280bc92eb103c6f1479990da374a327c52d041606bc2b0460b8b1230a2241c5070a0a475a219c4430892081e01b919c827b266c4be90dd129d024e78a867900f70e544eb400d808a34e4006407183862e12006ce85008a003417b85c9010633ea006c04505ee3a14006839f01263a84022820700f601c41cf82f7147a0bdc2e4897504ca08ac11380cb073e14b42078f6f2306380c737864f0a0e12dc09e8b8104f2120c3c283a91ad6367c5f5895d092a3a52103c39f05ee28f42e4826b00b23a844ba40939d0a01140068cfd00f60e7c17b8ea10b92024c3cc8d7302f315446fb4093808a0034742840f0a5a442429c8cfd00f601c41cf82f71d421a4c113820708660f7424a83810752135c86a8093003241b40bc81bb0bea367c3054207873e0f0c10381af062a2d2267ec5c905ee33ee135844784da14b420784470b2612bc7378d7d1b5133e601c9110947b0f7475083c3147912fe5f48c59097e30f21f3c3e7188d30be1c18277215530a671b82b497cf17547b94ad7844e28365928ce092eb33fc6bf84f692bf40d45be495590da37da305c49112be1ab44ba45d988ea1442219c40f0a5a10ca26bc58d141a0ada219c83b12aa12343c08659017b1764305404b985a3084623804b1795003629c8045001a135c5f3839f07ba0dfc1c08ea111161a4c823843315ae089c73880bd0cd22eea5f3c39f1cc12eee6c2805719792556283840f230636a46f1865d1479163615b858d0561135e17b8044801b011469c800c8373092c0dc84d68daf43c41c2400d808a1b5c1cf8d750a2e33e4355800d10de0174028866d05ee09aa456c0230d56026240fc27717751b5e022839f0dae0bdc75046d78a5a01141cf86d719e22dcc742840f15e6442405a827717760c540fa91d10a0e460c6d4838503a619b479683d904d51b5e36b8a3b103e2b4c4aa88ad0a3e15043ad8cbb0a5a01141cf853905ee0f741c083a91b363a540ff80cb030a13cc20a840f094e021408040bd8a5a02f41598cff10da283640a85ec92ab283427e8954970312d48788fd7005d28ee24d8ace8c33193c30c8fd68daf207c51d849b146e2d5c36b8afa94770114349881f0d5a28ec5c085931ace3a125c0c04516e633c41cf82f719d60e0415880b50d562ba473b4a3b970228dc51d8e230eba434c51045ab99fe19b42d5906909ed02f613282630cda17242e184a7206a02f404284151b8902f605e8db31b5a1f125c0c82d0a821d6c65d87ed1471207e02283c30a62082c69691d1073e41247b481af103e1b841068efb0a720bdc019839f16fa129c23e8e1296132b043f68a2e82f747243da41758a7e33f47ae4161961a2c2c1f88b0881f705ac67d40458a72152c74280fb008a19546b24045808a12bc0ba40459d0a14e434c804520a605841848a170c9905866d484b71ede14b45c0804520a605846d9817b17cd2e065c08e8480870ff42c7804297d7103c7e24be78746089c7e583350f1a454a5f0c2270ffd2e1e17389ca970301144599053170235925c1c49b13ed2e0620786550d820f447678f6f17c63bd41fd487385ce21ca5bfc5c722012dee28e8e5a96ef126c3564a3b9476288c27e895e91b73114627841d084a30ec01b8b828f2b0fe4223470d806e1e1a022c045095e14e4742894d0d3110ae386842b083a2e1a215cc4908562e02386cc39187e10945bf4591806e36ea2a5c6550d31011629c8699008a3a1432a80fa828330a42058c2e81f7020c6b385c903be133433840458a721a640b080451d0a103c20c866318b614b480985fd068219f40be84d92212152c2e0878d0f1e1e54375872b01f62fac6ae8be681f719c42c88c530e1a3052022ce85081e10640b0817d0a7214b414186551d9e3dbc6d48dc7221205041fd86c1107641b40dd84950bfa1e3402885c10ade36c407d859311962f845f3804516ed0fee51e8fa90ac211fc2fe878d07f6170422140fb8caa3dbc6d48141030a103c29691091b8e3b3c0be85390d8241b40dd85fd0f1a1b6c02885c11b62164c2c788db14422dec07d8bca91b745bc22f80d11565232e79088db1196052c48b40fb81f62eba762c4a718993b0657491829d3f11242228e3b8b0a3492433c27510cd22ae1d380230d5605940fb42cb859630820bacda91d0905866b283a71156145c7b185bf02c205a457480b503ed05862df86550a5e12bc278805f0a2e05d47b183a71c6a058440f4e35874e07ca455cd650caa22ac7698e3509ee385c20a8e3a9d2b147c8a54e359aca19544558ed303521aac7428e351b513a1629c8e949157359429c8e8511563a5625391bb189922ae32a83a71b52141c65788ad115614bc20791090caa371c29c906d0bfa1e342e08ff09d0b359432a852f09ee385c27a8415096e38ea709d1090b8a0c5470944818a5e120273ec2e712e539b61348593088d39960dc81b10045394624d8b3a9c9b0ec47ab875a9c771aac6574e178a0e385a71ac507195d389625791249c273f5c2e04dfb9fae17b26d6c60b054236b22c1c3b10776160a696c0b51bf5120e2b084b70906))) (q (q (ReplayFast.packedGroup 6 0xbec6b98d7c98af150c3ae8cbf18ae253c04b8d7c98af07e42a1875d237235cc04b89e0826f150c3ae8cbf0eb632ec09b81e115ca0d3e1a7801705f6407c6be4ae5934a46e44f0434f8a861d6c43f8c2c826f04dc4d289e323722b9209bc3b91d2a376402385430eba32fc35e8fb31a7a315c2fc8217069e04dc04f89e09b0b011432e8efb1b0a222417e8e2e9113257451084fd111228e443789ac9b0b011417e8045077e19746ec818506be0dec7504d7f80c2086474982b10452008a62bc5430eb634f4164871100f70e6c03d4a1b93c632fc35e8d4f012e351c8dc896c93c7278c8dc8950935f286c4d74bcb80d604c2165cbcb0596315a305c2270432224c3058ad69afb353c4b542c3985a30841618c569aeb0bf465a4d738a861d7435e8a1b2372355e4f08f0314dd351e4f18f0314e12b964448ae49a87125c5aa4a3d947a13c24d7ca0b1e0626ba3fdc7ad197614b47718f171ebe143c3fd4c7991ba3c0c4814c1f8936251a5e4c1130196419250dc51d0a821d7435e895594123c0c4d648ad8942313239dcf9911be02b448246bf956a46e450d44e5a3722aca219c49b11990fd61f186bf0f69011629c86990e760fd4022843309ca0dac57d8a3706d2456c4aa8b1c89cb0fd44cb44198b7622b2122c3a704890d5e00583568247048c6da432f82ca1392086c41901f20432080cdb902010cae197832a8903143c2404827878e209a575c3a31d352a8e0068232908f09d44234a9f878e3e2234fc3c70d3d29261cd91348c2f0e2c30b4a1386d22c72219c3ad075e284a1fac3f50e7610cc52484971326257c5188ac9071e2a7c00e8b54953f125c1b48b1706d6456c4aa8af4949310cc1fa84970e76264c8dd80e51a3227ce1b48b1693830eb41d883af1435257e1d683af143120ee3d886d91ebe3adc78b865b0f0318ec2fa818501961f1239dcb3b07ea10cc343c497166510ce1fa84951aca14b420791090caa25346e384af207a17f42e084331fa50b061de82c08ccb052c8d944fb8736476c3ae42c1881e14b465d87ad040207fc06581851f3a1e042fa868709f502a67828d3d01960b0204fcded0c1a3cac78a80a9013e17842f289f28c334054113830907464152307c65d0c3113fe2ef889287eb13fc6b243f387ea0fcc4f94571881e128433244ff9076257c28f83af09fe15043ad875d197632fc0ff818512e63d2c1b583eb071e442c33b82e10bbe187c2b88aab1e8e2a8a2b8c36b1d9a15c47a38aa68ae315c47978a488adf2a2c7978afa89ff20ec4af860f0a3e15043b383af06d61d6c65d8f4b03fe061432a914d09fe0f2c1f5838f057e1c64180835e89ff15043b387250eba1cec27f856f13c1183e26c83af0a3e15043ad8cbb03fe1d9c3ae8cbf229a03541f5838f0cee0afc38c860f063606624afc045146e011450c883b008a257a2d7c3ad0b5d257e1d6895d12be16bc504495f92be150c6a38d5092bf0b841c785430eba32fc885867706d6177c30f8f2f144120ee41d8ac092ab06147a3483b808a20ec51783b90a3e15043ad8cbb03fe06142df8f47120f147c479c5410eba32fc436cde115dd20ee436883a91b7353c531486d8a3e15043ad8cbb131a354c589483b808a28ba402c4a11f3918ce47989090c6624423cccf1d1d011cee45b86f386d229ba27fc36915c511be7668d4f0bd213fc2374045808a1a9e89b8d6482830504497465985c625aa148c2710521011677d80448c67147476645af85c61a9a2b8c36b06d22a7a2b7c3a3075a0e346a584f385c2025a236c9c306ca270222cc14d15d5087e566897c81bf086467040bd817a196441d40b18a621cec06f80b70162036410f820881bf14c439d817101be087c06c840a85230e5c181829082e30e940b881ee88332b041728a7a881708341c08dd71c8d0fee8298633005d06ee22c919282832b0c53e8ebd1679043635882e914a104066c585ae808b14b4236810122121064022800d09b214e434c8655129a3dbc25b83fb0d8234340dd8d590bfa1e3484e85c10ade04347888140820311b40228101001a14e425391bb0ae21e6400685530a721a6407582a3043e14b426c840b2212350a080c6f308da0114296800d0a72129c8dd85710f02040484f84f28de714e4402446d8de611f42078045001a14e48dd86990ae211b43cccfe712bd1bce2078539094e011420a840f001a46ec2b881012072355a357c26504d600d404245718aa63c4478e8c788817313c6288c4511b6102a022c2ff001b011469c800c809733fc0259124888f1d7404bccbf012d0d0e278847d18990b062fa8f9c853f00dc69240979cea0a7a025ccff22e9003602282f7073e3a842b8804505ee0e7c025800d00b20d0c4aa8d16801b15c4025804505ee35d4027800d0832103c04b847f0de5025e207852d012d003602282f7009615c4357804f1b0a33841cf834310da46ec022839f0686448c065800d0bda158c18a8fd707523a54477409785ee0e7c1a18799012d012e223804b19fe3814741852d1b85012e1608419008a0bdc207804a858315c402282f7001a14e425391bb179230ac60f82c1120e0d246b94447808a0bdc7428d750b56111a6bac04505ee432474240bd881e14b47ce89750f0202f26b9c8e308be241a2b8cce90089102e2b8840a9ad716ec158433d8b120cf26aec0cf019a) (ReplayFast.packedGroup 6 0x1afa3fdd19f148e14fc3ae86bd0bde2b8450182f51ca638bc5834733808a467c399862b145e18ac29f875b0f5a390c514853f0eba1af431587fa900b0bd475047fb935a255472982fb1c5e2882399cb45233e1ccc51f878f964e354c65d878113f91cce8cf8a3f0e660bec3b5c9fd22fa2a52399c3bf13fa1e04750837b1c59191e2fa8de48413082479381288c570ef482c46118c8218aa27dc4fb1e8917be1dc9058846f0ec40dc838f139222bc4158f1483731c743be905c808b011476783f51ac906c632e83c7074a1a7c18490531c3206e4323802f036217bc83c823700460cdc13d832a87eb00844cb80451a020fd4349802116c50fd61fa804500420af428e800d146e225c545876b0a7d12b649b8ee115150fd601083f5004228dc28e804505ea008466f83c1197643946a983831c5a2c72010c0451a020082095c8d31ca623d2010c12b004225721aaccc30c5905460a38eaa82570084095843306a904ae010812b0c220544256812a8c23011424b8805132512b674c8044888342fc4b2412b82563592217d10b131904ae010812b086600840958355801a054628f85410eba32fc6be412b934a04ac3ad80450eba32fc1aa414982a20524016435587820bd487282751af904ae28f80450a82125424b899301ce04aa1a1c49b1d99061e2f48a08804300847678044804311040108187093623ba0c3c021088200340c38a0b068623c20c3c441001a14742a080a98eba32fc38540218882008424a849b128e02a48dd40218a3e110400680450a821d6c3ae8cbb197e061c1aa8d4f0a3e354c538802114f90d56022851f0a821d7465f8d4f001a147c2a083c10eb632ec6a98a710cba0bc41aa42c18eba32fc48241878882011429c8d470d32147c2a0875d197e353c28f85410eb632ec32d87ad1d6e3d7c2ce85f501963c5c0c3853918ae354c3b08733001a13643fd906d0582101c22687170c2219243c784ad085e3b0c5324d478a3e15043ad85390882315c00685531e3a31426a1cecd1539315e26b84a686ab090c764835d030a47641aa48e198ae3c5a46bc3c71ac5234646880ad11c1174e46b80a7136900866518185004116361d3827501760bbc671858d0bda174c8754c57830a3b224d3cd4f134d2f266a789b48883011476784411ac921a61bc8cec900b18244024441808a2034220480581ce20123e7c75b0eba32ec35e8d531a8d110602282f5088226b4349851f0f9e21a465d8d5313c242fc50148698f3e353c4de47cf8d260f0413a8a030a3e439466f444185ea45f42208a0905ea110434987cf073e0bd46768d5e88830e6c8be86930782147c2208a9d0f02439413783831c5a29ba3c0c39b10d1110628f81750d260e7c67690bd0db21d745b48d530a8212bc59584411a851b4e24d890e8cc306148d944fd8da63b8218fc6130db102c61388e40808b02c456780b1132e02c4022831f07eb1a4c5b1431f863e0fd405880450a3a14b40068fb30a7e18ec3ae893710de32fc8cd8a8b16ae469c51b84fd0c3e0f0c8328afb20e2193a18fc3f5016201143498b63001a24dc54589f7073214747708feb0cc2028c0ba86cb0da215e42f186fb063d0fd605883f5159d18ce17d8ea087eb011434983f501622d8a1fac0451e7202c451b80b1132e011405883f5092a0eec69e8f3722921e046ec43f5877614742488d3b0a823a54164863b0eb61cf465d901f1e2e2c740c283bf208638b457d8301072a0dda058c0b109360fd414186331e3a22962a98c548c670fd40588497008a2294564840f1a9e3ce43cf8a190ff618ca452c3f5016201145e48f39092e12546a7879f19761a4c5aa88a5148d2f261fa80b1092e125402283bb1e7214746a7879f197e1eb441d83e31461229628f83b9040207fc065818521290fd6058849b07ea003448143f58162125c24a804507ea2b2479c8a19015218ce3498ae081530ef405443f58162125c24a80450d260fd45aa8f39017a291c065914887eb02c40228f390776147424b84950c660fd451846338776147424b84951076477431988a5150a0bec05d8edd229118ce05489f488df061481f40b1979202c41a1c0a708dd02c61a180b1001a0114349863297930d0c058800d14a10d0e058804506862f2475e8693001a2a725e4c3430d26251a1a1c00d0a3a0eec2a08d3b0eba18ec65f8a1b0d5a1c2c2988bc90a1a26f41d090651f7e141c1a14bc98a821d8435d82e5014e2f2250dcd4f1205278e6c481ee935f3b3447b49059a9e2412456c0a722e122262a9855e8f9f1474523470b9a9e2822272caa71ca6272a058c8ad0161135e20787fa869f128484a40b1869e01140588f3914310d3e02280b10d262b8428f85410eb602c41a784e5131625ba1a7c51f0a821d6c02283bf1c5a0dec09bc2fd1d4102c6022834f026e150c34984d701621c2c7248a311c9e28e226bc75d0d7a135c17d8f39135d135e65a839d06fe0f0c73589ac869f04dc0228693069e3ce4523434f9f6618ec79c8888826f36142a1875d197e011434983b91d2a032c09b89e3069e353c26b82fb14e246e44b544d7873a37640c287e70702135c8dc896d0176338226bca710a5a02ec823881f0252135c02a87ce869f150c3ae8cbf0eb632ec1a749e3873a150c3ae86bd18ae278c7818a1b05f62a7262bc39d03f2150c3ae8cbf18ae)) (q (ReplayFast.packedGroup 6 0x91605480450d7e0914391873d1e8a139689b8232848b02a40e0812b0d7e37a489b81e119661394122836b154d13960f08cb309ca354235fc12b03c2070405480450d7e146c29f875b0ece32ec39291970ed61e3c3cbcfa119651e3e50c8fa311dd1afe1b5823306d21afa3b5c51b0a7e1d6c65d919703c20dac659806b14411afe0f089e100d62c022c6c5af15b114f60868f1089cb0b9c1b58245123104ae09581c10152011429e858d0a3614fc3ad875d0ece32ec65f8725232e269c1b48bc90cae3ea430484e5116e26f22c6c7b3138e0da47d089dc8a7b04ac0e080a9008a1dac7a2875d0d7a32fc7818ca51622051c2c683691aae2a4432b86350f123f2c32644e59a9e26c2095c0a903821e3c28d853f0eb61d7465d8cbf232e40541b4861f02560e8c272853d1bd214dc559453d8a7a2862272c53f0eba1d9c39286bf1aa104ae28d853f0eba32fc80a861f0ece1c941b4875b1976465c3a086bd135637a42728d5106d60b844eb8ae321f204ac32b822b15fe202c7d4478f808a02a40e082331d321e3c56c823301ca1e5c5fa89af0e3e1af465f910b0bbe27f48bf809b112526be1d182331aa22efc17081b3035a182a3c7cbf5074614cc3c783cb06123d1c7d6865700ba285c3478d8d0f1a18bc744453d8d7a26b47da8ced05de23ba29bc0c1044e2c920f2c6351e15070602281c101f226bc11981e513c511fe82b89bc83cb02a40e08a0b135e03e4551851b093614f43ad874508fe01140f28b0918ae30bc1d38de91fbe14dc1e88017031a089c5fe8ab51866405c824802297fb435c1a58bfc98af3ea431d8c2f802e063462b4b099a122bba0f2c47f01f22a8c28d849b0a7a1d7435e853707a2079436082a320920e8c0758c331cfe003c113877088ff195c7d4849b0d8211fc6264ab584ee03041404a0b838226bc02280a901f21ccc517818b14163e848254a0b8936146c29e875b19762c224f1c51b0a7e1d7465f89bb9a9e29ea0e0c1c1015201144d789bb13c6146c29f875d197e44dc8a249e3a26e25024ddca0b0a3614fc3ae8cbf038226bc05489bb1f42236c6a791b9140923c620384e2846308c42b9458d9ca6223478a41c18b1a23c44d7892d015201144f182a305f20f4455a827501c6070255ac3a31fbe089c813826293c702a40228e9913762d123c7c78f147d23c62c680a9008a26bc4788b4513c624741b3891293c7278c74c89ba93c702ec1d382a3228230cc4f148f1968a146c29f875d0d7a07923c7c51f0f1d16362c68cd911e1163605488f1156a1a4c2c6892c91e302a402289af11e224b489b80a891e326ec4784ae585f61f9a55aca0b0a3614fc3ae86bd135e0792505c0a9008a23c24ddca2f0bde2b024d7c693015107965778e5313d904ae25581e5029a04aa4d5c9ad1ca62882478c6931689234e53888b7156921d61c5838914c1204e1848227066a41f4738406b81760be41138ce10ee209dc3de806b048e3a4235fc2e10d7d201631d8a9f14a11efe45b8a948f6716bc4dd476187aa1a6239dcce51c011afe65f838f202a400c33c40a981521aa61ea8d6488c336fc409884685830f244d540a98152359215bc3a3113d02a63548045015208cc28d82b70582126c6a142c1856e0114119851b058214fa15bc2b708c213861e18cea88c330940f08ae5148d0ade022894709360adc39d846113fe26fc28d8ecc88c308cc3df8f44856f251c551849b0a3614f43ae86bd20ae280a095c461098502a635480a9025502be32284e08153011405782b70152340411983c30936147429f875b0f5a390c1d08ecd0d7e29447d980170c7614d41848e0120ca3f0c07587768d7f126c28e8ecd14be20244488a9081530adc02282330a3a02a215bc0450466147429f875b0f5a390c6128016815f011428e853f0eba32fc50d82330a3a14fc3ad87ad1c8618ac00b88ef0a6a34041df90650dc2082c075893d015e2244823891882571aa415b851d0a7e1d7465f812b093647746a788d282571aa4399851d0a7e1d6c3d68e43056e04ac2868ecd137913ee29f88750eb904ae29f875d0d7a26bc766812b1e26234a15bc733056e126c27d88dc856f1ccc28e853b0eb61eb472182b7124614344f042b7873e437c3d986bf0a1a0adc1cf83c30612285c7eb828b0bda38040d981ad05ee3e5c6178fab0b750ade4e5851d0a761d8435d875d197e1d6c3d6839f07860eec7d9868500f6024c31d86770bbe187c7e982f7056e27d404d806517551ece1cf851d0a761d7446e91f1113e246215bc2b7056a0e0c13b82290eee0d7a399c04504651afe02282330c5626b428688ee8d531afc3548b4b1e7201143998b2b2372291a399c3a116de201439946a98d7e011428e88f11416005c5a28e430c8a0d9c0c687b315de1aa462bce4919ba2d02505c8f1008a44e4517862b168923c635f8f3911e125966a78a5091e301144788017076e25943228f3692cb46e451f49559a9e2a52482c2fd113923c63fd83a1100a011428e88f1015318ac054853e91e30efc51f8a9515b20ef41388d4f07321e7c415c711060238b23fdc3a10c651f3e1138ad710ca0cea399ca470bde2b8235fc6bf0e663ce45a541c1a1060702399c7330d7e3ce428d853f0eb61eb4721913916251cce0228b451e721afe022873316de2d2c8cf87fb148e14fc2f787cf1a72) (q (ReplayFast.packedGroup 6 0x37a063c0c7168d11be2e3822b04d909e613c8eca885f3b440b482318d860762063c13d018e11bc5b88e990bbe08c45948365160a09de17c807d0cb108c67f28a4307962b741d6865704622804217827716d511be2378b7081c7133c071819b034208642b8446fa2161ea465582f90d7e2ca42378a0122fe0d9404d8295160911be7a6846e8d7f0f2c32b8231140245fc04d8533227e19ee1e590fa8cb320d47ba42319c7202ec282913f0d1d031e5b8813d0462196459480c708dd19667d0823195ba426454c82e3075a3a02063c2f3079e039c30484ed046215c477e8669018d08c6179807d01ce18242b88c6310a6077a06dc657225e01f4179912904864464131882710d6036c11880228ca301fc66640df85de09d406f457180fa0bcc094450182b605ac0114481830a40c206fc50101bd11be1b28b04885f148c2178b291f2220a41b28227160910be2178b6721ba2c141d18f47113e11ba217c657067b14cc1e5868f0bfa180c31687890ce2171c21742778caa3a6429981ab111e372c1e5848119f60d7c2b88e1705f20dec1c1833c842f09dc7494215842a085c388464d893e103c30ccd791b49117680e845d1d0d185e76380e51f1a37943968de289ff17a427f8d4e8a6f41146a744ff9f2a1e9a262c6591319123e0708bca867f3b3c276833f0cae154c4ad82f3180510be32b864c881b216424743e5878e090c14590ee87bf0e6c66d43059c8608ca14ac22719c22b5c8e0877084f70ec436586bd10fe39ca112c37d04f63f020fac3a51eee057c34681f481a71b2c79540ab86ca17a41718271071e0eb436c86df0df232fc37a8617214a0a5433d830501aa034c055857d0d421ba4112435b8196406a19ecd7f20be16da169c94b131205544bb413d93461a5c09e42b38566029c05289488567230c05688c4854302940658c5e848b0e8c17c822719c2224c6148383067904f609e89a2800b04d4002413d8d2204f210fc3a710cd04f64d2813d03c2265c4c689a3071e0a8400b82d3119a3ef44b583a7048a25743bd897310e61c743d68e430466264410f4245931a3ef44b587f113921f64217897319ce177c13a82e10566089c12242d38542005c1d88e7912d635f42f489c91d0225741718e3d12e50a8615088cd1f7a25ac1d3883f12ba1f64876897285430ec473c896b1afa17a43cf8e8105c20b8c4b98e3d217e257209ec9a50542265c4c689a3129e0ec48be896b027a23347da87f51fa21b2c4b982e1217e211c07a895c827b04f489c895c827b253c8be896b131a04f44cf835b05a625f21adc3b10fe243647af8eb70c8243b44b983df0e3a32ec43f8f170cb606541ad43df8762436475b838f21720f5c36c9194827b253c8be896b131a04f4169ccd912e63d8430c413d929e04f41f086d90cba3c5c15bc18507bd0a864cb89a505422634466894f130a0ec43fa8fbd014a3f444b9896b18fe0b841b282750bbe3cc44be42a185a626344d1894f130a45f44b582a1133e19147218cb10f62436417088bd12f90a864a7917d12d60adc76381b5035e08642518da701ca38f43f980bd0542010c2af42d3932e257416989a5130a2634466894f014a0c32169c95d05a626144d2898d129e45f418689c912d6026c27f842e85a7261415bc98d048b0d944be4171872a1bd455c827114e5030612280c101520da459d40c181522c74022824502ea0adc206853702e208cc28d83a51f2e02a41f286571f5a03047d482d30a7a0e3c2628d4887cb09140548b3a82e30a8c1f286c1035a1a340b880d88c5728ec4844537848a02a459d836b15f513161d68ace881b0114054817516b61a4c7a2875b19761032261c14b029a2bda15bc0a913ee01140548175048a2d6c7a284c30eba0adc59d87670e4a2a2c45b8acf0cae2a7a261c04501522d6c7a2875d0d7a394c57d440d946e465c59d40c1861214dc0608279142e18bc32842458d2605d60548b63098602a40228b5b1e8a1d6c3d68e4302ea103400b80a91e8a1d7465f87670e4a147459d83b1071e35247e3901506d618ec30f824515f510360ba804501522d6c7a2875b0f5a390c00b8175098602a40228b5b07860e847a2875d197e225c2628afb1c920c245ab8c2515160e648d389d50c3e189431085e323d241c419b8bcf028e0cac2068acf10621cc2262c3c3074222444048b5682eb011405484c316b63d143ad87ad1c861d740ba8b1d197e2cec4fb838f06d6131480a8afb1516187c0954175808a02a45ad8f450eb61eb47218b1d015201145ad8f450eba1af428e89f702ea394c7ad8b5715f6051c42544c38152130c3158a36898702a40228b5a815f390c0c680ae848b0e941ea83c9061238040958e8921420cdc0d987770656091413d88fd1f460ba4525440d89563d143ae874109861d7c364875b0e8a3ecc31d86411c3a1d3c0c2872b1bd610340e844e58b9a1d32262c3b10a3a35247a889d50eba1af44204339923e028c5334245874a42845e783390d1a03640fa85050815070631484c482570e8c1e483091d12428419b8fd7142e0cac145873a8153011412280a90e3e1c8c65f873d1e8a2552054c0a9038204ac0f0879701521afc0e08245008a139489b8f450eba32fc1ea853d1aa2259235fc0450152070409582450d7e3d143ad875d197632fc8cb870a8d7f07843df879715b1) (ReplayFast.packedGroup 6 0x35415f81850b7e46fc310819983321c42358c6b10e1d07de3ce80450a72137c00686b105fe1a6402284df001a059c29c865503ee221c25391bb002e221463d479d808a28dc4d389ad0626230c50482771ef61e724d5cbad1c9d269e26f895b801a253647789099d7a2822461c00d11de32b450447af945e147c1dc804516761ebc26f89ed0f0232ec10081ff019606141a78b330ad22eb47278b408f5f00344968bed14f51c3e006844585fe3c7483b41f78caa0e94829894d1fe6141c287878d03ee3f9c83640bd8a5a2714829840f094202f403f84450892038480084cd0b8208642c98c9f1f05186e2e38670888b103c25080bd00fe111407080dd0b26140419d448b8f3e1ea465d8cab03fe12047ad43f9895e14b420784a100fe11141fc8ec108ae037424545e7945e0b8c504434987160b6a0eac185028e0752142caa7012f22e400f82850692179c1ce8ae11432186c7a682fb1396025c36c8f170c8f06143e6461b94322b842f3839d1546186c45485771565186e5518577077a456c79b81850c76410c3d789c28bcf2864528864715c20e6c0f0851f0bce14fc30d8ab28cc3478403f81470cc20772354c1471211191e4e58cd302ce2b841de86a9092a3c1469e80cb0c8d1aa628f85410eb632ec5d843498d260a1614286a915810a1645c801f050a286456083a30e1e3d3446183491565230e7a381851946230c36c4349875e0d248548ad8869319541a4489180fa3a421a4c341075e456c0c2834d069213dc67f8c728e1f2a8c1d7895a8da708643ce43e9871e0e8c448853e82df05bc6508568850b22e400f82851ac908c60b382311d610db61d7838f1e8a36848ad875b0eba065c0c88cbf06da4054885870f0c420a1c1f445e78a3e275429f875b0eba22bc35e82891e55178e28f8343077a12ac4ea8f371e0a37fc2f385e30c7a19040668a5a850b28643698ac1075e0a1456c895b92b625de8b98f46850b2b0426f8887075e0e3c28f8a5113962acc0dc91cb1976417465183450e220a1c1428c7e8da72864560853d07d618ae369862a805b0ebc28f875b0eba32ec35e8ca3040200b465249659c761122016c02d22fd1fde24b87f692b7456c0cb8ab28537059c1ce83bf0612227414d8dfc92ab001410044f387460e3c28f853f1b4213cc3ae4005808e00140f3494b8a02077a484c1ff030a07523e7c61f0f9d230e44f89ca8c371d743ad839d077e0c2444f8e2d139909261248d2e803f007c79c89088077297c6a78afa803f186c00f803b19d22bba30dc03b1186246218ac61b0629230e46189091ed200ec119851b1aaa275c3ff8eed14bd252605280a314b1242601d801f15dd230e01d801f11861a4c57748c38076230a3ccd1a71bda26ca07dc3c30fcd00ee01d83d11e76242401d879901f5242601d869301f600ec17f8f491fbe0f4488e856a81f700ec34980fa91b708bc8b340fb803e231201dc03b1aca03ec39a476b8eb61d743d68cbf1c86236c585403b8ed6007c01d88c58182263201dc0c1129e0fd41e187e7073a14d4832820b209203ac3de91d1007637f480c476b8ed6007c0ba8f3913191dae0ba876b132e14344664357893a3bb20d0c0e50a6a3cec763837903360684346835708161d4a32fcf3b07023b1c79e8e930cbd230e0ba897c8f871af465f87c2917303044b9489395c2390c559407580ea04ca00fc01f226e1aa2425c2e31379058e0d681628f3b0be414a476b81822692234c38d0f3a3a042348d4a83af1dac0b5876b034a01cc0eb47c39082442a223ca9113f2111c5b447498c8a390c3a48f6c8f331b041e8856b0f963fbc803862f0f851be63228d3a888f0ec47b841a39706352a00fc84b0df22a9c48787990346007c1d18aa313962acc1d584471fa22b3a3ccc90f14a23ef456746f98df22a8c3cc8919075a0b9c6a687ff89362bea3ccc6f915460eb442583a3003e1e6446e82270ffe111e17084471e8922463ae84f31a912176113900c8f331be455183ad05ce146c7dc46f98df20eb41ea853d0f31216e49f8e4312411be61d682e70df2297c42e8e808df3212c35486f902ce3ac43608db503bd1be617383ad071e21cc38f86bd0df2216c4de8fd10959216e770885b13ed219e3228cb090af147417383ad07163522425c8570a7203044be88cd12e622cc73e83ad109622e242bc0c1119a25cc4c28e7d07661ccc425cd4d106b10cc4cb4831818225f21a9c525032e19141a9482784d6098c2e3911e863b0e4405688271a9e1e7c3d4871119560c72414ceff0ce1209e2f480ad1b32353a405c3cb0cae1efe0ce90ce818f0bf434c91370d260be4063433fa3522e52063c0c70f7e42640e382e1067d1efe0638b4706d6297457c85af15491ece6288c5d084e31023cbc2f90aa51e3e05c8faa8237046c3604777834e067410c477180fe3c223b5cef7138a036232fc0730cbd1da63d886d910ad1d7e1bd9088861f0c3c0ae8e7a8e9f112c6cb826c8d930204364474d8c261ec23a2c3e5005d1cee142871082a7170c017402d826a054c01647318a4a2db2107c457041d15c635f80730ae11cae17990c4818f37c4063472385f204a410b86e981c2008a06fc0df02b62baa364c4a102611b0e25087688d7f3cec76383810336068432f82191d2519660d581dc8ae33b1c072819b0342086409444cf938a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a400181671d1a09a400181670bfe0664119860503c2173a302c3cf02ce0e9418484c58d3e3a2483c84c48bff000c2ff823303c2426c7a2875b19763e445a5889b13c117fe84d892d0a3e14e472885410eb632ec3d68b4b077a3c5c3428d3b222a196a2e7c51f0a7e1d6c65d8f9113c117061c5851f0a7e36842e085570eb5170628f853f1c9a278221bcf030d7a291c3ae8f50819f17043384003819e1cfc067800313790a262e38f8a8007000c15e831704d2071c144802d875e0e6c28f853f1dce456c3ae86bd0a3200b40024289819e000c4818ea914f5033e68080cf135a033c6808287a2fa28da0ccd0530caa377c30285ff0ae60fec84b8670819f147c29f875d197e1d6c65d8003062e09a40e38399234e19e406788dd13f23aa431089ed075e36847738ca306da0a1c0238198819f0e6428f853f0eba1af465f8679108236848c68147234a0a248d3861f1a9e1d6c0678ea91675033e496839d23d239ac7fe8922814345f449b4003886e1ebc28f853f0eb632ec00180a1137e0ef479b8f170c76061470c88611369028628f853f0eb632ec07c8ecf04663e447d089e0800710dc3d7851f0a7e1d743ad80f901fe1f14001823301420c2478983c71c5a29f2050c51f0a7e1d6c65d8f9114dd02762bc808c80071f143d780ff086e09a415e84d90f3a29ec1ce851f0a7e1d7465f86bd0eb632ec13481c71bda3c541cd8f2b1cd615e4050809d0602173c5388a69077a3cdc69e865b1e2e188406780028b9f147c29f875d0eb60ed48ad8f050a321c440c78d5d0b9d1f163d780ff086e147c29f875b197603e476782331f221a4c7d08a62886f1f143d7851f0a7e1d9c39287dd1de21d6c65d80f9086e08cc4f68f91078227841848e2d140510de3e287af0a3e3bc4134879d086e147c77889e10782147c778853f0eb60e6450182f104dd1f163d7851f0a7e1d9c39287dd1de21a4c4f647b38a3e0d0c4fb443793da280c21b89e08f5f1cfc68089ad1dc21b543d58d011a9e28da3cec65d1b1d1cfe6808a088e4f0314300470f8c123792372c8ad1352281a077c057212103a607480ef12951ac61988de688672cf47218b0a8673029419c42698d620c5c0488cd90d620c5c04884331d320304134845512ba26142bb89a488671ac418b809119b21ac4551851b018209a441a85410eb632ec219895c886f10dc229c98b0e39023629f875b19761d741de8d3d1e6e196c78b85190b9a167431e84db0e7e37fc04684528d6309a418b80c10d6211544cb895d131a25ac6be917d06da1e7c3d4894f133632ec65587051f22355a358c0c104d20c5c048839d132e25744b5851f1d6620d476645bf929e45f44b540598182011402c85be8d5325646a7895288ab011422a4667a1621d722f7c423192113163178d0a895b0e0c1be90a0891708b465c4269862e3404048417b8aaa15443334091803e0a14010809101821a4c0bd826909160e744ae89a51152253a245c2690ff625744d2896b132e453c43844339f222612134c26912b905ee349895d02f60efc1848433040f1d6c7a2417b92ba146c0bd8cbb0eb6081c02c4433997638b47f688ce84d30ee48ad81971309081e219854082f73e443f688c8817b051c8d940918042146c142801f012203044c683ad017a0fa44a740d58b9209b205ec98d075a25745d388cd22b6065c035801681230084142801f012217bc262809123462632055c0ab1f2102462f38f450ece1c946a88a2e80b326042bb899880430a1400f80d5004228fc1dc851f073a016455182fb0c6632d41e28b2716de05ec7728f5480b30a1400f80d5004228fc1dc839d012202f454a827122fa27f40b38eb10136016205ec0a9133d02460108b5a80b3353c1cc85e90441008614280bd01aa0244010820704d2003417d8059001909a61dc851f004209a426f848b1d1645f4548866113562a12245c51f137a280c7668d4f092a0b0e65f883a84d3154c5bb8f1d18a9081e34980d4824f3c7465f8f1511b902f606a809100420e74142801f024e256c349820705f632d41bf8e69135a291c735851d0eba1f5c05e8a30840f26b48be8a08824f02440108285003e122c26f894c8123035402286b1050a024434983b90a3e2d8c772817b040207fc75b8f5f019606142fa863b1b22206c0ee87c519fe049c161410f8eba1af43ad8cbb072e1aa40f34091808a1ac406a8285003e024400689370a3e3fec35686d917061af42564091801a14e466981670a123ac47f3906d0bea02440ec81851b562d8a048c00d1d62024484e809b0aa6334c28281671baa0e7429c83c5110e1c9c1ee82e10c0617f47db802f212e08bc1348ed900c6020c103810f094e24c478e87b28d63007c51b429990020772110c79f0f4e1c4437d830104420a62305c2331e9a3ac453b809b0bd21fdc7cf8b308b7f03044ca448b9e9a2a8a06ac285003e03541198b45147e0eb428f8b5b08aa0e3c2d78a951e9a27f42348781197621fc1008ca316de0afc0c28f470e220d1459344558182267a16ecf9319450356142801f0f5e01143ce80d51546122c170805987462714829807d04ee2244305846f0bda1b9402c845505b9122e28f81f7a396354206ac01f050a1ebc0fb879d0a3e01140e383ad071e0b6c35891a310960b8c545878100fa32ec43f848b0402328c54e910b202a) (ReplayFast.packedGroup 6 0x6020b8d12f078e1efc01140d981b21a4c19040d982e203641e891bb06421b0407880eb043a32821e8c0d902e20c8468082ff0a7a14e461583d10ad61f6c253444582d2145c0e784d10c6237021a8c8770a810c8606c85351aca0f0c39a9049001201dc3e342238a1608320b8d137044634040b890af088a0c841a88a6f003e3ce42c1844715510c860b88d01044642bc00f907f064245f45374321872a2aac533827105c606e438888510642419a222ca7122fa2c7a111c171215e27820fbc495026105c606c913d02e2340400f822303ee111454a83b7003e0d945ad831d04e23ce455e4445952e2d743a48ada83ef3ce41b289e882e33ce4680801f03ee390c3d88cbf088a0c0c1db89bb003e3ce40b841f79a02007c22280d9044607dc79c8a7d167a1d24561444784e20c72222cd0106ca007a1a8cf39161507de79c89ee83433c0c57d414180fa0bf47f0882681b303648f18fe502820684119860b1a02146c34981f70a7a2d5c1a889211d7a29a21a8c3b306a2126c75e8d4d14e90d461b2892883ef116c48541419a02007c06c91e30d260684119851b028214f41a881f71ca239721a8ca3b1cb9050606c81a10d26340429e844481b303646aa835102823404223851d08b6007c665850314ea0d94534450390ae3af459a445b949a0d0c565444795262d6475e8ad486a305040d0893c828305046808350804f3bdc0d287e500160594281802686a3477c00f414183420d442238f69065a0502223c1a10466146c680801f088e007c72e849b16c5111e28d8939183e39721a8c1a1000621d422382331dea0cb477d83a9003e116c5298350888f0684680851b003e332c83f844708b70d944924447800621d45298d488343068406c43e3996e390a06cc3e3088e03643498b4081b3340422380d9152224f44fc8cad15a5111e22391e307c5111e680801f01b21c0c11943e388b61e843a68f691a021fdc3e2851d088e29d455d8ee11dda0eec3658495093a1eb41f18b2e8f8b1f145a147f78f42340400f83930e9a3da422d80d9121623fc49f8929077622dc13883650e3e1bd44908301079223ea3a6c7a108b60364680801f0e9a2da41198ccb0fee29a4408d0d91c851fde77086cb0f5a390c591474d9a02007c22d80d9121625043a688fe8f8b2a4c6568ad48f4327e422dc45b1a02437400f445b88b61e847b489ec8f43340400f91df13fe1c0e8d68f4488b7340400f829107120f5406c88dd136e0d4666a83d685230eb41d889cc81b344dc89c82911a02036479c913d003e0d445908365167d0d461a8870316850d461b28a69155a0c4c58c42919a02007c06c913913b60d9422d40d99a02007c1a890b50d961af43d6871f0eba0a447a2801f01b242bc3d040d9834a3bdc77d801f06ca234c28e8ea30c762f8c0ee807301b11e861b28aaf116e29aa1a8cf3922721e82166c35105991d2613883b306391c0e680913915762c34381903688b73ce44f342919e72000c22d87491a023cec89e913907522cdc53b8abd05222c3a3a4c01f065a2bb222dc51b09561f14305815522723b1c0c287491616298c71f86cb0d9e1af438b87430eba116c29d47c580062cf453e8eaf15e11e8630589e106ca27b23a6cccb127e24843a6885a8e1f3a741d9870b86061e82381ca750c262c32262c84b13950666758909d228e059c26281991e491a7e1cc869f146e1e9c2f48e2b1ef1182e680801e8b9f280c087c1970e91000e08783170006008428d801f0e1614fa087c10f0e06173c387410f8e06173c18b8269021e059c1d28003012e0ee4010851b09b2466c8ad853f032e1d743b38cbf0e4a22dc3e28f410462182a3e2c91d1022469a381c703062e000c04b83b90042456c0c28f470f891c0e38185cf862e09a408781670006025c01081df0b9e0ee440d45cf82ce0e9444e825b1bf9043e2e7810f0fee1c3e18b8003012e0ee4010851b09b2456c29f81850ece3d1c39288b70e1d173e349810f9aca000c08783bf06120e7418b80970042146c8cd853f0eb61d747168137113e237a087c3170006008428d853f0eba025c1dc915b032e1fdc13485cf021e27823fbc3170006025c1dc87f712ee2102448c61f1fa521063fb88410e070c5c0018703012d2206440889e8e070ee453d838f0e05210618b800300423d141df839d06121d6c3ae8e2d113e26fa3fbc3170006025c01087c58772456c0cb8a6e8e07007454e42e585ca1c0a219c433166d1dae3cf87a9197632ac0ff80059976080410a80048e1f1d6c65d860596263e445a2400384d205bc00145cf8d7a2784770892287db09f401740039a02173c134800307da137c669870b0c0a150c24a80e70e1d18168cf853e87db1dac68085cf04d2000c2628a090c0a08cc7a287670e4a0fb41d58a2887db0fb4477460584d2000c0b385390ed60f54302476b9a02173c84d8a2e8e171d7465f869f8e1628da305c51f0c161a7c3b58b148c1709a459b860b167d1dae1da90a88d3f1dac7a245cf84d2000c0f085cf0d3e13143fb88410f8a221628f8b5b1d9a10d624a843490830ebc54a881ba152005a39fc73f15291fde00182690b9e131434f823303c21f161d787afa2b6065c4f0473f8e7e2a72262c167074a0c241e384c48e7f15dc4f0469f8b9e0f5429c82690006059c302c1990d3117fe50d89368b9f)) (q (ReplayFast.packedGroup 6 0x32fc3cc867916022c1c046862515fd10d606c8003144226b451f837794720d3e0aa88c083e304e40e240d7894e2152034c06901ae29ea082c4971d99035e06b85530bd2315206bcb3b00d301a408280d7071e2a2c22383af0a3e040c3ad876719761c94651820106ca0f5c0c280cb14de04be17090c50a79040e2a0849b1205035e08180d703e204bc03f865905bb0d9400b412f83e204bc06b810500d20b741b2873514c90b7628f84970a821d6c65d8647194507c6001806914bd04be06b806900062964097807f06ca1964533412f800601a452c81050a3e040c26291b5150d035e08280d700fe0ebc8b981dc81af040c0348105025e111c28f80d71506125c72e8a8f085e0d9453540d7820601a4082812f088e03e41d781e101ae05a428140d781ae1c0c54040d7871e147c1b283af092e45348e6854122b61cf40c2819503e20b7432b83cb18b60d7c26d83011bfe0ddc2278451057e035a16ec703164507c628f85410eb60e3c8e682e10e7e2a741a790bf14a104be00180690206296454483650e06299c2178a86820b03640348a0881b746b42a1406981b601a421a810481b701a408280db01b204bc42688b706ca07c40d5865d1d923ef447141f19f7a239a097c0d900061632034c105020607c41d7851f1a9e401416e8ecd0f3e0b8424a8cbb194608040c280cb03ba04bc034885283e31f3400180d901b60414081860b033e06ac0d4868d0b5e0d940f88a0e8c1716bc1428ecf01ce288c28e860b1d9913062608d4e898b05a425784451b91041608180db020a3ffc30f86730006036451b83af15f6419c1b282e9098a2ee448f410596ae000c06c8a370ce62bec74e8105126d19ce08180db03c219cc1b289e10e6b06ac3e6467380062bea2c6cfbd11c910d628f8003200a3b3417084952376172414940db8b1a10d408180db02d20b722c6c4350206036c00186730b1a13141c583af07ae1c7c28f8acf05b63c747fc470986ca2c72339cd6500062bec1b28fa1163916362178b1d06ca2bea21ac4350206036c0b48dc901360b5c06c84ff143110d608180db02d237246b280d9086a451c84e84ed0cae3c9221ac10301b605a474642d781b228da06dc0db0ce60b5c11988850b190b5e21a82d70b5e2b4a21ac2d70a3e3ef4766843512790b5e0e382d68d6f24f416d8ad28ce7036c5ad81c705ae2d5a262c2e911f9036e06c8d65000613143398233143e16bc1b28a1501b62892339c0d90006142a2fdc70311d9142e51c8703144113162628a3485bb353c3cf8cbb05b9140e7c9915a89970ebc7a284ab0eb61c5c00e8ee71a7a3f1c8ad844f08a2011c2ce86b6898b28743818a3285872cbc57382c31d39116e2e885fb0e121e0a1e8d0d316810db62fa82e110d50b5e381836c8527020c3a7410385ae0a4c08180cb01b2142c0738a2f0a3e2b041dc82010db21af41e8430f8a3e3a542a083b90eba1af414290b515750b5e4f6829388b60b5c149851f0206032c1d7820119761b6435e8ca5028e1d6c07f830f000623d41b288f71e320dca22dc29305ae147c08180cb075e080465d81b8852703641498a0886e73d14119429381b20c3c16b8003052623ba187c2d702060c3c28f80cb075e080436c8cbb0e3a0dcc1d7851f0196080436c90b9088f000c52f4373875e0e343e183d6861f036450480d902060b5c07385030e3e1af47818a36833b067418742d78206032c00182d70996147c1d7820119761c744eb838907ae26f417488dc85af132c28f810301960ebc1008cbb0e3a000c4eb838907ae039c26241499d6e17d416b410381b2000c0a4837308b6040c50288f914e6295428f835189360d42081c0d902920dcc22d80c5088e147c33980a31dda2e746ee8083020519ce8be89268a1729ec517851f125a3944776445b93da0dce22d850b01fe03640018a09052703fc1c680a31dc20ba47b886d106e61bec1498a21064a3faa285c50b029219ca395c365124519ce3398c79126d19ce28f8eee8bcf000c48c450b82920364477445b81b2116c4d68b83137a0e2c17491cc88b7052446e4447a2fa28aa21bc6cb0f3e0dd21a7d14d239a0b14362414982920d3c4f643d194f63c0c59d4313834e076a143c1a90f8107a60a38e8c83ab45f45a641a1850e26b20a4c14903aa03642f384cb1412257c89d8a368293052418983af0a3e14fc8ad875d030a1af41e881a106ca07a43958a6e8343000c0d0431381b2000c51084cb141228dc21b8f030d7a1d741b28f451452305c51f41d58a3e14fc3ae850b000607544eb414982920c4c1a7cb3b22fa29ea189c14913d907a61c683af0a3e309c29f875b0eba1af40f381e906321cea0a4c45b0a3e0f44223814915162a4485a86cb0d7a32ec3ae8ca31e8a1f5c0c28a95069e2a120a4c45b07a2111c07c867316ae0c4c569836502922c8c06d8b688ce70f44223851f1dde42d2223c00314be000c8be8afa87a30f44223414991460e341d7851f057a19cc38e871f19761af4651820103ce05240f44673875e41741b282e1164619cc1c18e2883ab0e343ad875d19761af465181d503cd179e2f38a188c17125476d450ba1720f420d0c1a114bd116e06c845b0996437451c4503916e2862265c0d913590f461d783891b42456c0c2836507a1116e0018a20888f000c4eb43d1898a1cac4f043218996) (ReplayFast.packedGroup 6 0xe3428f849715ea2b2423491dd0f021b6410082bf06321c42002c3af011a0e3428f81c701f2453424485410eb61d7465d86bd197e328c8bf8ca5008e04d40148089005a0afc10b8ded000a085438886210d420d14183402d960600b206ac46f01aa33dc1148d2483ab01a417c853900d2075474c869883ab01a42b88a2f00d215c404681d506ae146c0108a3921ba28821abca1914720eb486e83e914410c5628d851d105a008486e8a2283ab02340348571062a01fc0598d6503aa01a442e8a2086a7051c30f85df09aa09e41fb84b31fa5075603483652192172486d8a29048e075218ac3150ad20ce43ae85410a360d4c1b28a2086a728fc6118a2886370e8c734431986320c6c7fa4339946e125c518431580d21af465f90f9194a37b46908cc885af2c0c2a042c79cba2d02070c58315860ecc58a401980320382149c0cb0a3e080474a86d9092a1af47ec8132821f043c240915a851f2d041fc8b4484d71afc05c865e83fb147445340e18a022baa021c56900850236034808d05f60e7c0fe8069011a0bec14980e113ea0a6436440e180d202341cf8eb313960bec86889ad0d26280c28f812707ba0dfc147807b00fa27dc05989e113ae0c0c24b8e5d13f21f1c3e680e100ba06a413589fd0cda19141a982c717bd0a4e034808d073e3acc17d90d1135a1a4c28f812707ba0dfc147807d0166275c0998129092a038472e87c713f10a3e0108e6905ae27e20fec07d017607bc67881f7825205640bfc0b30dd105d625b8ec0811b01a40bf89ed011a07dc4d6851f1aca27dc0ba89cb0a6607f410b849713ea0d944f082398cae19ec2fe86030c5a1e240674217875e147c1c4914d239a150415f875d0dea32fc18d901483fb46d44fc41f7811a44e456641d59016008a046c069011a275c0ea8d65016600841d7806903421eba0eac0691d3201a44eb8cd913c202345018577099e27f20d0cf47034e1ddc2808244811b01a404689ac82ff35b405d83a703de056403e872300d105d674c806882db03e419c40af8a4202ba0a1c531106d050641a813c826f15541f24127873e18ca081c51f0e61038e1428aa481630a0c0584091862e0242010c3170041036e0a18314812f0c5c04b40d9838e05d2059c0b3042d03060e380c0803b0eb400e409f8b8a05fa046c0e3003d01a606c80b100d202346ea809f1412147c06d81030eba1af423f812681b702c4545409f826e036c28f808d013e01fc0348dd50162050454e816d19763c5c0c281dc82db1e044de414181b6147c046809f00d202c46ea89b902822a3204fc0690d2602c4034808d1baa0364504851f15162a741de89bd10662a143c08497197620842a084911d2a34ec78b8a950eba167402381910d7a32fc04f41058322027a06dc0d9141202c6034869302da02c428f8ef1016202840b680b101b601fc14783bd22fa2d8a058c069011a37540b687b3011a01a40588dd511b902c603480db000602c206dc0db03aa041206dc16d020a036c28f917d06ae24da06dc06902da147c04680d900060bf403e80db070e1f347468185028e04140f386cb0d7a32ec3ae81fd0a82032c0fb4105811a01a40b6851f1baa27d408289f682db01a40468dd501b20682058c2fd0b9202c20aecd9703be3b5426a41378d2601a206dceb305fa01f409b88270f9a3a3402e816d02ba071468b85ab0aa208e2046c08d01b62a420aac49b1dd5036e04680690d26111c8ef8a9c81631284149408d811a036405880690d2620b41a18b56811b02c4046893c8163150c28f806902aa036c04680030d2602c41a1858d04662d8c57d8e9d09ae1e7a2c6c3990e06217c2f18b068163179c74e879f0f5a32ec1cc80690d2614e42c6894116e6020c4068ca103ba19640b2818515e602c475b8bc50bea032c22b906c8163244405889248b1b1eec460454380d2055404680d911de203450c8ebd146d055603486930a8605542c690dd011a036c2a181550b1a280c74e87030f3e135c119458d8a3e000c77889d682ab000c046854312320e440aa88dc8a87000c06c8a2121ba26b20aac155021d036e04680690d26000c2a180db23be2d5206dc0d900d2023400185430b1a127406d458d8d2646648da454392322bd429c849d1d890ed62e989d8853301fc14c91e081630ed4058428f8a3e077c0ee8147030a192c8c640bd8f9a3a340c280bc82830ef4330410f8a3e199c29f408d80d2043c21a808d0006241417e807d104e3a340a085ab105209b2087c08d00d2000c08782fd00fa209c3e68e8d033e060401c803f025209b407385aa821f19640d5865d111e372c1df8f1900fe01cc3df900f1a65023603486930a86147c087828f011a01a421a8d4f1d9a1e7c3d6858d16ca2da47218905002d16366a7879f072216342558b6f15b20ef4138871106062414593454381b2000c2858a3e821f01a4349800301b228841478069021e2bfa21ac3a11d65043e0018b01160e043c4828ae2851f000c04680d9086a150c14789f9051e147c766858d095627f22c6cd4f0f3e37d42604543935a140e7578a38886b28844eb828f8a3e02b414742d78b9e2782046c08d05ae2d6c5ab80690d2601a44828017021e2d8a046c069086a140c34983910a3e27dc86e853f0eba32fc33b867916d22d94313808c8a0701a434984350a3e000c1cc853f0eba))) (q (q (ReplayFast.packedGroup 6 0x2e9c002828501b6068c11c800d000a0a1406d83ad22b606147a386b28473036c0028285174e24620d1c51f000601a44b18349118d036e00e8005003e0c62002c0c1000a3404169400585a644dc00282d301b6068c11c8b03060e08cc5518efb05250c1e28d81410a8108e600288cc8347001406d894e800b0b4c18383890d2600140348aa30a3637a40d18345047213ec56783ad06a70b9c6a4423980d21a4c0028aa30a362c0c3e482390e550d160d18693000a01a455187030a3624f427d8b5683471a4c0028069154637a41c4851b01b623744e583ad05ce068a183c693000a01a41838aa285a70074169851b01b60d1447789ad09f628da1a2c3531f420d1406d83170e5603fc0f24353868a146c06d835311de26b4581828f0a810d4e06d8353174e03fc4e5435386a60d5e5818f4486a7036c46e43458d260d141a98aa300d226321a2c693068a0d4e016898c868b1a4c183c0db060d0ce62b38d10860f146c4f6892d09f62cea06dc01d0182036a169c0450465036e06d831505a60c1c19c896b1f7a265a10bc045042e08ca19cc0db062a0cbe06088cc85a7036c18a830701820b4c55180c10a360e240a085410ece1c941b2887312e6118400b42d381b6087e18a88cc842f1c0c060899a839f343c03441a785d2282206dc30701b601a4060814105ae0fac16988ef1f7a256206dc00d0466146c19780c1060e0e2418b81a711de0a3c2a0875d0ece32fc392867712ba21cc30f8a19039e3e8406d821e834f03041d3830706ca085c5d380170796195c7d08973034e0a6210bc307002e3e8411c890f2376085a197c0450466146c18383890e0628e41b28b231f421ada183c01d0d260c1c4628315828a01a2183c693060e0c5418c8fa11a690c663498318862b0c5c3498069062a0c664968a2f15823944356431589da087c7d0866901b6073a187c70312510c1e183804506e50c1e3ae8cbf0d26378216bc8cd05d225aa0d3c7bf0d56069c76f42d380d2254a022c045001a01a2163c9f711ba272c5bb89ac828b05140ac832f058e004435541459ada15ac1bf83a703de05140f942c78a6a05940ac832f0ac2102a111cca702d23b441bc81df194236d411181048587455c53942bf8a3614744d042998a2e44b2149c94f12d625cc4c283931dc209c487a428f893628da0b6c16d076907f61e1870683cb27841b289d683ab0b4c22c81a18296053c4f340a992ba02a451b4105888a3b4200ec01d0d2601660168455018200b44d2801d00b2203400e8105018200b44cb85bf217a253a02cc02d04d203044be80c1005a269401680c1132e007401680c1020a25cc0d0894f0aee01643fd8984834304142bb802d018200741c989970772147c4c28781077e04d665d87ad10560804096c2c91d6d016608280c1005a0ef41ca8059025a26144b5870b1af904b64b0853712dd0166482801d818200b44c6802d04d220c401683650182261402c8fa100390166060802d025a016422a412d84d225f202cc02d0182041400e8973132e03041b28533130a1c0c10b867b0cae266c24b86030bfa18b47e98992803b00b406089a5005a03044c6801d057a00b413481050a3e0304096897b0fd2016435182e1217e337a096c02d04d203044be802d0182007415e810508aa068409a87f112d635f4351917d0f3e0b8409641a18aee261209ad0ed020904b62bb85c10881007601680c1134a00b4060801d1319043e381899a803b00b41348105021e20c41c4801c821f00b445c4105820a00b406086a712b9041601680c11e722572048cd0112b90236048801f12ad00b603e800500d20bec1cf8105011a00b424a83dd07520a4c098410580fa00b428f808d000a01a417d85410eba1af41cf83dd07523a5406581df10ca04a2016c00500d20bec087839f0d263acc868808d020a0c54016410f8d860a643b8410580d200141cf82fb21a202cc349807d03ba1f1c0d4919f005b01f4002806905f60e7c8688339011a077c0a3802d0eba14ea016ccbf0d7a0e6c78a81e30bbe026c705400580d200b417780e71d3200140ea851f011a2d2c082807f094204b404d87ea820b01a409a82750a3e15043ae886903f9011e2ee84b2805b011c01684a100fe01a417c80d4808f00b400281d5011a01a425d9155169608e41cd80470db21af465f8f5b1bda0d4c33c4047851e3e44589402d800a075428f810f005a1364010813511e500b6002813503aa147c0028cdf19761814016810f00d20754002851f01662d2c16381a115dd00b6087800503aa00b426c8021008e125441d82c3197e125c303404789b20084483402d8cfa00140ea851f011a011c24a8cdf0f5a00b4219849723ba47e4598404783aa0ef408780050a3e02342a0830f1a7612443ad875d0b3a32ec35e8cbf1e2e011c59d887d020a2d1209ac6871675043e04681d5000a15a428f8b3b16662bbc24b82d6805b0ef465d87ad1a2a080475b85b706b5001600281d5057a147c04681c701f200b2002c08d03aa01a400281e5026a01fc1d7838d021d04d609a8b5721ba13cc57d4135875e147c1f4813483cb0754002808d057e0fe41839155075e147c0348b5b16c608e458e819706ca46cc57d814703c908e62998238860f02340ea80050a3e47746af402d805a14fa15fc569026a2bec5818f4516b6308c3844135875e) (ReplayFast.packedGroup 6 0x419a034c4ab0a2a0e9c0f9804d828e3a9a006c04d0d2e2b040268697145e013434b806901a20134037853d05fe01e47688a7b0aa6003459d40798a7a29ec5a082710c52418c59d406f8a2a0e9c68781f3028e23045a04069809a016634b892c809b000c521800315ba000c0268dd5168d0136001804501a2148c1ca804d003a007c74e879f1976361c59483bf113a0b8400183b90f3e1eac65d86ff040606141b8871904e22a62026c003008a034400e801f1d3a1e7c65d8d87184a2ca2022c003128500b629182da803f000c5b3401d80062d1a006c5e91fce2f52002ce43002d000e0028003003e222c0d14005803a0014016800d008a143457d4045800a2462006c005001a275a016c005040d008686e8b648037390c06d4005803a00340d1801b005a001428e853f0eba1af4729884f00420acc0228ef112d1011635e8e53119900160d1801b005a008400287328043007c0108aa2805b006c060800d129d006e00d81a2800b001428d883d119e3bc44b6402185da0e7c4e88f448037025c00f400d800a0364016800d0042147400d896b0686265a00dc02d01f22a8c00d8021001a007c4c285770121006e010800d04d200b407c801f02820114362897d0bea006c87582d6808b0164026800d0042147401680f9028215043ae8cbf003e011468086a8808b154c28e80f9028215043ad87ad008a007c1e38539077a3a547af8eb71a2a38b4065863b0bea092c126831104fa035c31680ce80b3007c13a800d0042147401680f9028215043ad83c7131a0bb487280fb12b90136006802d01f209a410b897c804300144d2800d805a003402c806f003e01a4026802100f20ec41ea80f9051e34ec322808c80f3027403783b1003e01a40268275074e235c50e849b00f10276037801f00d201341b28017051e0ec400f8079a2061242037c01f00d2013404b8a2e80b3003400f8069009a0014523400d805a008404e8577002e016404e806901f2007c037800d19b21ffa006c01f078e008428d806904ea003429c86c516f645342a085f50c76032c3ad82df1976092c1268f17030a136c38b87bf089a03b406b8079083101be07c809d00b2007c1e383bd004201a413a82bd00de02a424d80cd16ad02a600f86c5229a006c2fa80cb03d90166010809d0aee005c04e8021077a146c00f806904ea03e40068539078e016472885411d2a34ec248875b019618ec2fa8cbb219a3c5c125824d030a03b406b87bf02e201e603c816503b5027604e8539000a1d8204ec01f000a2d2c04bcd3900d10166176889c805b0074466801f00d2013447780ff003e01a4010804d1a7200b402c83b10aee025c0378016812f008407f8577003e01a40268d39005a016428d809719b2247c490838f0995025e0548cbf0a36245c1c786790cee132c04e4059922623a466c8577123900b600f8069009a00b407f83b100b20b74037c069074e0a6405a8f6302d2145c00f819d02e222ac31d83131a7601bc8dd4059804217ec010836500d2007c38190ed124100b607f801f00d20134010830f012e23a2010c069005a2a8a00fc00501b202c4087802100b203e40228233003e0d5c4e5410f80b2007448740b180b2008418a897280b3001406c810f026a02c402c8021003e253c43d8996826b068c0108f39119a043e034802119d2068a058c15501f20084058813504660e841e1801f062a202408740b180420c540aa80f900b20eec28e801f008a08cc38181cf01620b0410f82e7047232c48bb849d093618ec30f8fd3131d087e4c38ebd12cd02c61dd851d01620d9411c849b130102c607c80450466261c058897e839f26241c4835282ab008400e821e826b3da41fa4059800a0364010801f072a04d40028059008a073c119851b050a05541d68353000a016407f4285804233a40344155800a01640aa892e839f001402c804512a2266446782bf06a10556002805913de45e459e8155109d04d614281cf02690a16010801f000a016402282330e062da211cc3ad1049008600e8020840f00145834135800a2692058c49b0df102a628f8d5e812f15dc1d3829902d224740ce86ab0626014c7a28d150eb500860108a19000a291c04b80a9146e388c3b38725016214347d189ad1baa28ba058c021008a28fc0028a47012e0a3c50c83bb146e34ec3228a291c461d9c39280a900d2142c2868fa3135a0a6c517409791de00860588097004204d43f68cbb040d04d60588097004200144a3857712460c247a2875b0ece21fc7168725077e354449640cd877a147c2558f371e0a34f46ff8641019a116a058c51f026a02c4142862b072a15043ae8cbf0cee19e4313862304720ef469d84910a321674149c5cd0efd08e60028ae08163011406080050fda2ddc06886d90dbe32fc3da823316c62bec4cb88971cae3adc1ca80b10c7a19042fb86770cf2189c6b44135921e24dc197804512820ee40d1851f01fe15dc48c8923072a1c0c1df893d1baa0b1c09a8780834700146b240ff800a251a06dc9e112462c4c7da8b1c811b2784514892301fe2c4a002c00504d2023400183cf1fee13b430486691fde0ce2002c01d000a036c034883081b72a8c0028919011a00146f48fa114422b8c0cb87ff08bd023600e80c1000a007c06d81a3050a02340348aa311de341c1d6828f1a99068e002828501b6)) (q (ReplayFast.packedGroup 6 0x25c06a838b16de2c1c0878a47215e38f483f8b2b15c22d8c18182e304e202b42f486f681ab008404b80d5160204bc51f90af06ca2c9a06ac1050a52128c2f880d5026a38f42818a36826b04d450c8acf215e14dc559413587620a0c17182710d3e0c7409a40d5944242bc571853715f5025e50189fd012e128c29485f1071603544eb40d981961cdc3e640d58a42201c4fb89f90bd2353c25588830f3e1ea438a85f519761eb422784510eca3d7c06586410c7a2f140ca819107e6130204bc0d51359008604b80d9004104be1d88525017900865808529094617c401040ff871a28843b58f1481b303fc09780d9215e0d945374135a15e1c22097c0d914bd03fe04b80ff148e043e1d781078a4602f207fc09701fe041429484a30be20dda082c521076202f207fca2114be15dc57180ff154e0bbc1e38d1d158e1b2c3cf917f1eb637b478a809b028e187c2ef81df03b20ad41ac825f0ce103fe1c6827b03d23d6a04bc09701ab42bc0f2409793fa26b44eb84a30712280c4de85291b5e17c44fc86291d3a025c3cf89e10f5a3adc2fa8d7900fa0be406a8983198e105a079c4dd18b50366251826a816b02c4053805b23a6154c05a872b123102d600682330a2a356c32c81ab111e372c23e8255025e30c2058c0031286029e0068233014e145c0798ffe814f00ec02d800d0466029c348865509da0362053c05b00761a6428a8d5b092a16d459d8a7b014e1c6c5a083f1166500ee05885b5001a08cc262802700b600ec5048fbd146d00ee058805b0aa616d43488c0b00762a7405a8aff111a295c52c80c187e2310205ac7d9152220cc5458a511d3a339c3cf89c905c242fc00b403b80b61f7438f8cbf1f7a2d5c74e803a8163000c006823300b6030401386990caa3b3c05a868b10de000c1eb871f197e02c458240f3a1160d52076cb8b186a041c5da40d9800629e459c8ebd157d035e19f80d7192a10a464340d7885a461205ac0b50006293a060c0031ba102d6001892b12020b8c486405b801a08cc0098b7319e2375417b8cd70d2e011c35585931ace01142538c2d189a042c5d74047874e16ec35582b080270034119801319ae02fa009c00d0466152c0068233002635b40768ed315d232f40114013828a003411980470cba19541e9800d0466011c32a83a70d3202fc009860f1b1606a429684150f82143c88b8492808f0034119805b008e14b45dd8caf0a0e13c420984871a26011434c868f06fe0ea405a801c808f00341198d6d074e207c57484f71dd2385c0f98415008d02d605a80c10b8e19bc740861d0bbe09e401740c1a2a219c205ac0031fa9011e0b281590831003600680b5008e0e946794047801a340402380b51d7e00340cc8698808f02d40068ebf02ce401c7588cd3208e1414284869904ea0f3c3448ff71a0a34dc1538046816b030434b800581ae02d4002888d114902d6060800d0ef600145108d13016a35b405f8691160e15dc57183c7049605c4563863b05c232c206bcaef000b030434b80c101ae003426c80d91a0203cc07f82dd1bc21e7c3d6800481e705a4768909d01e503fe06080d70d220b745a540f38eda07648a381c481df14ac45f40d9818202fc03680c1017e077402e8057001a09d406b82eb05aa03bc1d485f505ba030468786911696148434283d10f61035e00683c70182145426c80d70a4203640b48d0f194e3b440ec81df044a0dec1c38db50b6a041475d8d0d048638a42fa835d05c218ec33f87b10f6e32fc392906b13762cea06bc0c1001a1a4428a85b51ab6125406b809b01b205a46878ca7020a154c1bd84b104fa0a340ae85c70c6216541f78a9d0e362d8a06cc00d0182035c28a8d5b0a52136406c855304fa03ca06bc76d1c4e18040b2815901ad03ce0608515001a08941e384d9228e03cc0ef816503d635046988e6281e700c46a081372065036629483c70a2a0e9c13a80bf1a620e14009824b01e612e42ec881c81af008c1bd89ea8183000c582800d101a030400e80cf80060d9459440cd8aae45da060c00d01233e8434c400d81223afc0068aa701221a5c0488ebf001a0304422891914be3af457d40c18182024475f800d019a28843ec8aee819b024475f800d1231030604886911d7e0034578891b018221145308ebd15f903061c780910d22003475f891b005a288a054c00305a102760018b70812f411433b40918006003402682d1008901360018b04801b013400680971cb20b72026c091001a025c02687e304462d02026c097001a12ac02685150b6a37bc3b681f31b2a048c0ef40978006025c0548abf013a4432054c003012e3754568869315be02741f18ab0813b332c0064097801a02741ea86991fca01141b28096813b00340f0809d008a1a646ea8ccb13c202a472187b1197e02c674e801e8153000c0a28a9b1d7a2d8204ec0030d262ce44958ebd028a29e204bc00316363af40a28a6c8123051400640698a423a8a006c069143200340488069011a0d9404b8909146d025e05f8cc71451024603488ee811b000c521406980d2003468783d505fe01be29e8c2c80d30e54006806900de00b434883af06ca02341eb871d0e3e085465f8e9d15aa339c565408d87aa14f400b8cc7017d01be037807980062b72037c00d00d2148c1ca82da80d3011449e8629001a0ebc1ea80690a7a) (ReplayFast.packedGroup 6 0x1a5c0f5401783d6005c34b8a7a802f2a5429181eb075e05b4481800d12d63cfc36f87b50d220dac54e81430aee1a0c3ec8805002d05b675681ea82cf3ab4006415389560dac05780051782005a093c3bd236104760f5869706d629ea08ac49f02cd044e44782550cb104261cb86fd052d03fe178869700f103ee54e85e916c5038e0c38a3681ab26f42f489f6813f062c0c68a28801f0f0c79d87e3008a1f8c06a80fb013e003c7b4813d1df61f8c176821506ce2644071409f89c2003c1e18b750c9e027c019803123a1027e00787e3074203e45ba8fbf0a0e0af47b4813d0a621b841118553013e103c2e48a3d1cd9027e5c4806502d1003e79c8233001a027c889828109c203fc1d08535176e003c0f740ff813e3ce4119800d07860e846198d9d1a56082a04fc3c31c0e3ce4119800d035a06cc3b181ad03661f8c04f91d10d56035611188a4813f3094349809f100206cc3f08f39046606b43f1855304462ecc62880d502122e24019856081ab068c0f68217041214841cc84ab08b9027e0d987e11e7208cc00681ad0fc6129c075847d0f7a172404f400f87864194007820a80f719c43c485c702a501ce11787fc809b1da41eb401980f601cc17c804d01aa0be403e807300f60e8c07f82271eea3a3c11a85b7133a09dc05c85ed0032047440a85330d310066098848f003205fa07fc07d0166194425091e10a0205ac20889651e3501ce03e81dd01662ba403980ff000605ac0ef40ff816606a45748073017206ac09480e703be00fc15a81791a2e3f2203dc07b05f60e7c1ee838101661f347468cf915d101ee79c808d024e073c17d839f07ba0f1404e8577040d01366b6807d01760e9c0fb81ee80770dec81d4001869618343718649000234fa002c04d01fe144c34b8aef000a36bc48c4005800a01ec5714005800a288401d8d01154d00ee01d897d009a03fc0028a210a561a5c577838f0792364c06585f1092a412443982e70e421aec08981150136019424f80eb032a086c4fa40ff81fe2c0457f8199160e12ac01d897d000a28840578ae302da44e448c416d82da01340028a2115fe066458380ff160212ac01d897d0fc62bbc0578ae3107e0e9c52f8fbd15f505b657f803b12fa275c0be87ee81ff0014510804d1df62b8c0ce807b80760da44be403b809a0014510803b1232031c4eb807b032a2bba063c7e3014d00ee026803b01fe275a01dc07b15de001451081e1227a025a002c14313ae013403d8aef075e0e340b88b010d222c1c2bb8ae300762bfc063897d02da2464002802d1ee23adc553910314bd031e291818b195100ee026807b0d222c1c0a181711602148c57783af13ae217c25d803b12fa062c79f8dab0db21b7c65f87b51e2a37b475185cd0c1a15e430840038006031a09ec0030279088e0019098843f000c45a4217800624d210ac00315610826001893a840f000c5b542038006268a0f6c003120107ae0018a9883d3000c50041cf80062ca20d1c003128905a60018b528287000c0cc8b07077a050c4be8b0502d22c0479f86df0f6a1a5c7af8aef0c76068a0b4c16912320664583814312fa01ec57787d906d22a9c571865d11c2068e0cc8b07028625f41b48ae302d224643ec8aa719761b7c38e87b51c2a0db475b419980061a445824191877a14941f087b10db23d7c0ff863b056d05c60018b050a4e275c5778691160e05c457f8513095e3d9c21b417193ae0e340b8897d06d23d7457186cb04f634541218aa682e3275c42f8171123215643ec81571d6e16740c88ae3139218fc6f68f150c4a0a4a0c8c7d9154e0ebc7b890ed14bd05c629289d7075e02f20b6c14300f6025c577414380062c1407fc69702d900ee0c880030976071c582885f1232050c510803b0466148c00689d700f62bbc1d7838d0d2203fc58385590ed6055c320863d1bda139475b407b80061a5c582403b8006050c5108b050a2612ec0e3885f0a4e12bc01d8aef0d2a375458389d700f614941de83df1ece1b64365895503fd00ee00184af160a149c0a18a211232144c25d81c707aa0ebc01d89d7071a1a44583852502e1050e0018b050a2635c40a18003160a08cc00689d70332067634b8aee833324640cacd01154e1fd457d41918006399c58241718ed63d9c365837482db05a40018b05014e24620b4c0031d5a2c12002caef0f6a1b7c8cb897d000a24640ab89d682cf14944074165898627941b589d282b3057487582eb02b2169c2c38df902cd05660ae90eb05d605640b282ab04560dec12183c706ba16b40b3c27d0e89059617591ec82bb05741e383a704ea34c417590eb04862dfc2cb415d8486057415482eb108e098c047c08f023243520aec2eb21d6211c121827501ce023c36d90e91ade43543c282291ba61604133415984ea3c7c67140a78a2a334c053407585f201d20aac637061208bc46d833b070e35820a2c457098d050607c816c826f0de46bb413580aa105a097c00315ba28045b88a431a3e2d7a087c05b001a1a940b3823306163ac46b68a26820b107c3948f2281ab007404bc00301aa025c5008b0506ca2ca432b833d00062c1486e8b6681ab035404b810380062d7a06ac003012e035408180c7000634042b880e50a6a42bc746820901362a6427f8adc8207000c5228a43020602f206ac0031402025e34880218042)))) (q (q (q (ReplayFast.packedGroup 6 0x2fe030813d020e018409e80b50052050c51b80bf1425050e0a18061027a22cc509414396b6018409e80b50052040c3488b6307620dac0028f711516050c17082e7117a0a5456787b102ba390c58e414380c204f41b58005016a00a41d88f7115160e8c5ad838d07ae32c438f8645113e2c7205ac08916c6018409e81031d5a27dc05a8b57029a2c4435e86d50e3e1eac1b58ff51c2a0da478a80050c3e0b8458e85df227215bc51b88b711362b3a05ac1031d5a27dc030813d094602245b183b10a2635c451b8369163a02d45ad8d1b06d632ec0028635061239c40dc8a8a816b064408140a187c21c7a044c691020501860818155020602840028ebf13ee02240a18061163a3a340a38f5b0d961eb44c58e43146e075c5ad4089814200140a1806102063afc05a40618052040c05080051d7e27dc59d8061163a396405f8a3680c3040c0508005005201845ad8b3b02c628dc0448691159e2d8c173886682c7040c05080051d7e27dc1d5838d1f22148c0cb86d923661af465f81471dc23cac545809b044e3c2c33a8f8280c32cec081802900c205563488b6280c3040c05080051d7e27dc0308b1d07560e347b88a8b044e055451b87d91316272456786cb0cee0bac3e741559dea40448e0918a81430c5c050814982061a5c59d40a1800a05240aa89f706ca028458e414987aa040c01480a713ee1c2472c8a3702061a445b1814902af1f645674155800a078404b836500c22c720a4c1030d222d8c1d88f7102b22a2a05fc1030d222d8c00b87d90fba2b3c66c8a8a816b27dc081869116c6396451b8525077a02f2050c06116b6059c0814061820606ac32e8dcb111e385c03080a113ee1a5c75f80bf1676356c545847b016a11f43dc40a182061a445b18e59146e14941de8149000a050c3ce8b3b159e005c70a80bd0fb202820a4c1ab0206149c32e8db721ba2d5a0a1c697020503a61c683af03fe1b642cd81de80f73afc09e4059800a053c4fc4029829224b401488ef00f6001402c89411df61caa02cc149125a01ec002805911ba00341b588cc80b3011402c871f197e01ec0028e9d127a144c35e871d0f5a00a44778e5306ea23344a08e5912461a44721894680f7016438f8cbf0bfe016438f8cbf0d7a0524496807b10c6237203dc02911de01145e08ebf12460da44664059808a01ec0a4892d005223bc0228e1505c20164491836906ca23340028ebf11ba022429e88bd0f62390c4a08ef70f964042044c0ef02e601dc0744059829224b41d88e1505c200a447780451cb223341b58005178222cc46e89410a42016431d86830f621eb445e81b91205016654f81430a7900a60a48029125a01644668089062e016c05a890280b3011402c836b0113011400280891d7e00a601488dc811305244968045119a055418486910112251c0c2818b1282197470c890f1ec24054885861f1ce23c720aac8cd124605241b4892c81130524044892c82931a5c02240898112251c78b8cbb0e3a1b6465f874107aa05244a080291c2a23741d28705127a226c409853c82930f541848029071e385446e81b113f614f2044c691008900a6022802900f71a444a34029873601143e983bd0d2e24b403d893d21ba001405083d71d021c7438f801719761eb435e89231e2e196c75b8f2b1eb6063c0c988af046e02242e68029059209ca050c07b127a4374002892d0142240c29e82371136248a050c2e1077a149445e87b10db21da43418f17121e0d3466c892280f724b41de8525008a1f4c2898191128215dc491807b000a43643418eb70c7a0284141814902aa1b2c3cf90b7211d0556170887f217e243a0a4d0d90d0616741cd917707ae3a04313871f0b9a1a6c35e83df0ef23cac25485eb08c61c4a050c0a1120501ee022892d032225042bb8923002e3854170807b119a346c36c8cbb117a1df4481407b86120c6c03d414386120f241d1812b1fae285c317828b04923d3a08ec4a3227a185c6d7408b894617c203dc89b0a79005e184871d11021c7a00aca95002e2824045913903d639644b5814314f604745e089bd0d222a741c783b10a4200545488b110d961af43d6871f1d460f5c31d8a9f0a790056184897103d62f044de814314f61a4454e83b10c6a058c0bb802300f6052475186850c7617d454f81bb0a7a00520a4c903028629ec1c7816d0f6101ee31a807b0c760a2c751906102a904760f58e5912d6050c53d810786d60012045ca6f002e28240f5808b137a003c53d8365000a3afc1b4896a811729bc54a81eb01161b2c3d686911c862a72045ca8b1eb6051c0f0905718f2022c548814d1d1a25aa045ce6703d5005e54a81eb0a46005c4de814314f60ebc083896b0316465c08e86d90dbe001435e8cbf0f6a2c4454891b31e56144c31a814709a612a4389808b03d60ebc29188330d222a7434186851bda3c5431e86410ba215e42318a5a820f005c4de814314f60e3454a81071206055c0a48a6f1f221b640b6c6bd0ca62a2a0abc90314f626f41c6852305b629420a4c1eb0d222a74083890302da005c4de814314f6055c0a4416d802e26f40a18a7b152a07ac170810712060bfc0b6800506ca29bc3488a9d075e0ca470a416d83d605b45378691153e2a7431d855882db07ac7c88cbb0e3a38543488a9c820f050c53d83af002e26f40838a948287) (ReplayFast.packedGroup 6 0x741d78705003e02ec1039197030632ec31d871d00d62a7c0f588b700f102ee0548029027e00741c78171013a19740d880791ec205dc33c81eb0bbe02ec17c878f016604dc7328e1c82ef02a4014813f003a06c403c85af016905c61d283091be6198c29787750b62176c039c3fb00e60cda0b6c0a9005204fc00e83af02ce0c240a79197040e14bc829878d0c12285c03c8fcb03d6051c171885082cf02a4014813f003a0c241018fe5110e08c4046820703d20ebc7a381851f1e053e36c8cbb029739ac0dc83a303d504fe349809d027e3ce4046413f9c5e0be40f58871025b32fc093cd4f011103ae0028003072a15340468167077e1f9c01c81e900f2394c1dc86930d9602740758cbb0f5a149432e820106be0c040968710820b081c054812700ca05a408281e9000a052c0e3834106d6073400e8693027e3fd43e890b9013a18ec31386230f621d1c29086830cfe138c0a783bb0b9a167c2f9835904262fba082c1c7040e041404685651fc50416093806502d2018c0f480a9000a052c1038105030a05b486e86930b9204fc85c801f013a18ec3ca87470a4223c20b6c0a902cf00140b2c36b0039041609381e9020a0a8c34c410580ca05a40548005040e053c3d886bd0209053e0a7863b0d260274290882f0d060eec03c414f829604fe4488ff4824f07a4054800502960dac00e83bf0d2603ac85c86c71c0e06140e84105800a210c04440eda2be059c0b68b9281d707a404e808d000a049c103403987820bd41ee837d10f1003e0228039091a127c25190410a62124c0768009001e0f0c1e6837906fe009c09e8793020a371c334866d027e42840b8817d01d601c2082ce271a5a3f0201cc039001e081401380e59b3e04f201cc045001e193410280e501da0f0c1e683790066010401c8e2709ee0414336842a820b14c4737810481db03b402285310926115c0e440ed801e08142b084b72249003e007864f001e14c41078492812b1d2c16180a313c901660ea81a1139d003e02286191df6001c680817f1a2e011404a85310416364c3268f3b02ca009c09e8059001e05dc1d289790a7a0bfc2a980ed029e19bc6e690ca82ef01143268f3b1a0204160138170801f003c1ce839f02fa20642a980c502ee2e7c0828a7e82ef031478e88d917410166298820b1e7605940c38027008a1934411800720721db401b813d02ee04f402c8be8830f009c09e81870cde01c4020842a830f3bec0038d0102fe345c02280950a62082c6c9847706fa0dec2a38511221213ac30d802f0bba154c0a882ab04c505fe02285310416364c23b817f0906144427585c30ce103b609e8171074a25e429e82ff029e37344008c311e3a22348df862901d9053e618888d17ca053c8df417f89060594022864d0aa20ff404a85311b2611dc79d8d01000e00241be8027027a18543ea86970d6205dc0b84165808a06546c984771b4d04fe5e68041236d025602280951b250166002814b00b104163a588d8812b064c3838095020903d6038813c81d700dc1f34095808a11dc0ca84a301d604fc0d7856101ea127c0da81b7004e1a5c0b28d170b5615442ad817907fa02540b8842b04aa063a0b8c13d169e24cc0c88b2d13e22b140a6817082cb0e0c0cc849f0946208c81c8035033a00d401b8697027a05dc5f483e7187a05941f8813d04c226742a9853d02fe061c5d4419d866a20645f44199827a2e140cc817d03850666256866f198106562898d8283271864022419193ea2ccc3fa8ac8831f40e4706418791620dac0b9417f9e3a232c5f84105808a1a5c082413f8a2a25e47e04105808a18640228d930a62193c32690491e763bec6808385004e04f409f85a509e21b5c5d6810502fe05da000c5a3000105de038848b0cde0f9a082c13d020a01c401a848b0cde061a082c5a5175a0cac09d86710b56041209fc0450a62082c6c984770c9e19348248f3b1a020e14013813f09d6093c2888513175a08b40bb8105067619ac0c3cc1517d2314c2cc84e8820b373413182ff0506311c5c28c15187a04146104177975a05dc0bfcdcd097905de19d866b07cd05d60078698808b3bec013813d008a0d9c0e74045800a009c101804501ca346479c801d06d2073a022c0a9008905ce59a80a513cd03c66a283ff006e076a013d13d065a06947b48efb1dee009c0ee81d901d603c40a3821d0f9600cc3a98ed302ea023c6a28669005205cc0bb817101120e6c05281e30daa1eac436417782fe05dc559417f95422aec55c8ab70c5202941f88bbc82ef0d940ca417383ca27b20b8c38d0d9a21ca0b6c421172d059e21685ee82c7141c707415d8c1a153a0abc3791f7505560aa8c190af6303a0aac57f0afa310a0a9c3af10a103a629280e882a30a946fd41498a121e8a0a1ce171ab5040e1cd8089044607ac78a8271015a1ea40a88220817f07a405f8ae505f602ec72f40bf8d26027429283bd073a3acc03c808903d207ac1cc8d4f04e21e7c3d587190f5a1a0c482834713c102260a4806182ae001405f89f701122d8c0308e4916ad0186030813d02862d6c0aa8acf017e27dc05a802902061f640a98a3682af01841b5813c82ab05540448b6302862d6c030813d06d615dc002889b163905566808a368287040c030813d0d220dac5b18005142602fc4fb80b5005222cc0d88157146d)) (q (ReplayFast.packedGroup 6 0x4f2026c36b1325010e01480178006128c05a867d0086000c0268a31002e36ba026c11d0005010e4c98003009a28c41b48b1706d6001444d804315910136001852b0be22d3c0268b511df627ca026c4ab015e44e458b4043871e09ec09e804313ea145403581f5048e345438e88b71509010e29283af071e1dcc0f381cb03fe32ec0dc8a84802f058c28285150a2627d400b917d150a2d3c5aa90dd1ece0014365879f00863cac2358f14802f14544fa917d0a260ebc1c78a85169e2d545a890dd0aee001458b8cd90746005c564889f0099011646a874b13a500e64a48914805b1b9446888ea802739e475f8012803f10048ea83fe803b14543b681f32072013c6ca4003805a073c00e800306ce080a00ec005003202a4014801d073a1a4c04e8d7506fe0f0c0468f170db239ac05f401d8006080c01681cf030a06240c6808d03fa081a00cc02d039e000c10183690039000e00f80450052000c1798078800700b40e78039003a0114014801f05f207ac0018019043e44dc046805b03d2137c04480ab040d016e0228029003e00e417c801d03d6022411181bc808b0064349805a803f00e402d80290072007400f81e900d20114002838f005a073c1d58fdd1eb63cac0a3809b048a07ac05680b480d3006489b8039003e02340f48045000a007400c807d051201a403c82e3017501a601681cf01be07ac3be8cbb1f22081c6ef90530ae5007e02280051e9a3924758801f0112088c2a980b71f3e05a41ff80c0808b00e400e802d019d00e63498019808a00a401c805b01fe006202dc02d039e016c00e4019813a00641038045001a024401c8079079a00b40e780291c861ec465f86bd03d2384469c83dd000a07ac1c380a30cee0c9c0f14039813a00641038091005a073c72187b10d3201a401681cf21a23a5c1cf8038812300b40e78577011901a602280290032081c00681e9073600b40e7809d1c861ec465f86770c3e1a641ec83db00d2340c0f540698d7a0edc13880a30c261bd40f18f7d0009011605d802d039e027400c82070a6e022200cc699013a006403c8045065a0234292802d039e0edc75480ff086a3acc69c837d00d21e7c65d87ad0d0a17d406c8e4480d3088c0494045803201e401681cf013a0edc0148045065a02342928069003a03fc1e087e703d2080436c86bd217a053a022c029003201e404e802d039e0114046809105c203f405480050d320f043f381e9072609bc0694091808a023401681cf076e02441b78097003a114c1eb409786de0114046802900f200b40e780ff07821f9c0f4826f0d96194c0444091811a00a403c802d039e0edc034801d01fe0f043f381e9015200141818393217a13f40f54069805a073c02dc0a9012d006602d801900520344058401980b601a400c81eb073209c401681cf0112088c6a787a70f3e1bec87b8297000a02b426f81e880d300640f5809d05c600741628f69011a3adc3d88cbf0032049c0f5405b805a073c04e83b70122016c0228019011a07ac171801d00fa07740348185000a0c7c5e2405b80520b9c02d801c817700640f540b1804e0232048c0910d31025e1b2800481230274022808d005a073c1db805b003207ac1388069000a184c3d886d90e023d7c1668bc480d3137c1ce810303d1016e01480a90052011415e812f000a0e5401681cf1baa016c00f870f03d500e6002861303d500b604b80290072007405d808d00d200141c480b1040e00b40488078816300e404b8069017a02c40d5852d0cba308c32c8e171e323ba40198320817b01a401c801d027e001204bc069000a00e404b81650405025e05d808d012e148c39a8206812f02f404b81e900d2000c05d808d007200741d780050cae202c217801f1d3a1e7c65d81ff040206140658361048e01f43468128817b025c0f48039003a02ec0468069000a0274217801f1d3a18a43cf8f61019a01e204bc0bb011a00e400e8069000a07841b590dd012e080c611801e807302ec0468069077e041400180390fce01e40f483b90d26027429280eb017a080a075c0bb011a1a4c04e8525020a00e403c83b9077e01a400187e703d2001407581850cc904161df80bb011a01a40028029020a080c0a581e9113a003402d82e101fe08cc0f580d107720e441728271013a3ae429783010bea0b3a0a5c029077e02ec0468069000a087c349809d029601e407f90bf217a1b2c0a7cee103d5052e1c989df01a20b9468f86d91caa32fc2fb85f91e2a37b42bc879b0c461a72082c0290176023403480050d26027408281e91ca61b2c7618cbb13be01e2082c0290d2602740348005072a0efc05d808d020a0b9461281ea820b0e841df80ff07b902ee05d8693003a01a40028105027f0dac10141059fca02ee05d8ccb040502ee0ba913900523bec0824097803a0ebc103800503d2025c8d8820280d302a4014806903d208c410180bb22720232034c0a9005204fc00e830900d202341d780bb029e052c0b3809d0a4a3c5c32d8f5f0d0a061431d8e191c3a01e41bc82c51cd61c7c70a4069815200a409f801d0612408c103806900f233640b64069815200a409f801d06120eb40a581710c76195c034809c82e338040d981ad015200a409f801d0da605b60f5917d0169052e3d887ad029502ee0548029027e02ec0f4816d0d3102ee0548029027e) (ReplayFast.packedGroup 6 0x1c018821a81ab07345fc40d38b160a7a068cea51e5502f60388028803300640d58013217646f46d3851308e6139a009c0191e32196403b81ab01e21cd429681c70682372c447865d1da602f47018ec904a2096477481430d2e19c423d8013030234cc18b83fb070217742a9828300df30f460a8d291e45004e009806e8033006408983bf07ba0dec47d40bd84aa223a01ec03d026502b606e91210c990286264848480ff0ae42c4815080f70054099407181a20222030cf2f0009017623c8bc680b30de4725404b970a30f405e8c46804332145ca80bd191d00560018529094617c400a802100960bf45a24021808600540258b65009602b400a8a4101d60084170838f07ae1c7c35e8a2d13f9012e17e804b05f229ec07589ed22fa0222025c0031d5a0e3c056804300060b8402580590a2601748b58a490e3d017652380a11c29016602582f9004202b4170808922fa2824548814d02a5012e17c838f015a0b844de89ad22d604b438f401580b2000c02581210ede005417c88a48097136402580210316018402e40158096136401082f9024a03548cb80150db21af4781808880c30084056806117f2071c02f8d8d00e1018600184a509f1017602c80210096062c26c81c7015a01fc023806100f606fc184825d00e219bc3368d8d2316017203fc003094601fc04685a9178e301460480cf16f101fe08d800280f7301c60480c116f1016607582fd0042012c0018107094614a42f889ed05fa008402c818b0a46000c8d98f5b077a1b3c03d874303821a445a1407b85fa010c578404b809602b407589ac80970084056807b009601fc0a3814d147218d4010833b04b601c203fc2f3015a000c1708f5b0d7a1c7c70a8691234101ee05680fb14720d3c002404b815a0bf4517402180960084001807b027a01f4666807f00063a340a38cc70a0201f4666865901a61e5c07180e88043000c348813d009603d403e80030cb23ab401040f5800603d4733807f000503d603e8003024e03ec25180f4824f000c03e8659198e399c3ac807d01261e5c09280e88237399c44c40fb9cce000a02bcdaf0005012e025813d00fa015c05681dd0126017c0f84057809604f403e8003015a07740498139038a015c02387568097012c09e40e99a8a03a2071c0ad05f20b8409280e302a60352025c047009503a65cc8c89017a324a025c2f90006154c021807d03ba0614049852709b20bcc6d385a102c6012c03f8d4501ea0974336866f01d2318464b80fb171e2e340008b9a81f7033c64440e980fa02b417c812501c6035407480fa81eb024c6a2808c81d73ab400140ad81ea0be404480eb027a01f47468cf50736051c00a80ad22f6078a075c003094644e404480f5000614ac17085f1025202b4075917f024e1af41b4811b0e3e385459540eb81ea02240568d0105fa0b845608b41024a09c40754127824e3cf2094d13905fa0be43798a7a824f000c29585f101120be404088bb111103d617c8127137a03d400185151b4a0052093c12705fa27b468089cb0b5e0222093c00301ea37ba092c2fd05f229ec2f48088823f388445d8132808b0464022410980b630f2070c54701c2314a05fc109017e30fc05c8c48817f033405f8c38823b14540014109988a30ec05d8c4e820b31f463a80bb18ed040e4f3817307361ae4329400d801a08ca07fcc9d0176323207cc32b030102d6001804d01f20b84680853d004e08cc05a82a3033639647ef86c11f92158205acd01009a03e429e80031cb202d417080ff02060b9c04b8893117a1ec2081cd01009a03fc0018e59016a27b45898b4b1c861ec407c853d05c222f207fc0031cb2340407f82e7000a0d9455940ff8006396402680b513da2c4c0028811169503f60f38ff50d96187c3d690b30ce103d600185150a56049408f8e4680ff172403f40ed8a4e144c25791b709a2163c33480930dda03b2079c529000503b620084031702024a075c14d021100b6062802c81bf037c62940e1987a033462640df988e02ec61e40dda35e127c4ba40d9806e0ffc06bc5131b01034e39680dd0f71024617c8090813b027411940178862005a068c499002d033e2148016819b109c00b40c7884a005a060c423002d02fe2108016817b107c00b40bb883a005a05cc41b002d02de204801680eb02e403a40b581f2031a053c0f9014d02c683f80e0815f14543b68033199d02ae5a0800521ba27b2054c4d5087e077a051c2270aa501a6034800280ff129403f81dd23c21a44030844b0b2601042668d250ce213bc0bd8359100502760798bf8812f2e1c4f6406580ca005a016c553005a038c5d94045900201c201cc0390089024e0ef80f4812308646b5408d81ae112c00b407988ca0222035c50f096e2fac011406980aa11cc0ca841680b3071c02c405d80ba0d72030c44901da005a02dc3f1002f013400b8b32809b1a5c00140478946000a00bc01700871a44001401796aa010c00b8a848087010c7de8060802f005c4fa80430762000c026822700b62c5c5e08cd906123d0c8178e7102be187c80a90670f3e0b8417380471422091c68a405b80060f5400b89f50026016a026c04d15e9005e026801707620f5400283a3044e2f841708f290d6a0a52026c043071201341b28b171462149416d90ed1591013602680031cb20d9458b405b86d2))) (q (q (ReplayFast.packedGroup 6 0x15d2012c02f019600940b68df900f23152012c025006a10f426c825f005600dc63340398abe022201bc66f0cda322c0008c8c806b032c023814a804b032c012402b805600be0238c4c805730f40668c530196009412c8c20804b011c01b402397ae2f6405c8bda803f159437340178a7a0bfc082400f8046012c386802b001e037c336802f0139004e27b866d01bd003e02580510046208c0158025020e1c34718800f00260214005879108ee000c25c84d50cde037a009c00f0046012c4118025020e38c400985810cde02a42f685d50c86000a009c04b00561c3406f400f8046012c01580250226041c0268043001e208c0768013033e1c3400b8553021e40440e38051030a018c0bc80770b7600e407885ed102a032c09185671a2e00d4130825b003d00d605883d31c1203b405e855319fa44c436b8387097e28e40fd86dd19761aec38e808900520444052810310e611b2007c04b00561c34007825901bd003e012804b00a220e40118085006a154c386802b007a00ec00586af133a19b46fc8379001e0d746ac403d84c2037a015c0250226008c025870d02f2101c09a801700ba01546e680e4804b012c3868139004a19b40704025809604e438680e1004602f4025806900aa05e409a802b010a00d460980250b0219bc12c85ed0b9600f2034c04b0e1a01ba025c023017a154c0498e33009602342c0866d0cde37e42f685cb012638cc0108069029202340798139081a04740158e17109203240be80250452283460982570079012e0498e3302f2044c025805d03ba04f406a8b84808b2e140638c468047011c039802301e601c402b80e102c619b427a806a80470134021817900e601c45e3805701c2160401180e700d9008e0bc801500ae04046f280cb0aa6054c03880f301162f1c015813d012213bc02f81850166177c0228133004644c40be867104be267403a83871cca02c425f818281233404080816480e701c4037c06f017d01c6004878680df37e40b94023874640848a1802280db17b46e98be6807b326c64c8c6f0b4600f2024c129024e2d22010c02100922e4405c8b9280d7005421e8859026101a609381388093008406080cf1901007e07f804917e631b400f8c66809302ec6348bf718e2007e19188a08033005c0418077003e01c41ff40178122012400b8077025201f40e380190506043c035806908e611e427381d906420c5c1138c5b10c201ba034c01700d101ae08980908093020c03b804901ad00e60948ae909d60aea00cc07d009a006405380288033154c03e8083009a0064062803908ae180417f853d020a11ec23e841319fe06ec75a838306fa044c273867100e6430201cc07d010600640368077004627140628baf007200a404a8365028101a604180de8093020c09484af02ea074c6db85b300d100be33684f6802f09641308091002e0af4074866d183a316c26c834b0b4608f437887510c9218343378c4a802f005c2e385c304c20134021825904be0244036807702521364089866d0cde03d462d815d20be008c00184b5005e01ac02481bb08f6307460880011895012603e85c7096a00bc13f82590106006402480990696058401482e7156502666938c1c809309640418019038e032c77b809907a6154c15786d7062e0124610406b981a306c0008c34802f19bc00b40498092373a00bcc43014604a42ef8091010601b433680f5000601dc03185b9092a005c39787390aa60224238809b00d611f461c40a38b8e170c12c825f012201b403b812909b2044c33680f520be008c00184b5005e06ec23d8c6518d600046414091810601f405e8c4c810f0bac3934071895e04a41438145043900fe1c6916a8057051c015813902ee00fc04681d3112a038201fc55300860134015814702c605c42c0866d0bda050c6d185d7033e06ac038803f055a03e40438ae880e319b40a1819f0056074c0b181291b46051c0a4817100e233140c0807b0b0217b42b18df90aa615b407b82eb16fa00a2038c66d0286067c01581d302c604a4278805f0aa605ac1d180910052051c0bb900100e23132015c02b0cde051c0ef80d3027202b407040878c020f4a015c02b01460cea015c1df03b2051c06981710aa60a0c898817f0b0237e412f85ed0ac615b403b8261011e2ba40438155175e30f46268c2d182a042c233802a830728e48b681fa82ff051c09c81df01a603840ef81d9028e034c22184ef0ce203c476b41778082348a06bce25095e074c06b40038482000a070c0e1000503b6076800281af035c00140d981b2000a0bac5bd000502be057800282e735ec001401f803e000a0b8c5a10005007600e80028287050c0014115822a000a0b1c163000505260a4800282db1ee400140ef81de000a053c0a7000505a6326800282cf302c00141238246000a0b2c7f30005057e2d2800282bb2f3400141539cf2000a0a8c7650005053e3b6800282971d5c00141479b4e000a09fc405000504e66ad8002825f35c4001412d8be2000a094c5270005049e2898002824b14ac0014121893e000a08dc5490005044e2a38002820f151400140fb830a051c0e581d90279022e045800281eb11cc6e340f18b02162433840ad815a000a074c47b05b1038e67783ec81bb46bc001403d842215f40ae8e1e806f00540984009802a00dc01e40078012) (ReplayFast.packedGroup 5 0x1b543d586bd0e3e1b2c3d68cbb014a013401f87dd05c2007418685251e2e196c75b90bf102e03ec06585f514de00ec688825300b1007601f82e1004605646f68b2b0033187c1b280608023340402189ad002204f450180151f7a26f41b48013a1da2782008c0431406000c0c2838f0017005478b86df0f6a1b6465f8525075e1464015400781ba00540798001006e04f40058013004200a400391c3010a0074008805500a60144012800f008604b400c801f0eaa45a426384cd0aaa154423a867102f61d7c7e080e305962862014c0450029004e0008015006e051c0148049006211cc3368034801703cc0008015006e00f406e81670236011c005843b010a01440094047802a0374022c037027a01945c2403d807a037400a8001006e04f40108065003e28e400e8b84807b03740b3803c803f0054000806503f2062c5c2801f17f100f6084808880770e3c07e400d801a41ba018c0311bb500e61138cd08017001c0054037809a029a001c00303b900ce0d390eb1a0d00a60938d828047000401180288063049c23c815e802b00040144009877a0452000c001008e002467b8081000100260238043000203cc09680091a4a005421c814b02e6039c6c54015808e0024079812d1a4a16142c9801504d9002e0058031015d008e54e82e91695006609e8001003e037c12c80190cda0d8200cc0010466037c12c825f04c206fc0118c07180a30045fd8bff016e15fc00c86ef0dd6386c7918ba30506441a00cc001047e36f415e8bc2802f074c001400d80be071409780ef027e362c2b08de48007020c03e8017006e101c02a8019001a16dc09a875906c615742a880f306c2010c33881d90066028401c8639000604b201cc13b009a056c19983310a02099404382ff07a616ec14e807e806f00dc336807d09ee027201bc0df0b220ffc690840102de163c62c8c15064a001200bcec70f2604941058379002e04740878fbe802f1e4c0478083009a04947a9820b001e009c119801705fe096c0ab4017801e07643c9804f024a3d4c1058ccb009a04dc29e801719fe093c0334017809a14f426c80170cda10f40334017809a09946908eff002e0d8c3384035808a314a017c2e715c1007600e80331046470c3c9402b8fb2442c80a8dab0ff23a8a012ce350186053a011c09f164e062451f402181d608ca001c473000500060798001008e0054096811e8003011c00a802f02c60004010813100f601ac094866d09ea2004049400180020464023802a8003011c0178025004601ac12f866f09b22f4412c866d17ba2f4c0008bde805f038402b402b801e00e2012c047005608ec01280150196)) (q (ReplayFast.packedGroup 4 0x3f444fc4003804e022400d81210006328400b8cf68007332c09380030336328400b8041001a3a7a00dc001024e141c05e805b022632146a280d9012500460898c4c801f047401289ac800f000404480dd017a010c026800700220084007802b003600a44e0402b805e0052014c0f3002a006c1d482910542083200dc0151fa2280a007c0150002001c026804301ba02240088021001e008c01289ad1f7a26f44e580971aa245dc38e871f0e42187c3d686bd0d7600a40138ccb003608ca014c001002a02f4007813d00ca045c1b5809b00720012012c0150fb2272a011c01507621fd47da8fd10d961b54170810d19761eac6f6861f1e5e00141b5813d016a000c5d28a18804300544f68b4b004207e400fcd1f003d008607980150002029405e800f023628bc5608ebd20ae0eec53d86cb0da21b543d686bb0f5637b430f802105c202d4797813d015601945d586850d02148431d80310465008600a80f30002415c36587ad014a02f43c580d101960194106813d0792009c1828b128023010c02682bd1a0200444f6801f802a1f7c82b887d169628bc2f085e50d961b5429283bd0f5a1eac3428683186e37b2008c0011a02037400780430022007c0168a47003300547da86d50f561af438f838d20d60b840ac8ded003228a200fc0151f6a) (q (ReplayFast.packedGroup 3 0x3e6c0198a28802300040084017802a03cc00080890a0e04747da86cb0daa3d9c3d5802d1432442c2ef8018801b0054044811d057a1fd40078a02800b00544f68b4b003e28ba001c015000202240938507023a3404001813d001a00144f68b4b158202ac82b917d029a0eec3658a7b1fea1eb430f812b162641ec1198017002302f4008401782d21e946d44005802a00046808003027a022408e8017012e280c4e58e1522ee3af41b5871f0c3e26f400286bd02560da406d4017802a003404487f5029a2b843e885df0045003600a8089024e04745a08ad30fea27e2001c0151a020224093811d199602d400180b11682) (ReplayFast.packedGroup 2 0x9a001c0218015011204740018005001a00440008a03148e2b847da87df0d7a1b542ef871f0f560072000c01500020484044811d002e003c4d6838f1f7a002400589bd0466065c0094017800200541d880891f6a3f443658cbb0f5a005c11985211c861a142fa81510196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29568 : (runProg 6 (evenMask 217) (s29568,get4 s29568 0) p29568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h44 h46 h56 h62 h64 h80 h84 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u28 := (R (R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have good : Claims4 f s29568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4146,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z5183 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1761 u102 102),(R (R Z7336 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u84 Z186 84),(R (R Z4539 u56 56) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1091,Z5466,Z1091,Z1091⟩,⟨(R u103 Z2015 103),(R (R Z7734 u44 44) u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z359,Z4808,Z359,Z359⟩,⟨Z1254,(R (R Z5639 u56 56) u120 120),Z1254,Z1254⟩,(R u45 Z2306 45),Z3538⟩,⟨⟨Z510,(R Z4993 u102 102),Z510,Z510⟩,⟨(R u93 Z1490 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2549 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4239 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R (R Z5243 u56 56) u120 120),Z883,Z883⟩,⟨Z1824,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z1824,Z1824⟩,(R u62 Z2952 62)⟩,⟨⟨Z258,Z4656,Z258,Z258⟩,⟨Z1133,Z5510,Z1133,Z1133⟩,(R u103 Z2063 103),Z3325⟩,⟨⟨Z391,Z4842,Z391,Z391⟩,⟨Z1317,Z5687,Z1317,Z1317⟩,(R u45 Z2394 45),Z3617⟩,⟨⟨Z543,Z5046,Z543,Z543⟩,⟨(R u93 Z1529 93),Z6912,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2589 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4380,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z960 u20 20),Z5302,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1863,(R (R Z7448 u16 16) u80 80),Z1863,Z1863⟩,Z3016⟩,⟨⟨(R Z295 u102 102),(R (R Z4720 u56 56) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1154,(R (R Z5538 u56 56) u120 120),Z1154,Z1154⟩,(R (R Z2157 u44 44) u46 46),Z3417⟩,⟨⟨(R u65 Z447 65),(R (R Z4890 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,(R (R Z5734 u56 56) u120 120),Z1360,Z1360⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3708⟩,⟨⟨Z562,Z5102,Z562,Z562⟩,⟨(R u93 Z1581 93),(R (R Z7017 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u124 Z2662 124),Z3995⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4454 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1034 84),Z5442,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1931,(R (R Z7481 u16 16) u80 80),Z1931,Z1931⟩,Z3043⟩,⟨⟨(R u103 Z333 103),Z4769,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1201,(R (R Z5583 u56 56) u120 120),Z1201,Z1201⟩,(R Z2212 u44 44),Z3467⟩,⟨⟨Z492,Z4952,Z492,Z492⟩,⟨(R Z1410 u92 92),(R Z5810 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2514 113),Z3761⟩,⟨⟨Z671,(R (R Z5134 u56 56) u120 120),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7188 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u62 Z2742 62),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4174 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R Z5218 u56 56) u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1773,(R (R Z7370 u44 44) u108 108),Z1773,Z1773⟩,(R u103 Z2833 103)⟩,⟨⟨(R u1 Z195 1),Z4568,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,(R Z5475 u102 102),Z1105,Z1105⟩,⟨(R u103 Z2024 103),(R (R Z7749 u44 44) u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u128 Z3242 128)⟩,⟨⟨Z366,(R Z4817 u102 102),Z366,Z366⟩,⟨(R u93 Z1281 93),Z5653,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2315 109),Z3560⟩,⟨⟨Z518,Z5005,Z518,Z518⟩,⟨(R u29 Z1501 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2553 113),Z3843⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4318,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z921 84),(R (R Z5254 u56 56) u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1831,(R (R Z7425 u16 16) u80 80),Z1831,Z1831⟩,(R u62 Z2965 62)⟩,⟨⟨Z265,Z4670,Z265,Z265⟩,⟨Z1138,Z5521,Z1138,Z1138⟩,Z2083,Z3333⟩,⟨⟨(R Z400 u80 80),Z4852,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1327,(R (R Z5698 u56 56) u120 120),Z1327,Z1327⟩,(R u109 (R u103 Z2410 103) 109),Z3642⟩,⟨⟨Z547,(R Z5064 u102 102),Z547,Z547⟩,⟨Z1553,(R (R Z6934 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2604 113),Z3878⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4406 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z971 84),Z5419,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1869 u108 108),(R (R Z7455 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z299 u102 102),Z4739,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1164,(R (R Z5547 u56 56) u120 120),Z1164,Z1164⟩,Z2172,Z3434⟩,⟨⟨Z465,Z4906,Z465,Z465⟩,⟨(R u28 Z1368 28),Z5746,(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R (R Z2483 u80 80) u108 108),Z3719⟩,⟨⟨Z567,Z5110,Z567,Z567⟩,⟨(R u93 Z1591 93),(R (R Z7074 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 (R u84 Z2674 84) 124),Z4003⟩⟩,⟨⟨⟨Z172,Z4467,Z172,Z172⟩,⟨(R (R u84 Z1039 84) u92 92),Z5447,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1940,(R (R Z7546 u44 44) u108 108),Z1940,Z1940⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z340,Z4773,Z340,Z340⟩,⟨Z1215,(R Z5599 u102 102),Z1215,Z1215⟩,Z2230,Z3495⟩,⟨⟨Z498,(R Z4957 u102 102),Z498,Z498⟩,⟨(R u28 Z1419 28),(R (R Z5849 u56 56) u120 120),(R u28 Z1419 28),(R u28 Z1419 28)⟩,(R u113 Z2518 113),Z3765⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z5142,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u62 Z2754 62),(R Z4085 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4195,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5225,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1798 103),(R (R Z7402 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u49 Z2907 49)⟩,⟨⟨(R u65 Z226 65),(R Z4596 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,(R (R Z5490 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u103 Z2028 103),(R (R Z7776 u44 44) u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R Z375 u16 16),Z4825,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1293 93),Z5658,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3589⟩,⟨⟨Z525,Z5014,Z525,Z525⟩,⟨(R u29 Z1505 29),(R (R Z6841 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2557 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4352,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z925 84),(R (R Z5273 u56 56) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1841,(R (R Z7429 u16 16) u80 80),Z1841,Z1841⟩,(R u124 Z2986 124)⟩,⟨⟨Z275,(R (R Z4680 u56 56) u120 120),Z275,Z275⟩,⟨Z1142,Z5527,Z1142,Z1142⟩,(R u109 Z2115 109),Z3375⟩,⟨⟨(R Z404 u80 80),(R Z4859 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1352,Z5711,Z1352,Z1352⟩,(R u109 Z2421 109),Z3654⟩,⟨⟨Z554,Z5088,Z554,Z554⟩,⟨(R u29 Z1557 29),(R (R Z6940 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2614 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4422,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1018 84),(R (R Z5427 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z1880 45),(R (R Z7463 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u124 Z3029 124)⟩,⟨⟨Z308,Z4751,Z308,Z308⟩,⟨Z1173,Z5567,Z1173,Z1173⟩,(R Z2184 u108 108),Z3455⟩,⟨⟨Z476,Z4920,Z476,Z476⟩,⟨Z1380,(R (R Z5775 u56 56) u120 120),Z1380,Z1380⟩,(R u113 Z2506 113),Z3737⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5117,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1595 93),(R (R Z7088 u44 44) u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2693 49),Z4032⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4499 u56 56) u120 120),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1044 29),Z5453,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1950 u46 46),(R (R Z7612 u44 44) u108 108),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R u103 Z344 103),Z4783,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1232 84),Z5607,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R Z2236 u108 108),Z3503⟩,⟨⟨Z502,Z4974,Z502,Z502⟩,⟨(R u29 Z1473 29),(R (R Z5865 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2523 49),Z3773⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5148 u102 102),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1723,Z7233,Z1723,Z1723⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z4105 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4210,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5231 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,(R (R Z7408 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z244 u77 77),(R (R (R Z4606 u56 56) u102 102) u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1120,(R (R Z5499 u56 56) u120 120),Z1120,Z1120⟩,⟨Z2043,(R (R Z7800 u44 44) u108 108),Z2043,Z2043⟩,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨Z380,(R (R Z4834 u56 56) u120 120),Z380,Z380⟩,⟨(R u28 Z1310 28),(R Z5673 u102 102),(R u28 Z1310 28),(R u28 Z1310 28)⟩,Z2382,Z3596⟩,⟨⟨Z536,(R Z5028 u102 102),Z536,Z536⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6864 u44 44) u108 108),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2578 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4356 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,(R (R Z5294 u56 56) u120 120),Z934,Z934⟩,⟨Z1848,(R (R Z7444 u16 16) u80 80),Z1848,Z1848⟩,(R Z2997 u126 126)⟩,⟨⟨Z285,(R (R Z4695 u56 56) u120 120),Z285,Z285⟩,⟨Z1146,(R Z5533 u102 102),Z1146,Z1146⟩,Z2133,Z3393⟩,⟨⟨(R u65 Z434 65),(R Z4875 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u92 92),(R Z5720 u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2435,Z3672⟩,⟨⟨Z558,(R Z5093 u102 102),Z558,Z558⟩,⟨(R u29 Z1567 29),Z6979,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2628,Z3974⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4446,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1025 84),(R Z5434 u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1917 109),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z3033 124)⟩,⟨⟨Z328,Z4758,Z328,Z328⟩,⟨Z1197,(R (R Z5573 u56 56) u120 120),Z1197,Z1197⟩,Z2189,Z3462⟩,⟨⟨Z486,(R Z4928 u102 102),Z486,Z486⟩,⟨Z1406,(R Z5801 u102 102),Z1406,Z1406⟩,(R u113 Z2510 113),Z3756⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z5129 u102 102),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u128 Z1641 128),(R (R Z7138 u44 44) u108 108),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u113 Z2719 113),(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,Z4526,Z182,Z182⟩,⟨(R u93 Z1077 93),Z5459,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2008 103),Z7662,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z353,Z4802,Z353,Z353⟩,⟨(R u84 Z1239 84),(R Z5620 u102 102),(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R Z2240 u108 108),Z3528⟩,⟨⟨Z506,Z4981,Z506,Z506⟩,⟨(R u93 Z1484 93),(R (R Z6772 u44 44) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2527 49),Z3810⟩,⟨⟨Z724,(R (R Z5174 u56 56) u120 120),Z724,Z724⟩,⟨Z1753,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z1753,Z1753⟩,Z2805,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4154 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z750 u13 13),(R (R Z5189 u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1762,Z7338,Z1762,Z1762⟩,(R u103 Z2830 103)⟩,⟨⟨(R u84 Z187 84),(R (R Z4540 u56 56) u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1095,Z5467,Z1095,Z1095⟩,⟨(R u103 Z2016 103),Z7739,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z360,(R (R Z4809 u56 56) u120 120),Z360,Z360⟩,⟨(R u29 Z1255 29),Z5642,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z3540⟩,⟨⟨Z511,Z4997,Z511,Z511⟩,⟨(R u93 Z1493 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2550 113),Z3824⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4240 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z906 u20 20),Z5246,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1825,(R (R Z7418 u16 16) u80 80),Z1825,Z1825⟩,(R u62 Z2953 62)⟩,⟨⟨Z261,(R (R Z4657 u56 56) u120 120),Z261,Z261⟩,⟨Z1135,(R Z5512 u102 102),Z1135,Z1135⟩,(R u103 Z2065 103),Z3327⟩,⟨⟨Z392,(R (R Z4845 u56 56) u120 120),Z392,Z392⟩,⟨(R u28 Z1321 28),(R (R Z5689 u56 56) u120 120),(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u45 Z2395 45),Z3618⟩,⟨⟨Z544,(R (R Z5047 u56 56) u120 120),Z544,Z544⟩,⟨(R u93 Z1531 93),(R (R Z6925 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2590 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4394,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z967 84),(R (R Z5303 u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1865 u108 108),(R (R Z7450 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3017⟩,⟨⟨(R Z296 u102 102),Z4733,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1155,Z5541,Z1155,Z1155⟩,(R (R Z2158 u44 44) u46 46),Z3424⟩,⟨⟨(R u65 Z452 65),(R (R Z4894 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1362 28),Z5737,(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3710⟩,⟨⟨Z563,Z5103,Z563,Z563⟩,⟨(R u93 Z1582 93),(R (R Z7061 u44 44) u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u124 (R u84 Z2663 84) 124),Z3998⟩⟩,⟨⟨⟨Z141,(R (R Z4455 u56 56) u120 120),Z141,Z141⟩,⟨(R (R u84 Z1036 84) u92 92),Z5443,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1934,Z7509,Z1934,Z1934⟩,Z3044⟩,⟨⟨Z334,Z4770,Z334,Z334⟩,⟨Z1203,(R (R Z5594 u56 56) u120 120),Z1203,Z1203⟩,(R Z2214 u44 44),Z3488⟩,⟨⟨Z495,Z4953,Z495,Z495⟩,⟨(R Z1411 u92 92),(R (R (R Z5813 u56 56) u102 102) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2515 113),Z3762⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5137,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7189 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u62 Z2743 62),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4175 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z5221,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1786 u39 39),(R (R Z7398 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R Z2835 u120 120)⟩,⟨⟨(R u1 Z201 1),(R (R Z4575 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1107,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1107,Z1107⟩,⟨(R u103 Z2025 103),(R (R Z7751 u44 44) u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u128 Z3243 128)⟩,⟨⟨Z369,Z4819,Z369,Z369⟩,⟨(R u93 Z1286 93),(R Z5654 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2318 109),Z3575⟩,⟨⟨Z519,Z5007,Z519,Z519⟩,⟨(R u29 Z1502 29),(R (R Z6790 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2554 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z922 84),(R Z5259 u102 102),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1834,(R (R Z7426 u16 16) u80 80),Z1834,Z1834⟩,(R Z2970 u60 60)⟩,⟨⟨Z266,Z4671,Z266,Z266⟩,⟨Z1139,(R Z5523 u102 102),Z1139,Z1139⟩,(R u45 Z2084 45),Z3337⟩,⟨⟨(R Z401 u80 80),Z4854,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1341,(R (R Z5704 u56 56) u120 120),Z1341,Z1341⟩,(R u109 Z2412 109),Z3649⟩,⟨⟨Z548,Z5068,Z548,Z548⟩,⟨(R u29 Z1554 29),(R (R Z6937 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2605 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4407 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z979,(R Z5422 u102 102),Z979,Z979⟩,⟨(R Z1870 u108 108),(R (R Z7458 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z3024 u60 60)⟩,⟨⟨Z300,Z4744,Z300,Z300⟩,⟨Z1167,(R Z5552 u102 102),Z1167,Z1167⟩,Z2180,Z3451⟩,⟨⟨Z471,Z4910,Z471,Z471⟩,⟨(R u28 Z1369 28),(R (R Z5749 u56 56) u120 120),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u49 Z2496 49),Z3722⟩,⟨⟨(R u28 Z568 28),(R (R Z5111 u56 56) u120 120),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u93 Z1592 93),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2681,Z4006⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4470,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1040 84) u92 92),Z5448,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1943,Z7588,Z1943,Z1943⟩,(R u124 Z3080 124)⟩,⟨⟨(R u103 Z341 103),(R Z4775 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u84 Z1228 84),Z5601,(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2231,Z3496⟩,⟨⟨Z499,(R (R Z4962 u56 56) u120 120),Z499,Z499⟩,⟨(R u28 Z1425 28),(R (R Z5853 u56 56) u120 120),(R u28 Z1425 28),(R u28 Z1425 28)⟩,(R u113 Z2519 113),Z3767⟩,⟨⟨Z714,Z5143,Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7196 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2757 u56 56),(R Z4086 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4198,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5226 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1808 103),(R (R Z7403 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u65 Z227 65),(R Z4600 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1116,Z5493,Z1116,Z1116⟩,⟨(R u103 Z2029 103),(R (R Z7777 u44 44) u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R Z377 u16 16),Z4827,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1299 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2356 109),Z3591⟩,⟨⟨Z529,(R (R Z5017 u56 56) u120 120),Z529,Z529⟩,⟨(R u29 Z1506 29),(R (R Z6849 u44 44) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2558 113),Z3855⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4353 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R Z5278 u102 102),Z926,Z926⟩,⟨(R Z1842 u44 44),(R (R Z7430 u16 16) u80 80),(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u124 Z2987 124)⟩,⟨⟨Z276,Z4691,Z276,Z276⟩,⟨Z1143,(R (R Z5528 u56 56) u120 120),Z1143,Z1143⟩,(R u109 Z2116 109),Z3385⟩,⟨⟨(R Z405 u80 80),(R (R Z4864 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1353,(R (R Z5713 u56 56) u120 120),Z1353,Z1353⟩,(R u109 (R u103 Z2422 103) 109),Z3656⟩,⟨⟨Z555,Z5089,Z555,Z555⟩,⟨(R u29 Z1564 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2615 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4426,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1019 84),Z5430,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1894 u39 39),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u124 Z3030 124)⟩,⟨⟨Z314,Z4753,Z314,Z314⟩,⟨Z1187,(R (R Z5568 u56 56) u120 120),Z1187,Z1187⟩,(R Z2185 u108 108),Z3456⟩,⟨⟨Z477,Z4922,Z477,Z477⟩,⟨Z1386,(R (R Z5779 u56 56) u120 120),Z1386,Z1386⟩,(R u113 Z2507 113),Z3738⟩,⟨⟨Z593,(R Z5118 u102 102),Z593,Z593⟩,⟨Z1604,(R (R Z7100 u44 44) u108 108),Z1604,Z1604⟩,(R u113 Z2708 113),(R (R Z4033 u56 56) u120 120)⟩⟩,⟨⟨⟨Z178,(R (R Z4500 u56 56) u120 120),Z178,Z178⟩,⟨Z1065,(R Z5455 u102 102),Z1065,Z1065⟩,⟨(R u103 Z2004 103),(R (R Z7616 u44 44) u108 108),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u103 Z345 103),Z4799,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u84 Z1233 84),Z5610,(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R Z2237 u108 108),Z3506⟩,⟨⟨Z503,(R (R Z4975 u56 56) u120 120),Z503,Z503⟩,⟨(R u29 Z1474 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2524 49),Z3774⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5150,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1729,(R (R Z7250 u44 44) u108 108),Z1729,Z1729⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z4106 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4215,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5234,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,(R (R Z7411 u16 16) u80 80),Z1819,Z1819⟩,(R u113 Z2939 113)⟩,⟨⟨Z247,(R (R (R Z4607 u56 56) u102 102) u120 120),Z247,Z247⟩,⟨Z1122,Z5502,Z1122,Z1122⟩,⟨Z2045,(R (R Z7801 u44 44) u108 108),Z2045,Z2045⟩,Z3318⟩,⟨⟨Z382,Z4837,Z382,Z382⟩,⟨(R u28 Z1311 28),(R Z5675 u102 102),(R u28 Z1311 28),(R u28 Z1311 28)⟩,(R u45 Z2383 45),Z3613⟩,⟨⟨Z539,(R (R Z5038 u56 56) u120 120),Z539,Z539⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6875,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2579 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4370,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z5297,Z936,Z936⟩,⟨Z1851,(R (R Z7445 u16 16) u80 80),Z1851,Z1851⟩,Z2999⟩,⟨⟨Z287,(R (R Z4696 u56 56) u120 120),Z287,Z287⟩,⟨Z1147,Z5535,Z1147,Z1147⟩,Z2136,Z3395⟩,⟨⟨(R u65 Z440 65),Z4884,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1357 u92 92),(R (R (R Z5721 u56 56) u102 102) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3675⟩,⟨⟨Z559,Z5096,Z559,Z559⟩,⟨(R u29 Z1568 29),(R (R Z6994 u44 44) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4450,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1027 84),Z5436,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1925,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z1925,Z1925⟩,(R u124 Z3034 124)⟩,⟨⟨Z329,Z4761,Z329,Z329⟩,⟨Z1198,Z5576,Z1198,Z1198⟩,Z2205,Z3463⟩,⟨⟨Z488,Z4932,Z488,Z488⟩,⟨(R Z1407 u92 92),(R (R (R Z5803 u56 56) u102 102) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2511 113),Z3758⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5131,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u128 Z1647 128),(R (R Z7145 u44 44) u108 108),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u113 Z2720 113),Z4046⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4534,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1082 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2009 103),Z7665,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z354,Z4803,Z354,Z354⟩,⟨Z1241,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1241,Z1241⟩,Z2241,Z3531⟩,⟨⟨Z507,(R Z4982 u102 102),Z507,Z507⟩,⟨(R u93 Z1485 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2530 49),Z3813⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5178,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1754,(R (R Z7313 u44 44) u108 108),Z1754,Z1754⟩,(R (R Z2810 u39 39) u56 56),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4170,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z767,Z5211,Z767,Z767⟩,⟨(R Z1763 u102 102),(R (R Z7355 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2831⟩,⟨⟨Z189,Z4550,Z189,Z189⟩,⟨Z1098,(R (R Z5469 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u103 Z2021 103),(R (R Z7741 u44 44) u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z363,Z4812,Z363,Z363⟩,⟨(R u29 Z1266 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u109 Z2313 109),Z3542⟩,⟨⟨Z512,(R (R Z4998 u56 56) u120 120),Z512,Z512⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2551 113),Z3825⟩⟩,⟨⟨⟨Z35,Z4250,Z35,Z35⟩,⟨(R Z907 u20 20),Z5252,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1828,(R (R Z7419 u16 16) u80 80),Z1828,Z1828⟩,(R u62 Z2963 62)⟩,⟨⟨Z262,(R (R Z4659 u56 56) u120 120),Z262,Z262⟩,⟨Z1136,Z5516,Z1136,Z1136⟩,Z2074,Z3328⟩,⟨⟨Z395,Z4848,Z395,Z395⟩,⟨(R u28 Z1322 28),Z5693,(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u45 Z2398 45),Z3619⟩,⟨⟨Z545,(R (R Z5053 u56 56) u120 120),Z545,Z545⟩,⟨(R u93 Z1532 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2591 49),Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4397,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z968 84),Z5306,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1866 u108 108),(R (R Z7453 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3018⟩,⟨⟨(R Z297 u102 102),Z4736,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1158,(R Z5542 u102 102),Z1158,Z1158⟩,(R (R Z2159 u44 44) u46 46),Z3430⟩,⟨⟨(R Z455 u77 77),Z4897,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u28 Z1363 28),(R (R Z5739 u56 56) u120 120),(R u28 Z1363 28),(R u28 Z1363 28)⟩,(R u128 Z2469 128),Z3716⟩,⟨⟨Z564,Z5104,Z564,Z564⟩,⟨(R u93 Z1583 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 Z2668 124),Z3999⟩⟩,⟨⟨⟨Z159,(R (R Z4456 u56 56) u120 120),Z159,Z159⟩,⟨(R (R u84 Z1037 84) u92 92),Z5444,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1936,Z7522,Z1936,Z1936⟩,Z3045⟩,⟨⟨(R u103 Z335 103),Z4771,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1204,Z5597,Z1204,Z1204⟩,Z2215,Z3489⟩,⟨⟨Z496,Z4954,Z496,Z496⟩,⟨(R u28 Z1414 28),(R (R Z5839 u56 56) u120 120),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u113 Z2516 113),Z3763⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),(R Z5139 u102 102),(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7190 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u62 Z2751 62),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4176 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z5222,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1788 u39 39),(R (R Z7399 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u1 Z207 1),(R (R Z4576 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1108,(R Z5480 u102 102),Z1108,Z1108⟩,⟨(R u103 Z2026 103),(R (R Z7752 u44 44) u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u128 Z3244 128)⟩,⟨⟨Z372,Z4821,Z372,Z372⟩,⟨(R u93 Z1287 93),Z5656,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2319 109),Z3581⟩,⟨⟨Z522,(R (R Z5008 u56 56) u120 120),Z522,Z522⟩,⟨(R u29 Z1503 29),Z6801,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2555 113),Z3850⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4326,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z923 84),Z5263,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1837,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z1837,Z1837⟩,(R u124 Z2975 124)⟩,⟨⟨Z267,(R (R Z4677 u56 56) u120 120),Z267,Z267⟩,⟨Z1140,Z5525,Z1140,Z1140⟩,Z2107,Z3339⟩,⟨⟨Z402,(R (R Z4855 u56 56) u120 120),Z402,Z402⟩,⟨Z1343,(R Z5708 u102 102),Z1343,Z1343⟩,(R u109 (R u103 Z2419 103) 109),Z3651⟩,⟨⟨Z550,(R (R Z5069 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1555 29),(R (R Z6938 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2612 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4408 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,Z5424,Z980,Z980⟩,⟨Z1871,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z1871,Z1871⟩,(R u124 Z3026 124)⟩,⟨⟨Z302,(R (R Z4747 u56 56) u120 120),Z302,Z302⟩,⟨Z1169,(R Z5553 u102 102),Z1169,Z1169⟩,Z2182,Z3452⟩,⟨⟨Z472,Z4911,Z472,Z472⟩,⟨(R u28 Z1370 28),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u28 Z1370 28),(R u28 Z1370 28)⟩,(R u49 Z2502 49),Z3733⟩,⟨⟨(R u28 Z573 28),Z5114,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u93 Z1593 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2682 49),Z4026⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4494,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1041 84) u92 92),Z5449,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R Z1946 u46 46),(R (R Z7590 u44 44) u108 108),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u103 Z342 103),Z4777,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1229,Z5602,Z1229,Z1229⟩,Z2232,Z3498⟩,⟨⟨Z500,Z4965,Z500,Z500⟩,⟨(R (R u28 (R Z1437 u20 20) 28) u60 60),Z5856,(R (R u28 (R Z1437 u20 20) 28) u60 60),(R (R u28 (R Z1437 u20 20) 28) u60 60)⟩,(R u113 Z2521 113),Z3769⟩,⟨⟨Z715,(R (R Z5144 u56 56) u120 120),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7199 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4202,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5229,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1809 103),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z232 65),(R Z4602 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1117,(R (R Z5495 u56 56) u120 120),Z1117,Z1117⟩,⟨Z2030,(R (R Z7797 u44 44) u108 108),Z2030,Z2030⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z378 u16 16),(R Z4829 u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1304,Z5662,Z1304,Z1304⟩,(R u109 Z2359 109),Z3594⟩,⟨⟨Z530,(R Z5023 u102 102),Z530,Z530⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6856 u44 44) u108 108),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2574,Z3856⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4354 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,(R Z5279 u102 102),Z927,Z927⟩,⟨Z1845,(R (R Z7431 u16 16) u80 80),Z1845,Z1845⟩,(R u124 Z2988 124)⟩,⟨⟨Z281,(R (R Z4693 u56 56) u120 120),Z281,Z281⟩,⟨Z1144,Z5531,Z1144,Z1144⟩,(R u109 Z2121 109),Z3388⟩,⟨⟨(R u1 Z408 1),(R Z4871 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1354 u92 92),(R Z5718 u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u109 (R u103 Z2423 103) 109),Z3665⟩,⟨⟨Z556,Z5090,Z556,Z556⟩,⟨(R u29 Z1565 29),(R (R Z6943 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2616 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4434 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1021 84),Z5432,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u124 Z3031 124)⟩,⟨⟨Z317,Z4755,Z317,Z317⟩,⟨Z1195,Z5571,Z1195,Z1195⟩,(R Z2186 u108 108),Z3458⟩,⟨⟨Z478,Z4923,Z478,Z478⟩,⟨Z1400,(R (R Z5785 u56 56) u120 120),Z1400,Z1400⟩,(R u113 Z2508 113),Z3739⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5120,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1606,Z7113,Z1606,Z1606⟩,(R u113 Z2713 113),(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4511,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1070 93),Z5457,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2006 103),(R (R Z7645 u44 44) u108 108),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u103 Z346 103),Z4800,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1235,(R (R Z5613 u56 56) u120 120),Z1235,Z1235⟩,(R Z2238 u108 108),Z3524⟩,⟨⟨Z504,Z4978,Z504,Z504⟩,⟨(R u29 Z1477 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2525 49),Z3793⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5153 u56 56) u120 120),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1730,(R (R Z7265 u44 44) u108 108),Z1730,Z1730⟩,Z2787,(R (R Z4107 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4226,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5238 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,(R (R Z7414 u16 16) u80 80),Z1821,Z1821⟩,(R Z2942 u125 125)⟩,⟨⟨Z249,(R (R (R Z4608 u56 56) u102 102) u120 120),Z249,Z249⟩,⟨Z1124,(R (R Z5505 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2048,(R (R Z7821 u44 44) u108 108),Z2048,Z2048⟩,Z3321⟩,⟨⟨Z383,Z4838,Z383,Z383⟩,⟨Z1315,(R (R (R Z5676 u56 56) u102 102) u120 120),Z1315,Z1315⟩,(R u45 Z2385 45),Z3614⟩,⟨⟨Z541,Z5042,Z541,Z541⟩,⟨(R u93 Z1527 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2586 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4374,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z958 u20 20),Z5298,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1854,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z1854,Z1854⟩,Z3011⟩,⟨⟨Z290,(R (R Z4718 u56 56) u120 120),Z290,Z290⟩,⟨Z1148,Z5536,Z1148,Z1148⟩,Z2145,Z3397⟩,⟨⟨(R u65 Z441 65),(R (R Z4885 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,(R Z5724 u102 102),Z1358,Z1358⟩,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3677⟩,⟨⟨Z560,(R (R Z5098 u56 56) u120 120),Z560,Z560⟩,⟨(R u29 Z1569 29),Z6998,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2651 u20 20) u56 56),Z3990⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4452,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1028 84),Z5438,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1928,(R (R Z7474 u16 16) u80 80),Z1928,Z1928⟩,(R u124 Z3035 124)⟩,⟨⟨(R u103 Z330 103),(R (R Z4764 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1199,(R (R Z5577 u56 56) u120 120),Z1199,Z1199⟩,Z2209,Z3464⟩,⟨⟨Z489,(R (R Z4933 u56 56) u120 120),Z489,Z489⟩,⟨(R Z1408 u92 92),(R Z5806 u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2512 113),Z3759⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5132,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z7155 u44 44) u108 108),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R Z2731 u125 125),Z4050⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4537 u56 56) u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1083 93),Z5463,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2010 103),(R (R Z7667 u44 44) u108 108),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3211⟩,⟨⟨Z356,(R Z4804 u102 102),Z356,Z356⟩,⟨(R u84 Z1244 84),(R Z5624 u102 102),(R u84 Z1244 84),(R u84 Z1244 84)⟩,(R u45 Z2302 45),Z3533⟩,⟨⟨Z508,(R (R Z4987 u56 56) u120 120),Z508,Z508⟩,⟨(R u93 Z1486 93),(R (R Z6781 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2531 49),Z3820⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5179 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1759 u102 102),Z7324,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u103 Z2827 103),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4173 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R Z5213 u102 102),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1765,(R (R Z7363 u44 44) u108 108),Z1765,Z1765⟩,(R u103 Z2832 103)⟩,⟨⟨Z194,Z4551,Z194,Z194⟩,⟨Z1099,(R Z5474 u102 102),Z1099,Z1099⟩,⟨(R u103 Z2022 103),(R (R Z7748 u44 44) u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z3237 u61 61)⟩,⟨⟨Z365,Z4814,Z365,Z365⟩,⟨Z1278,(R (R Z5649 u56 56) u120 120),Z1278,Z1278⟩,(R u109 Z2314 109),Z3555⟩,⟨⟨Z513,(R Z5003 u102 102),Z513,Z513⟩,⟨Z1500,(R (R Z6787 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2552 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4314,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z920 84),Z5253,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1830,(R (R Z7420 u16 16) u80 80),Z1830,Z1830⟩,(R u62 Z2964 62)⟩,⟨⟨Z263,(R (R Z4660 u56 56) u120 120),Z263,Z263⟩,⟨Z1137,(R (R Z5517 u56 56) u120 120),Z1137,Z1137⟩,(R (R Z2082 u102 102) u120 120),Z3331⟩,⟨⟨Z398,(R Z4850 u102 102),Z398,Z398⟩,⟨(R u28 Z1323 28),(R (R Z5694 u56 56) u120 120),(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R u109 Z2409 109),Z3620⟩,⟨⟨Z546,Z5058,Z546,Z546⟩,⟨(R u93 Z1534 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2602 113),Z3877⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4402,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z970 84),(R (R Z5309 u56 56) u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1868 u108 108),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z3022 u60 60)⟩,⟨⟨(R Z298 u102 102),Z4738,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1160,Z5546,Z1160,Z1160⟩,Z2171,Z3433⟩,⟨⟨Z459,(R (R Z4900 u56 56) u120 120),Z459,Z459⟩,⟨(R u28 Z1364 28),(R (R Z5743 u56 56) u120 120),(R u28 Z1364 28),(R u28 Z1364 28)⟩,(R u128 Z2475 128),Z3718⟩,⟨⟨Z565,Z5109,Z565,Z565⟩,⟨(R u93 Z1590 93),(R (R Z7070 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u124 (R u84 Z2669 84) 124),Z4002⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4466,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1038 84),(R Z5445 u102 102),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1937,(R (R Z7524 u44 44) u108 108),Z1937,Z1937⟩,Z3051⟩,⟨⟨(R u103 Z336 103),Z4772,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1209,Z5598,Z1209,Z1209⟩,Z2229,Z3491⟩,⟨⟨Z497,Z4955,Z497,Z497⟩,⟨(R u28 Z1416 28),(R (R Z5843 u56 56) u120 120),(R u28 Z1416 28),(R u28 Z1416 28)⟩,(R u113 Z2517 113),Z3764⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5141,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7193 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u62 Z2752 62),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4187,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z776 u77 77),Z5223,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u103 Z1796 103),(R (R Z7401 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z221 65),(R Z4594 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,Z5488,Z1111,Z1111⟩,⟨(R u103 Z2027 103),(R (R Z7769 u44 44) u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z374 u16 16),(R (R Z4822 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1292 93),Z5657,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2322 109),Z3582⟩,⟨⟨Z524,(R Z5012 u102 102),Z524,Z524⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6813,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2556 113),Z3852⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4350,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z924 84),(R (R Z5264 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1840 u44 44),(R (R Z7428 u16 16) u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u124 Z2976 124)⟩,⟨⟨Z270,(R (R Z4679 u56 56) u120 120),Z270,Z270⟩,⟨Z1141,Z5526,Z1141,Z1141⟩,(R u109 Z2110 109),Z3352⟩,⟨⟨(R Z403 u80 80),Z4858,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1350,Z5710,Z1350,Z1350⟩,(R u109 Z2420 109),Z3653⟩,⟨⟨Z551,Z5072,Z551,Z551⟩,⟨(R u29 Z1556 29),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2613 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4418,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,Z5426,Z988,Z988⟩,⟨(R u45 Z1879 45),(R (R Z7462 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u124 Z3028 124)⟩,⟨⟨Z305,Z4750,Z305,Z305⟩,⟨Z1172,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1172,Z1172⟩,(R Z2183 u108 108),Z3454⟩,⟨⟨Z475,(R (R Z4917 u56 56) u120 120),Z475,Z475⟩,⟨Z1376,(R (R Z5770 u56 56) u120 120),Z1376,Z1376⟩,(R u49 Z2505 49),Z3735⟩,⟨⟨(R u28 Z579 28),Z5116,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u93 Z1594 93),(R (R Z7079 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2688 49),Z4030⟩⟩,⟨⟨⟨Z176,(R (R Z4498 u56 56) u120 120),Z176,Z176⟩,⟨Z1042,(R (R Z5450 u56 56) u120 120),Z1042,Z1042⟩,⟨(R Z1948 u46 46),(R (R Z7605 u44 44) u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z343,(R (R Z4780 u56 56) u120 120),Z343,Z343⟩,⟨Z1230,(R (R Z5604 u56 56) u120 120),Z1230,Z1230⟩,Z2235,Z3500⟩,⟨⟨Z501,Z4967,Z501,Z501⟩,⟨(R u29 Z1470 29),(R (R Z5859 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2522,Z3771⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5147,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1712,(R (R Z7220 u44 44) u108 108),Z1712,Z1712⟩,(R (R Z2782 u120 120) u126 126),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4206,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5230,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1815,(R (R Z7406 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4605 u56 56) u102 102) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1119,Z5498,Z1119,Z1119⟩,⟨Z2041,(R (R Z7798 u44 44) u108 108),Z2041,Z2041⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R Z379 u16 16),Z4831,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1307,(R (R Z5668 u56 56) u120 120),Z1307,Z1307⟩,(R u109 Z2362 109),Z3595⟩,⟨⟨Z531,(R (R (R Z5025 u56 56) u102 102) u120 120),Z531,Z531⟩,⟨(R u29 Z1508 29),(R (R Z6863 u44 44) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2577 49),Z3857⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4355 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z929,(R (R (R Z5281 u56 56) u102 102) u120 120),Z929,Z929⟩,⟨Z1847,(R (R Z7432 u16 16) u80 80),Z1847,Z1847⟩,Z2992⟩,⟨⟨Z284,(R (R Z4694 u56 56) u120 120),Z284,Z284⟩,⟨Z1145,Z5532,Z1145,Z1145⟩,(R u109 Z2122 109),Z3390⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4872 u56 56) u102 102) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1355 u92 92),(R Z5719 u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 Z2424 109),Z3668⟩,⟨⟨Z557,Z5091,Z557,Z557⟩,⟨(R u29 Z1566 29),Z6956,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2617 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4442,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1022 84),Z5433,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z323 u39 39),Z4756,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1196,Z5572,Z1196,Z1196⟩,(R Z2188 u108 108),Z3460⟩,⟨⟨Z483,Z4924,Z483,Z483⟩,⟨Z1402,(R (R (R Z5798 u56 56) u102 102) u120 120),Z1402,Z1402⟩,(R u113 Z2509 113),Z3741⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5123 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7130 u44 44) u108 108),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2714 113),(R (R Z4035 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4518 u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1076 93),Z5458,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2007 103),(R (R Z7653 u44 44) u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z347,Z4801,Z347,Z347⟩,⟨(R u84 Z1238 84),(R Z5618 u102 102),(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R Z2239 u108 108),Z3527⟩,⟨⟨Z505,Z4980,Z505,Z505⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6749 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2526 49),Z3794⟩,⟨⟨(R Z722 u77 77),(R (R (R Z5161 u56 56) u102 102) u120 120),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1752,(R (R Z7272 u44 44) u108 108),Z1752,Z1752⟩,Z2802,(R (R Z4108 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4238 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5241,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,(R (R Z7415 u16 16) u80 80),Z1822,Z1822⟩,Z2946⟩,⟨⟨Z256,(R Z4620 u102 102),Z256,Z256⟩,⟨Z1132,Z5509,Z1132,Z1132⟩,(R u103 Z2061 103),Z3323⟩,⟨⟨Z389,(R Z4840 u102 102),Z389,Z389⟩,⟨Z1316,(R Z5679 u102 102),Z1316,Z1316⟩,(R u45 Z2386 45),Z3615⟩,⟨⟨Z542,(R (R Z5043 u56 56) u120 120),Z542,Z542⟩,⟨(R u93 Z1528 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2587 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4378,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u20 20),(R (R Z5299 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1860,(R (R Z7447 u16 16) u80 80),Z1860,Z1860⟩,Z3012⟩,⟨⟨Z294,(R (R Z4719 u56 56) u120 120),Z294,Z294⟩,⟨Z1151,Z5537,Z1151,Z1151⟩,Z2156,Z3399⟩,⟨⟨(R u65 Z446 65),Z4888,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1359 u92 92),Z5732,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3699⟩,⟨⟨Z561,Z5101,Z561,Z561⟩,⟨(R u93 Z1580 93),(R (R Z7009 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2652 u20 20) u60 60),Z3994⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4453 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1031 84),(R (R Z5439 u56 56) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1930,(R (R Z7480 u16 16) u80 80),Z1930,Z1930⟩,Z3038⟩,⟨⟨Z331,Z4767,Z331,Z331⟩,⟨Z1200,Z5580,Z1200,Z1200⟩,(R Z2211 u44 44),Z3465⟩,⟨⟨Z491,Z4936,Z491,Z491⟩,⟨(R Z1409 u92 92),(R (R (R Z5807 u56 56) u102 102) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2513 113),Z3760⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5133,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7156 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2734,Z4062⟩⟩,⟨⟨⟨Z185,(R (R Z4538 u56 56) u120 120),Z185,Z185⟩,⟨(R u93 Z1088 93),(R Z5464 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2013 103),(R (R Z7671 u44 44) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z357,Z4806,Z357,Z357⟩,⟨(R Z1251 u120 120),(R (R Z5634 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u45 Z2303 45),Z3536⟩,⟨⟨Z509,Z4991,Z509,Z509⟩,⟨(R u93 Z1489 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2532 49),Z3821⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5182,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1760 u102 102),(R (R Z7325 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2828,Z4142⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29568 ok29568)
